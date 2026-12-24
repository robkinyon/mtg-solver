package NativeMap

import (
	"dafny"
	"encoding/binary"
	"math"
	"math/big"
	"strings"
)

// hashableKey supplies a bucket number that must agree for equal Dafny keys.
// Keys without this optional method share a bucket and use the same exact lookup.
type hashableKey interface {
	DafnyMapHash() uint64
}

// MutableMap stores each bucket using Dafny's structural equality.
type MutableMap struct {
	buckets map[uint64]dafny.Map
}

// New_MutableMap_ is the constructor called by Dafny's Go backend.
func New_MutableMap_() *MutableMap {
	return &MutableMap{buckets: make(map[uint64]dafny.Map)}
}

func bucketFor(key any) uint64 {
	if hashable, ok := key.(hashableKey); ok {
		return hashable.DafnyMapHash()
	}
	return 0
}

// Get returns the exact key's value, reporting a miss separately from the fallback.
func (m *MutableMap) Get(key, fallback any) (bool, any) {
	value, found := m.buckets[bucketFor(key)].Find(key)
	if found {
		return true, value
	}
	return false, fallback
}

// Put inserts or replaces the entry for key. A bucket is private to the adapter,
// so its entries can be updated in place.
func (m *MutableMap) Put(key, value any) {
	bucket := bucketFor(key)
	m.buckets[bucket] = m.buckets[bucket].UpdateUnsafe(key, value)
}

// HashSeed starts a key hash before any components are added.
const HashSeed uint64 = 14695981039346656037

// HashWord adds one integer component to the hash.
func HashWord(hash, value uint64) uint64 {
	return (hash ^ value) * 1099511628211
}

// PackedKey is a key that a weight map stores as bytes. Pack must be injective
// and lossless. Unpack ignores its receiver and reads back a packed value.
type PackedKey interface {
	Pack(encoding []byte) []byte
	Unpack(decoder *Decoder) any
}

// A natural below the escape byte is one byte. A larger one is the escape, its
// byte length, and its big-endian bytes, so no value is ever truncated.
const escape = 255

var maxWord = dafny.IntOfUint64(math.MaxUint64)

var smallInts = func() (values [escape]dafny.Int) {
	for i := range values {
		values[i] = dafny.IntOfInt(i)
	}
	return
}()

// AppendNaturals adds Dafny natural numbers to a packed key.
func AppendNaturals(encoding []byte, values ...dafny.Int) []byte {
	for _, value := range values {
		if value.Cmp(dafny.Zero) < 0 {
			panic("negative natural in a packed key")
		}
		var magnitude []byte
		if value.Cmp(maxWord) <= 0 {
			word := value.Uint64()
			if word < escape {
				encoding = append(encoding, byte(word))
				continue
			}
			magnitude = new(big.Int).SetUint64(word).Bytes()
		} else {
			number, ok := new(big.Int).SetString(value.String(), 10)
			if !ok {
				panic("unreadable natural in a packed key")
			}
			magnitude = number.Bytes()
		}
		encoding = binary.AppendUvarint(append(encoding, escape), uint64(len(magnitude)))
		encoding = append(encoding, magnitude...)
	}
	return encoding
}

// AppendLength adds the length that precedes a sequence's elements.
func AppendLength(encoding []byte, sequence dafny.Sequence) []byte {
	return binary.AppendUvarint(encoding, uint64(sequence.Cardinality()))
}

// AppendCounts adds sequences of Dafny natural numbers to a packed key.
func AppendCounts(encoding []byte, sequences ...dafny.Sequence) []byte {
	for _, counts := range sequences {
		encoding = AppendLength(encoding, counts)
		for i := uint32(0); i < counts.Cardinality(); i++ {
			encoding = AppendNaturals(encoding, counts.Select(i).(dafny.Int))
		}
	}
	return encoding
}

// Decoder reads a packed key from front to back. A malformed key stops the program.
type Decoder struct {
	reader *strings.Reader
}

// NewDecoder reads the given packed key.
func NewDecoder(encoding string) *Decoder {
	return &Decoder{strings.NewReader(encoding)}
}

// Done reports whether the whole key has been read.
func (d *Decoder) Done() bool {
	return d.reader.Len() == 0
}

// Byte reads one raw byte.
func (d *Decoder) Byte() byte {
	value, err := d.reader.ReadByte()
	if err != nil {
		panic("truncated packed key")
	}
	return value
}

func (d *Decoder) length() uint64 {
	value, err := binary.ReadUvarint(d.reader)
	if err != nil {
		panic("truncated packed key")
	}
	return value
}

// Natural reads one value added by AppendNaturals.
func (d *Decoder) Natural() dafny.Int {
	first := d.Byte()
	if first < escape {
		return smallInts[first]
	}
	magnitude := make([]byte, d.length())
	for i := range magnitude {
		magnitude[i] = d.Byte()
	}
	return dafny.IntOfString(new(big.Int).SetBytes(magnitude).String())
}

// Sequence reads a length and then that many elements.
func (d *Decoder) Sequence(element func() any) dafny.Sequence {
	values := make([]any, d.length())
	for i := range values {
		values[i] = element()
	}
	return dafny.SeqOf(values...)
}

// Counts reads one sequence added by AppendCounts.
func (d *Decoder) Counts() dafny.Sequence {
	return d.Sequence(func() any { return d.Natural() })
}

// A weight map stores each key once as packed bytes, shared by the dense entry
// slice and the index. The index is discarded when draining begins and rebuilt
// only if insertion resumes.
type weightEntry struct {
	key    string
	weight dafny.Int
}

type WeightMap struct {
	positions map[string]int
	entries   []weightEntry
	unpack    func(*Decoder) any
	scratch   []byte
}

func New_WeightMap_() *WeightMap {
	return &WeightMap{positions: make(map[string]int)}
}

func (m *WeightMap) Empty() bool {
	return len(m.entries) == 0
}

func (m *WeightMap) Size() dafny.Int {
	return dafny.IntOfInt(len(m.entries))
}

func (m *WeightMap) AddWeight(key any, amount dafny.Int) {
	if m.positions == nil {
		m.positions = make(map[string]int, len(m.entries))
		for index, entry := range m.entries {
			m.positions[entry.key] = index
		}
	}
	packed := key.(PackedKey)
	m.scratch = packed.Pack(m.scratch[:0])
	// A lookup by converted bytes does not allocate.
	if index, found := m.positions[string(m.scratch)]; found {
		m.entries[index].weight = m.entries[index].weight.Plus(amount)
		return
	}
	if m.unpack == nil {
		m.unpack = packed.Unpack
	}
	encoding := string(m.scratch)
	m.positions[encoding] = len(m.entries)
	m.entries = append(m.entries, weightEntry{encoding, amount})
}

func (m *WeightMap) TakeWeight() (any, dafny.Int) {
	last := len(m.entries) - 1
	entry := m.entries[last]
	// Draining a layer never needs its lookup index.
	m.positions = nil
	// Release references to the consumed state before the layer is dropped.
	m.entries[last] = weightEntry{}
	m.entries = m.entries[:last]
	decoder := NewDecoder(entry.key)
	key := m.unpack(decoder)
	if !decoder.Done() {
		panic("packed key has unread bytes")
	}
	return key, entry.weight
}
