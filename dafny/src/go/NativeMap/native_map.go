package NativeMap

import (
	"dafny"
	"encoding/binary"
	"math"
	"math/big"
	"slices"
	"strings"
)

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
			// A dafny.Int prints in decimal, which always parses.
			number, _ := new(big.Int).SetString(value.String(), 10)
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
	// Whether the entries are ordered heaviest first, so that the last is lightest.
	ordered bool
	unpack  func(*Decoder) any
	scratch []byte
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
	m.ordered = false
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

// TakeLightest removes an entry of least weight. The stable sort orders equal
// weights by insertion history, and the sorted order serves later calls.
func (m *WeightMap) TakeLightest() (any, dafny.Int) {
	if !m.ordered {
		slices.SortStableFunc(m.entries, func(a, b weightEntry) int { return b.weight.Cmp(a.weight) })
		for index, entry := range m.entries {
			if m.positions == nil {
				break
			}
			m.positions[entry.key] = index
		}
		m.ordered = true
	}
	// Keep the index, so that shedding between insertions does not rebuild it.
	positions := m.positions
	if positions != nil {
		delete(positions, m.entries[len(m.entries)-1].key)
	}
	key, weight := m.TakeWeight()
	m.positions = positions
	return key, weight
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
