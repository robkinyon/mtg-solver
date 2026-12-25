/-! Packed state keys. Unlike the Dafny solver, whose native codecs are trusted,
every codec here is proved to read back what it wrote, so it is injective. -/
namespace Mtg

abbrev bytesOf (b : ByteArray) : List UInt8 := b.data.toList

structure Codec (α : Type) where
  put : ByteArray → α → ByteArray
  get : ByteArray → Nat → Option (α × Nat)
  bytes : α → List UInt8
  put_bytes : ∀ out a, bytesOf (put out a) = bytesOf out ++ bytes a
  get_bytes : ∀ b pos a rest, (bytesOf b).drop pos = bytes a ++ rest →
    ∃ next, get b pos = some (a, next) ∧ (bytesOf b).drop next = rest

namespace Codec

theorem head {b : ByteArray} {pos : Nat} {x : UInt8} {rest : List UInt8}
    (h : (bytesOf b).drop pos = x :: rest) :
    ∃ hp : pos < b.size, b[pos] = x ∧ (bytesOf b).drop (pos + 1) = rest := by
  have hp : pos < (bytesOf b).length := by
    have := congrArg List.length h; simp at this ⊢; omega
  rw [List.drop_eq_getElem_cons hp] at h
  injection h with h1 h2
  have hs : (bytesOf b).length = b.size := rfl
  exact ⟨hs ▸ hp, by rw [ByteArray.getElem_eq_getElem_data]; simpa [bytesOf] using h1, h2⟩

def byte : Codec UInt8 where
  put out a := out.push a
  get b pos := if h : pos < b.size then some (b[pos], pos + 1) else none
  bytes a := [a]
  put_bytes := by simp [bytesOf, ByteArray.push]
  get_bytes b pos a rest h := by
    obtain ⟨hp, hx, hd⟩ := head (by simpa using h)
    exact ⟨pos + 1, by rw [dite_eq_left hp, hx], hd⟩

/-! Naturals of any size, seven bits to a byte. -/

def natBytes (n : Nat) : List UInt8 :=
  if n < 128 then [UInt8.ofNat n] else UInt8.ofNat (n % 128 + 128) :: natBytes (n / 128)

def putNat (out : ByteArray) (n : Nat) : ByteArray :=
  if n < 128 then out.push (UInt8.ofNat n)
  else putNat (out.push (UInt8.ofNat (n % 128 + 128))) (n / 128)

def getNat (b : ByteArray) (pos : Nat) : Option (Nat × Nat) :=
  if h : pos < b.size then
    let x := b[pos]
    if x < 128 then some (x.toNat, pos + 1)
    else match getNat b (pos + 1) with
      | some (high, next) => some (x.toNat - 128 + 128 * high, next)
      | none => none
  else none
termination_by b.size - pos

theorem putNat_bytes (n : Nat) : ∀ out, bytesOf (putNat out n) = bytesOf out ++ natBytes n := by
  induction n using natBytes.induct with
  | case1 n h => intro out; rw [putNat, natBytes]; simp [h, bytesOf, ByteArray.push]
  | case2 n h ih => intro out; rw [putNat, natBytes]; simp [h, ih]; simp [bytesOf, ByteArray.push]

theorem getNat_bytes (n : Nat) : ∀ b pos rest, (bytesOf b).drop pos = natBytes n ++ rest →
    ∃ next, getNat b pos = some (n, next) ∧ (bytesOf b).drop next = rest := by
  induction n using natBytes.induct with
  | case1 n h =>
    intro b pos rest hb
    rw [natBytes, ite_eq_left h] at hb
    obtain ⟨hp, hx, hd⟩ := head (by simpa using hb)
    refine ⟨pos + 1, ?_, hd⟩
    have h1 : UInt8.ofNat n < 128 := by simp [UInt8.lt_iff_toNat_lt]; omega
    have h2 : (UInt8.ofNat n).toNat = n := by simp; omega
    rw [getNat]; simp [hp, hx, h1, h2]
  | case2 n h ih =>
    intro b pos rest hb
    rw [natBytes, ite_eq_right h] at hb
    obtain ⟨hp, hx, hd⟩ := head (x := UInt8.ofNat (n % 128 + 128)) (rest := natBytes (n / 128) ++ rest) hb
    obtain ⟨next, hg, hr⟩ := ih b (pos + 1) rest hd
    refine ⟨next, ?_, hr⟩
    have h2 : (UInt8.ofNat (n % 128 + 128)).toNat = n % 128 + 128 := by simp; omega
    have h1 : ¬ UInt8.ofNat (n % 128 + 128) < 128 := by
      rw [UInt8.lt_iff_toNat_lt, h2]; simp
    rw [getNat, dite_eq_left hp]
    simp only []
    generalize UInt8.ofNat (n % 128 + 128) = x at hx h1 h2
    rw [hx, ite_eq_right h1, hg]
    simp only [h2]
    congr 2; omega

def nat : Codec Nat where
  put := putNat
  get := getNat
  bytes := natBytes
  put_bytes out n := putNat_bytes n out
  get_bytes b pos n rest := getNat_bytes n b pos rest

def pair (c : Codec α) (d : Codec β) : Codec (α × β) where
  put out p := d.put (c.put out p.1) p.2
  get b pos :=
    match c.get b pos with
    | some (x, next) =>
      match d.get b next with
      | some (y, last) => some ((x, y), last)
      | none => none
    | none => none
  bytes p := c.bytes p.1 ++ d.bytes p.2
  put_bytes := by simp [c.put_bytes, d.put_bytes]
  get_bytes b pos p rest h := by
    obtain ⟨n1, h1, r1⟩ := c.get_bytes b pos p.1 (d.bytes p.2 ++ rest) (by simpa using h)
    obtain ⟨n2, h2, r2⟩ := d.get_bytes b n1 p.2 rest r1
    exact ⟨n2, by simp [h1, h2], r2⟩

/-- Store a value as another one that it can be read back from. -/
def via (c : Codec β) (to : α → β) (back : β → α) (h : ∀ a, back (to a) = a) : Codec α where
  put out a := c.put out (to a)
  get b pos := match c.get b pos with
    | some (x, next) => some (back x, next)
    | none => none
  bytes a := c.bytes (to a)
  put_bytes out a := c.put_bytes out (to a)
  get_bytes b pos a rest hb := by
    obtain ⟨n, h1, r⟩ := c.get_bytes b pos (to a) rest hb
    exact ⟨n, by simp [h1, h], r⟩

variable (c : Codec α)

def getMany (b : ByteArray) : Nat → Nat → Option (List α × Nat)
  | 0, pos => some ([], pos)
  | k + 1, pos =>
    match c.get b pos with
    | some (x, next) =>
      match getMany b k next with
      | some (xs, last) => some (x :: xs, last)
      | none => none
    | none => none

theorem getMany_bytes (b : ByteArray) : ∀ (l : List α) pos rest,
    (bytesOf b).drop pos = l.flatMap c.bytes ++ rest →
    ∃ next, getMany c b l.length pos = some (l, next) ∧ (bytesOf b).drop next = rest
  | [], pos, rest, h => ⟨pos, rfl, by simpa using h⟩
  | x :: l, pos, rest, h => by
    obtain ⟨n1, h1, r1⟩ := c.get_bytes b pos x (l.flatMap c.bytes ++ rest) (by simpa using h)
    obtain ⟨n2, h2, r2⟩ := getMany_bytes b l n1 rest r1
    exact ⟨n2, by simp [getMany, h1, h2], r2⟩

theorem foldl_put (l : List α) : ∀ out,
    bytesOf (l.foldl c.put out) = bytesOf out ++ l.flatMap c.bytes := by
  induction l with
  | nil => simp
  | cons x l ih => intro out; simp [ih, c.put_bytes]

/-- A length, then each element. -/
def list : Codec (List α) where
  put out l := l.foldl c.put (putNat out l.length)
  get b pos :=
    match getNat b pos with
    | some (k, next) => getMany c b k next
    | none => none
  bytes l := natBytes l.length ++ l.flatMap c.bytes
  put_bytes := by simp [foldl_put, putNat_bytes]
  get_bytes b pos l rest h := by
    obtain ⟨n1, h1, r1⟩ := getNat_bytes l.length b pos (l.flatMap c.bytes ++ rest) (by simpa using h)
    obtain ⟨n2, h2, r2⟩ := getMany_bytes c b l n1 rest r1
    exact ⟨n2, by simp [h1, h2], r2⟩

def array : Codec (Array α) := via (list c) Array.toList List.toArray (by simp)

def encode (a : α) : ByteArray := c.put ByteArray.empty a

def decode (b : ByteArray) : Option α := (c.get b 0).map (·.1)

theorem decode_encode (a : α) : c.decode (c.encode a) = some a := by
  obtain ⟨n, h, _⟩ := c.get_bytes (c.encode a) 0 a [] (by
    simp [encode, c.put_bytes, show bytesOf ByteArray.empty = [] from rfl])
  simp [decode, h]

end Codec
end Mtg
