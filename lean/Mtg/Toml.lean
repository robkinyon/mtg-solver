import Mtg.Cards
import Lake.Toml

/-! From a file's text to `Data`, by the TOML reader Lean ships. Reviewed by a person. -/

namespace Mtg

/-- A key as written. The reader nests dotted keys, so each name is one part. -/
def keyText : Lean.Name → String
  | .str .anonymous key => key
  | _ => ""

def Data.ofToml : Lake.Toml.Value → Data
  | .string _ value => .text value
  | .integer _ value => .number value
  | .boolean _ value => .flag value
  | .array _ items => .list (items.toList.attach.map fun item => Data.ofToml item.1)
  | .table' _ inner => .table (inner.items.toList.attach.map fun entry =>
      (keyText entry.1.1, Data.ofToml entry.1.2))
  | .float .. | .dateTime .. => .other
termination_by value => sizeOf value
decreasing_by
  · have := Array.sizeOf_lt_of_mem (Array.mem_toList_iff.mp item.2)
    simp +arith
    omega
  · have inside := Array.sizeOf_lt_of_mem (Array.mem_toList_iff.mp entry.2)
    obtain ⟨⟨key, value⟩, _⟩ := entry
    obtain ⟨items, indices⟩ := inner
    simp +arith at inside ⊢
    omega

/-- The document of this text; `none` if it is not TOML. -/
def Data.ofText (text : String) : IO (Option Data) := do
  match ← (Lake.Toml.loadToml (Lean.Parser.mkInputContext text "cards")).toBaseIO with
  | .ok root =>
    return some (.table (root.items.toList.map fun (key, value) =>
      (keyText key, Data.ofToml value)))
  | .error _ => return none

end Mtg
