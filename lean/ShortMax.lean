import ShortEnd
import ShortExample
namespace Short
open Columns Saturation Tiles

/-- No assumption about anchors or the order of the points of s. -/
theorem sharp : (∀ s, Dense s → s.length ≤ 94) ∧ (∃ s, Dense s ∧ s.length=94) :=
  ⟨fun _ h => (bound three_sites h).1,sample,witness.1,witness.2.1⟩

theorem profile94 {s : List Nat} (h : Dense s) (sz : s.length=94) :
    profile s=[3,23,23,23,22] ∨ profile s=[2,23,23,23,23] :=
  (bound three_sites h).2 sz

#print axioms sharp
#print axioms profile94
end Short
