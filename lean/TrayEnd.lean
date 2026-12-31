import WholeFive
import Tray0End
import Tray1End
import Tray2End
import Tray4End

namespace Trays
open Columns Saturation

/-- Regression checks on a single lane, including all four possible partners. -/
theorem thresholds :
    (tally (List.replicate 8 ([],1))).ninth=0 ∧
    (tally (List.replicate 9 ([],1))).ninth=1 ∧
    (tally (List.replicate 16 ([],1))).ninth=1 ∧
    testAt 0 [] ([29],[])=0 ∧ testAt 1 [] ([29],[])=0 ∧ testAt 2 [] ([29],[])=0 ∧
    testAt 4 [] ([29],[])=Packed.low 39304 := by decide +kernel

theorem complete : Finish := by
  intro v hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact V0.bound
  · exact V1.bound
  · exact V2.bound
  · exact V4.bound

theorem partners {v : Nat} (hv : Valid v) : At v := project (complete v hv)

theorem reduce (rem : Rest) : Middle.Rest := back complete rem

theorem remaining (rem : Rest) : ResidualCheck := Middle.remaining (reduce rem)

theorem floor {s : List Nat} (g : Good s) (n : 96≤s.length) :
    ∀ c, c<5 → s.length ≤ column s c + 90 := all_if complete g n

theorem six_each {s : List Nat} (g : Good s) (n : 96≤s.length) :
    ∀ c, c<5 → 6≤column s c := by
  intro c hi
  have := floor g n c hi
  omega

theorem sharp : (∀ s, Thin s → s.length≤95) ∧ (∃ s, Thin s ∧ s.length=95) :=
  sharp_if complete

theorem five : FiveFree := exclude_if complete

#print axioms thresholds
#print axioms complete
#print axioms partners
#print axioms reduce
#print axioms remaining
#print axioms floor
#print axioms six_each
#print axioms sharp
#print axioms five
end Trays
