import AllPairs
namespace Sextant.V0
open Columns Saturation PairCut
set_option maxHeartbeats 4200000
set_option maxRecDepth 4096

def sample0 := photo 690603619386520277256346953994683781016909758

theorem good0 : Dense 3 0 sample0 ∧ sample0.length=94 ∧
    column sample0 0=21 ∧ [4, 9, 14, 19] ⊆ sample0 := by
  have g : Good sample0 := check 148 690603619386520277256346953994683781016909758 (by decide) (by decide +kernel)
  refine ⟨⟨g,by decide,?_⟩,by decide,by decide,by decide⟩
  intro z hi ne nv
  have : z=1 ∨ z=2 ∨ z=4 := by omega
  rcases this with rfl|rfl|rfl <;> decide
#print axioms good0
end Sextant.V0
