import LongMargin
namespace Eleven.V0
open Columns Saturation PairCut
set_option maxHeartbeats 4200000
set_option maxRecDepth 4096

def sample0 := photo 618665736841621201454937283818457923850270654

theorem good0 : Dense 1 0 sample0 ∧ sample0.length=95 ∧
    column sample0 0=20 ∧ [2, 7, 12, 17, 22, 147] ⊆ sample0 := by
  have g : Good sample0 := check 148 618665736841621201454937283818457923850270654 (by decide) (by decide +kernel)
  refine ⟨⟨g,by decide,?_⟩,by decide,by decide,by decide⟩
  intro z hi ne nv
  have : z=2 ∨ z=3 ∨ z=4 := by omega
  rcases this with rfl|rfl|rfl <;> decide
#print axioms good0
end Eleven.V0
