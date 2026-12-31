import LongMargin
namespace Eleven.V2
open Columns Saturation PairCut
set_option maxHeartbeats 4200000
set_option maxRecDepth 4096

def sample0 := photo 702113784665759770461792813672377612278626238

theorem good0 : Dense 0 2 sample0 ∧ sample0.length=95 ∧
    column sample0 2=20 ∧ [1, 126, 131, 136, 141, 146] ⊆ sample0 := by
  have g : Good sample0 := check 148 702113784665759770461792813672377612278626238 (by decide) (by decide +kernel)
  refine ⟨⟨g,by decide,?_⟩,by decide,by decide,by decide⟩
  intro z hi ne nv
  have : z=1 ∨ z=3 ∨ z=4 := by omega
  rcases this with rfl|rfl|rfl <;> decide
#print axioms good0
end Eleven.V2
