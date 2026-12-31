import AllPairs
namespace Sextant.V4
open Columns Saturation PairCut
set_option maxHeartbeats 4200000
set_option maxRecDepth 4096

def sample0 := photo 667587022977150193063328147015510486205007838

theorem good0 : Dense 3 4 sample0 ∧ sample0.length=94 ∧
    column sample0 4=21 ∧ [4, 9, 139, 144] ⊆ sample0 := by
  have g : Good sample0 := check 148 667587022977150193063328147015510486205007838 (by decide) (by decide +kernel)
  refine ⟨⟨g,by decide,?_⟩,by decide,by decide,by decide⟩
  intro z hi ne nv
  have : z=0 ∨ z=1 ∨ z=2 := by omega
  rcases this with rfl|rfl|rfl <;> decide
#print axioms good0
end Sextant.V4
