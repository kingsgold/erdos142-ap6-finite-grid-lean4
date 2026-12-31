import FlankMargin
namespace Flank.V13
open Columns Saturation PairCut
set_option maxHeartbeats 4200000
set_option maxRecDepth 4096

def sample0 := photo 690603722999288822630762263593533736088366966

theorem good0 : Eleven.Dense 1 3 sample0 ∧ sample0.length=95 ∧
    column sample0 3=20 ∧ [2, 127, 132, 137, 142, 147] ⊆ sample0 := by
  have g : Good sample0 := check 148 690603722999288822630762263593533736088366966 (by decide) (by decide +kernel)
  refine ⟨⟨g,by decide,?_⟩,by decide,by decide,by decide⟩
  intro z hi ne nv
  have : z=0 ∨ z=2 ∨ z=4 := by omega
  rcases this with rfl|rfl|rfl <;> decide
#print axioms good0
end Flank.V13
