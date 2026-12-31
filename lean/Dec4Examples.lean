import TenMargin
namespace Decade.V4
open Columns Saturation PairCut
set_option maxHeartbeats 4200000
set_option maxRecDepth 4096

def sample0 := photo 478024496979887573913131646124521503351306174

theorem good0 : Dense 4 sample0 ∧ sample0.length=94 ∧
    column sample0 4=21 ∧ [1, 136, 141, 146] ⊆ sample0 := by
  have g : Good sample0 := check 148 478024496979887573913131646124521503351306174 (by decide) (by decide +kernel)
  refine ⟨⟨g,by decide,?_⟩,by decide,by decide,by decide⟩
  intro z hi ne nv
  change z≠0 at ne
  have : z=1 ∨ z=2 ∨ z=3 := by omega
  rcases this with rfl|rfl|rfl <;> decide
#print axioms good0
end Decade.V4
