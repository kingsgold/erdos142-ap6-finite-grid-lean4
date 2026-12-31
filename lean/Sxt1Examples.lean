import AllPairs
namespace Sextant.V1
open Columns Saturation PairCut
set_option maxHeartbeats 4200000
set_option maxRecDepth 4096

def sample0 := photo 529462822202053255879396613759895426211233262

theorem good0 : Dense 3 1 sample0 ∧ sample0.length=94 ∧
    column sample0 1=21 ∧ [129, 134, 139, 144] ⊆ sample0 := by
  have g : Good sample0 := check 148 529462822202053255879396613759895426211233262 (by decide) (by decide +kernel)
  refine ⟨⟨g,by decide,?_⟩,by decide,by decide,by decide⟩
  intro z hi ne nv
  have : z=0 ∨ z=2 ∨ z=4 := by omega
  rcases this with rfl|rfl|rfl <;> decide
#print axioms good0

def sample1 := photo 529462311778497962325856929913322247657340400

theorem good1 : Dense 3 1 sample1 ∧ sample1.length=94 ∧
    column sample1 1=21 ∧ [4, 134, 139, 144] ⊆ sample1 := by
  have g : Good sample1 := check 148 529462311778497962325856929913322247657340400 (by decide) (by decide +kernel)
  refine ⟨⟨g,by decide,?_⟩,by decide,by decide,by decide⟩
  intro z hi ne nv
  have : z=0 ∨ z=2 ∨ z=4 := by omega
  rcases this with rfl|rfl|rfl <;> decide
#print axioms good1
end Sextant.V1
