import AllPairs
namespace Sextant.V2
open Columns Saturation PairCut
set_option maxHeartbeats 4200000
set_option maxRecDepth 4096

def sample0 := photo 701852424514557203317384309045018399763381742

theorem good0 : Dense 3 2 sample0 ∧ sample0.length=94 ∧
    column sample0 2=21 ∧ [129, 134, 139, 144] ⊆ sample0 := by
  have g : Good sample0 := check 148 701852424514557203317384309045018399763381742 (by decide) (by decide +kernel)
  refine ⟨⟨g,by decide,?_⟩,by decide,by decide,by decide⟩
  intro z hi ne nv
  have : z=0 ∨ z=1 ∨ z=4 := by omega
  rcases this with rfl|rfl|rfl <;> decide
#print axioms good0

def sample1 := photo 690603702338494729837343993767994981980167926

theorem good1 : Dense 3 2 sample1 ∧ sample1.length=94 ∧
    column sample1 2=21 ∧ [4, 9, 14, 19] ⊆ sample1 := by
  have g : Good sample1 := check 148 690603702338494729837343993767994981980167926 (by decide) (by decide +kernel)
  refine ⟨⟨g,by decide,?_⟩,by decide,by decide,by decide⟩
  intro z hi ne nv
  have : z=0 ∨ z=1 ∨ z=4 := by omega
  rcases this with rfl|rfl|rfl <;> decide
#print axioms good1
end Sextant.V2
