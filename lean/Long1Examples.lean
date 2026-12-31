import LongMargin
namespace Eleven.V1
open Columns Saturation PairCut
set_option maxHeartbeats 4200000
set_option maxRecDepth 4096

def sample0 := photo 351056807266140578669669527152495193787004862

theorem good0 : Dense 0 1 sample0 ∧ sample0.length=94 ∧
    column sample0 1=20 ∧ [1, 131, 136, 141, 146] ⊆ sample0 := by
  have g : Good sample0 := check 148 351056807266140578669669527152495193787004862 (by decide) (by decide +kernel)
  refine ⟨⟨g,by decide,?_⟩,by decide,by decide,by decide⟩
  intro z hi ne nv
  have : z=2 ∨ z=3 ∨ z=4 := by omega
  rcases this with rfl|rfl|rfl <;> decide
#print axioms good0

def sample1 := photo 172648126264176471938268993598965483004950462

theorem good1 : Dense 0 1 sample1 ∧ sample1.length=94 ∧
    column sample1 1=20 ∧ [1, 121, 136, 141, 146] ⊆ sample1 := by
  have g : Good sample1 := check 148 172648126264176471938268993598965483004950462 (by decide) (by decide +kernel)
  refine ⟨⟨g,by decide,?_⟩,by decide,by decide,by decide⟩
  intro z hi ne nv
  have : z=2 ∨ z=3 ∨ z=4 := by omega
  rcases this with rfl|rfl|rfl <;> decide
#print axioms good1

def sample2 := photo 621543331772484465382953661232305875273510774

theorem good2 : Dense 0 1 sample2 ∧ sample2.length=94 ∧
    column sample2 1=20 ∧ [1, 6, 11, 16, 21] ⊆ sample2 := by
  have g : Good sample2 := check 148 621543331772484465382953661232305875273510774 (by decide) (by decide +kernel)
  refine ⟨⟨g,by decide,?_⟩,by decide,by decide,by decide⟩
  intro z hi ne nv
  have : z=2 ∨ z=3 ∨ z=4 := by omega
  rcases this with rfl|rfl|rfl <;> decide
#print axioms good2
end Eleven.V1
