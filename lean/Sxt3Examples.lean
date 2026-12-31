import AllPairs
namespace Sextant.V3
open Columns Saturation PairCut
set_option maxHeartbeats 4200000
set_option maxRecDepth 4096

def sample0 := photo 351056887089832522248459673642890100483800558

theorem good0 : Dense 1 3 sample0 ∧ sample0.length=95 ∧
    column sample0 3=21 ∧ [2, 7, 12, 17, 147] ⊆ sample0 := by
  have g : Good sample0 := check 148 351056887089832522248459673642890100483800558 (by decide) (by decide +kernel)
  refine ⟨⟨g,by decide,?_⟩,by decide,by decide,by decide⟩
  intro z hi ne nv
  have : z=0 ∨ z=2 ∨ z=4 := by omega
  rcases this with rfl|rfl|rfl <;> decide
#print axioms good0

def sample1 := photo 351056866486797973563985858914597838530264558

theorem good1 : Dense 1 3 sample1 ∧ sample1.length=95 ∧
    column sample1 3=21 ∧ [2, 7, 12, 17, 147] ⊆ sample1 := by
  have g : Good sample1 := check 148 351056866486797973563985858914597838530264558 (by decide) (by decide +kernel)
  refine ⟨⟨g,by decide,?_⟩,by decide,by decide,by decide⟩
  intro z hi ne nv
  have : z=0 ∨ z=2 ∨ z=4 := by omega
  rcases this with rfl|rfl|rfl <;> decide
#print axioms good1

def sample2 := photo 351056887089832522248459673642890100550909420

theorem good2 : Dense 1 3 sample2 ∧ sample2.length=95 ∧
    column sample2 3=21 ∧ [2, 7, 12, 17, 147] ⊆ sample2 := by
  have g : Good sample2 := check 148 351056887089832522248459673642890100550909420 (by decide) (by decide +kernel)
  refine ⟨⟨g,by decide,?_⟩,by decide,by decide,by decide⟩
  intro z hi ne nv
  have : z=0 ∨ z=2 ∨ z=4 := by omega
  rcases this with rfl|rfl|rfl <;> decide
#print axioms good2

def sample3 := photo 351056866486797973563985858914597838597373420

theorem good3 : Dense 1 3 sample3 ∧ sample3.length=95 ∧
    column sample3 3=21 ∧ [2, 7, 12, 17, 147] ⊆ sample3 := by
  have g : Good sample3 := check 148 351056866486797973563985858914597838597373420 (by decide) (by decide +kernel)
  refine ⟨⟨g,by decide,?_⟩,by decide,by decide,by decide⟩
  intro z hi ne nv
  have : z=0 ∨ z=2 ∨ z=4 := by omega
  rcases this with rfl|rfl|rfl <;> decide
#print axioms good3

def sample4 := photo 351056887172909192836641070631445769462726124

theorem good4 : Dense 1 3 sample4 ∧ sample4.length=95 ∧
    column sample4 3=21 ∧ [2, 7, 12, 17, 147] ⊆ sample4 := by
  have g : Good sample4 := check 148 351056887172909192836641070631445769462726124 (by decide) (by decide +kernel)
  refine ⟨⟨g,by decide,?_⟩,by decide,by decide,by decide⟩
  intro z hi ne nv
  have : z=0 ∨ z=2 ∨ z=4 := by omega
  rcases this with rfl|rfl|rfl <;> decide
#print axioms good4

def sample5 := photo 351056866569874644152167255903153507509190124

theorem good5 : Dense 1 3 sample5 ∧ sample5.length=95 ∧
    column sample5 3=21 ∧ [2, 7, 12, 17, 147] ⊆ sample5 := by
  have g : Good sample5 := check 148 351056866569874644152167255903153507509190124 (by decide) (by decide +kernel)
  refine ⟨⟨g,by decide,?_⟩,by decide,by decide,by decide⟩
  intro z hi ne nv
  have : z=0 ∨ z=2 ∨ z=4 := by omega
  rcases this with rfl|rfl|rfl <;> decide
#print axioms good5
end Sextant.V3
