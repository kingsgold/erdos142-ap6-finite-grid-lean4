import FlankMargin
namespace Flank.V4
open Columns Saturation PairCut
set_option maxHeartbeats 4200000
set_option maxRecDepth 4096

def sample0 := photo 175528443576070012594797888362243173903203294

theorem good0 : Eleven.Dense 0 4 sample0 ∧ sample0.length=94 ∧
    column sample0 4=20 ∧ [1, 6, 11, 16, 146] ⊆ sample0 := by
  have g : Good sample0 := check 148 175528443576070012594797888362243173903203294 (by decide) (by decide +kernel)
  refine ⟨⟨g,by decide,?_⟩,by decide,by decide,by decide⟩
  intro z hi ne nv
  have : z=1 ∨ z=2 ∨ z=3 := by omega
  rcases this with rfl|rfl|rfl <;> decide
#print axioms good0

def sample1 := photo 175528402370000915225850258905657551625288670

theorem good1 : Eleven.Dense 0 4 sample1 ∧ sample1.length=94 ∧
    column sample1 4=20 ∧ [1, 6, 11, 26, 146] ⊆ sample1 := by
  have g : Good sample1 := check 148 175528402370000915225850258905657551625288670 (by decide) (by decide +kernel)
  refine ⟨⟨g,by decide,?_⟩,by decide,by decide,by decide⟩
  intro z hi ne nv
  have : z=1 ∨ z=2 ∨ z=3 := by omega
  rcases this with rfl|rfl|rfl <;> decide
#print axioms good1

def sample2 := photo 264724620228574416159924949823613689549257694

theorem good2 : Eleven.Dense 0 4 sample2 ∧ sample2.length=94 ∧
    column sample2 4=20 ∧ [1, 6, 11, 16, 21] ⊆ sample2 := by
  have g : Good sample2 := check 148 264724620228574416159924949823613689549257694 (by decide) (by decide +kernel)
  refine ⟨⟨g,by decide,?_⟩,by decide,by decide,by decide⟩
  intro z hi ne nv
  have : z=1 ∨ z=2 ∨ z=3 := by omega
  rcases this with rfl|rfl|rfl <;> decide
#print axioms good2

def sample3 := photo 667583043138057338155087284679703080153839550

theorem good3 : Eleven.Dense 0 4 sample3 ∧ sample3.length=94 ∧
    column sample3 4=20 ∧ [1, 131, 136, 141, 146] ⊆ sample3 := by
  have g : Good sample3 := check 148 667583043138057338155087284679703080153839550 (by decide) (by decide +kernel)
  refine ⟨⟨g,by decide,?_⟩,by decide,by decide,by decide⟩
  intro z hi ne nv
  have : z=1 ∨ z=2 ∨ z=3 := by omega
  rcases this with rfl|rfl|rfl <;> decide
#print axioms good3

def sample4 := photo 667580735265999411712425685194542776043108286

theorem good4 : Eleven.Dense 0 4 sample4 ∧ sample4.length=94 ∧
    column sample4 4=20 ∧ [1, 126, 136, 141, 146] ⊆ sample4 := by
  have g : Good sample4 := check 148 667580735265999411712425685194542776043108286 (by decide) (by decide +kernel)
  refine ⟨⟨g,by decide,?_⟩,by decide,by decide,by decide⟩
  intro z hi ne nv
  have : z=1 ∨ z=2 ∨ z=3 := by omega
  rcases this with rfl|rfl|rfl <;> decide
#print axioms good4

def sample5 := photo 667580813571028335131547887066561820919527358

theorem good5 : Eleven.Dense 0 4 sample5 ∧ sample5.length=94 ∧
    column sample5 4=20 ∧ [1, 66, 136, 141, 146] ⊆ sample5 := by
  have g : Good sample5 := check 148 667580813571028335131547887066561820919527358 (by decide) (by decide +kernel)
  refine ⟨⟨g,by decide,?_⟩,by decide,by decide,by decide⟩
  intro z hi ne nv
  have : z=1 ∨ z=2 ∨ z=3 := by omega
  rcases this with rfl|rfl|rfl <;> decide
#print axioms good5
end Flank.V4
