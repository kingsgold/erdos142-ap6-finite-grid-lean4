import FlankMargin
namespace Flank.V3
open Columns Saturation PairCut
set_option maxHeartbeats 4200000
set_option maxRecDepth 4096

def sample0 := photo 155385769766434737856874989329758726981089198

theorem good0 : Eleven.Dense 0 3 sample0 ∧ sample0.length=94 ∧
    column sample0 3=20 ∧ [1, 131, 136, 141, 146] ⊆ sample0 := by
  have g : Good sample0 := check 148 155385769766434737856874989329758726981089198 (by decide) (by decide +kernel)
  refine ⟨⟨g,by decide,?_⟩,by decide,by decide,by decide⟩
  intro z hi ne nv
  have : z=1 ∨ z=2 ∨ z=4 := by omega
  rcases this with rfl|rfl|rfl <;> decide
#print axioms good0

def sample1 := photo 690427377791507279618553860343000394740070318

theorem good1 : Eleven.Dense 0 3 sample1 ∧ sample1.length=94 ∧
    column sample1 3=20 ∧ [1, 106, 136, 141, 146] ⊆ sample1 := by
  have g : Good sample1 := check 148 690427377791507279618553860343000394740070318 (by decide) (by decide +kernel)
  refine ⟨⟨g,by decide,?_⟩,by decide,by decide,by decide⟩
  intro z hi ne nv
  have : z=1 ∨ z=2 ∨ z=4 := by omega
  rcases this with rfl|rfl|rfl <;> decide
#print axioms good1

def sample2 := photo 679366164004197917354599445617279272291858366

theorem good2 : Eleven.Dense 0 3 sample2 ∧ sample2.length=94 ∧
    column sample2 3=20 ∧ [1, 111, 131, 141, 146] ⊆ sample2 := by
  have g : Good sample2 := check 148 679366164004197917354599445617279272291858366 (by decide) (by decide +kernel)
  refine ⟨⟨g,by decide,?_⟩,by decide,by decide,by decide⟩
  intro z hi ne nv
  have : z=1 ∨ z=2 ∨ z=4 := by omega
  rcases this with rfl|rfl|rfl <;> decide
#print axioms good2
end Flank.V3
