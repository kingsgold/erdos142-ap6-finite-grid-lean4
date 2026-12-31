import TenMargin
namespace Decade.V0
open Columns Saturation PairCut
set_option maxHeartbeats 4200000
set_option maxRecDepth 4096

def sample0 := photo 351056804760770998098745867058456217220216766

theorem good0 : Dense 0 sample0 ∧ sample0.length=95 ∧
    column sample0 0=21 ∧ [2, 7, 12, 17, 147] ⊆ sample0 := by
  have g : Good sample0 := check 148 351056804760770998098745867058456217220216766 (by decide) (by decide +kernel)
  refine ⟨⟨g,by decide,?_⟩,by decide,by decide,by decide⟩
  intro z hi ne nv
  change z≠1 at ne
  have : z=2 ∨ z=3 ∨ z=4 := by omega
  rcases this with rfl|rfl|rfl <;> decide
#print axioms good0

def sample1 := photo 529462756047498708888794410727864477826348990

theorem good1 : Dense 0 sample1 ∧ sample1.length=95 ∧
    column sample1 0=21 ∧ [2, 7, 12, 17, 22] ⊆ sample1 := by
  have g : Good sample1 := check 148 529462756047498708888794410727864477826348990 (by decide) (by decide +kernel)
  refine ⟨⟨g,by decide,?_⟩,by decide,by decide,by decide⟩
  intro z hi ne nv
  change z≠1 at ne
  have : z=2 ∨ z=3 ∨ z=4 := by omega
  rcases this with rfl|rfl|rfl <;> decide
#print axioms good1

def sample2 := photo 607515459788084925231554222955425626511437690

theorem good2 : Dense 0 sample2 ∧ sample2.length=92 ∧
    column sample2 0=21 ∧ [22, 147] ⊆ sample2 := by
  have g : Good sample2 := check 148 607515459788084925231554222955425626511437690 (by decide) (by decide +kernel)
  refine ⟨⟨g,by decide,?_⟩,by decide,by decide,by decide⟩
  intro z hi ne nv
  change z≠1 at ne
  have : z=2 ∨ z=3 ∨ z=4 := by omega
  rcases this with rfl|rfl|rfl <;> decide
#print axioms good2
end Decade.V0
