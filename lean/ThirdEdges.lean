import ThirdRoute
namespace Third
open Columns Saturation PairCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

def example0 := photo 175528443529339385388945834109454111974798830

theorem good0 : Dense example0 ∧ example0.length=94 ∧
    profile example0=[3,23,23,22,23] ∧ [1, 6, 146] ⊆ example0 := by
  have g : Good example0 := check 148 175528443529339385388945834109454111974798830 (by decide) (by decide +kernel)
  exact ⟨⟨g,by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩
#print axioms good0

def example1 := photo 443137045971707006055519491455924930541960686

theorem good1 : Dense example1 ∧ example1.length=94 ∧
    profile example1=[3,23,23,22,23] ∧ [1, 6, 11] ⊆ example1 := by
  have g : Good example1 := check 148 443137045971707006055519491455924930541960686 (by decide) (by decide +kernel)
  exact ⟨⟨g,by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩
#print axioms good1

def example2 := photo 694020769934688429327090737440574792986967470

theorem good2 : Dense example2 ∧ example2.length=94 ∧
    profile example2=[3,23,23,22,23] ∧ [1, 11, 146] ⊆ example2 := by
  have g : Good example2 := check 148 694020769934688429327090737440574792986967470 (by decide) (by decide +kernel)
  exact ⟨⟨g,by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩
#print axioms good2
end Third
