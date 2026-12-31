import MidMargin
namespace Middle
open Columns Saturation PairCut
set_option maxHeartbeats 3400000
set_option maxRecDepth 4096

def example0 := photo 264554389828354122309049034262904997519683452

theorem good0 : Dense 0 example0 ∧ example0.length=94 ∧
    column example0 0=22 ∧ [2, 142, 147] ⊆ example0 := by
  have g : Good example0 := check 148 264554389828354122309049034262904997519683452 (by decide) (by decide +kernel)
  refine ⟨⟨g,by decide,?_⟩,by decide,by decide,by decide⟩
  intro z hi ne nv
  have : z=2 ∨ z=3 ∨ z=4 := by omega
  rcases this with rfl|rfl|rfl <;> decide
#print axioms good0

def example1 := photo 351056887172909192836641061408082519843000052

theorem good1 : Dense 2 example1 ∧ example1.length=94 ∧
    column example1 2=22 ∧ [2, 7, 147] ⊆ example1 := by
  have g : Good example1 := check 148 351056887172909192836641061408082519843000052 (by decide) (by decide +kernel)
  refine ⟨⟨g,by decide,?_⟩,by decide,by decide,by decide⟩
  intro z hi ne nv
  have : z=0 ∨ z=3 ∨ z=4 := by omega
  rcases this with rfl|rfl|rfl <;> decide
#print axioms good1

def example2 := photo 244431452377259885026078162358662581687545710

theorem good2 : Dense 3 example2 ∧ example2.length=94 ∧
    column example2 3=22 ∧ [2, 142, 147] ⊆ example2 := by
  have g : Good example2 := check 148 244431452377259885026078162358662581687545710 (by decide) (by decide +kernel)
  refine ⟨⟨g,by decide,?_⟩,by decide,by decide,by decide⟩
  intro z hi ne nv
  have : z=0 ∨ z=2 ∨ z=4 := by omega
  rcases this with rfl|rfl|rfl <;> decide
#print axioms good2

def example3 := photo 663267310938510301768683565027360726958599124

theorem good3 : Dense 4 example3 ∧ example3.length=94 ∧
    column example3 4=22 ∧ [2, 7, 147] ⊆ example3 := by
  have g : Good example3 := check 148 663267310938510301768683565027360726958599124 (by decide) (by decide +kernel)
  refine ⟨⟨g,by decide,?_⟩,by decide,by decide,by decide⟩
  intro z hi ne nv
  have : z=0 ∨ z=2 ∨ z=3 := by omega
  rcases this with rfl|rfl|rfl <;> decide
#print axioms good3

def example4 := photo 690500801945104367999651032377819101585534842

theorem good4 : Dense 3 example4 ∧ example4.length=94 ∧
    column example4 3=22 ∧ [137, 142, 147] ⊆ example4 := by
  have g : Good example4 := check 148 690500801945104367999651032377819101585534842 (by decide) (by decide +kernel)
  refine ⟨⟨g,by decide,?_⟩,by decide,by decide,by decide⟩
  intro z hi ne nv
  have : z=0 ∨ z=2 ∨ z=4 := by omega
  rcases this with rfl|rfl|rfl <;> decide
#print axioms good4

def example5 := photo 506606681272647886732351237289266894681796414

theorem good5 : Dense 3 example5 ∧ example5.length=93 ∧
    column example5 3=22 ∧ [2, 137] ⊆ example5 := by
  have g : Good example5 := check 148 506606681272647886732351237289266894681796414 (by decide) (by decide +kernel)
  refine ⟨⟨g,by decide,?_⟩,by decide,by decide,by decide⟩
  intro z hi ne nv
  have : z=0 ∨ z=2 ∨ z=4 := by omega
  rcases this with rfl|rfl|rfl <;> decide
#print axioms good5
end Middle
