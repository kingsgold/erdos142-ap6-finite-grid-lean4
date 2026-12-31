import ThirdThree
import ThirdEdges
import Twin

namespace Third
open Columns Saturation PairCut

/-- Each edge of the forbidden triangle occurs at the same density bound. -/
theorem edges : (∃ s, Dense s ∧ s.length=94 ∧ [6,146] ⊆ s) ∧
    (∃ s, Dense s ∧ s.length=94 ∧ [6,11] ⊆ s) ∧
    (∃ s, Dense s ∧ s.length=94 ∧ [11,146] ⊆ s) := by
  refine ⟨⟨example0,good0.1,good0.2.1,?_⟩,⟨example1,good1.1,good1.2.1,?_⟩,
    ⟨example2,good2.1,good2.2.1,?_⟩⟩
  · exact fun _ m => good0.2.2.2 (List.mem_cons_of_mem 1 m)
  · exact fun _ m => good1.2.2.2 (List.mem_cons_of_mem 1 m)
  · exact fun _ m => good2.2.2.2 (List.mem_cons_of_mem 1 m)

theorem sharp : (∀ s, Dense s → s.length ≤ 94) ∧ (∃ s, Dense s ∧ s.length=94) :=
  ⟨fun _ h => (bound three_sites h).1,example0,good0.1,good0.2.1⟩

theorem profile94 {s : List Nat} (h : Dense s) (sz : s.length=94) :
    profile s=[3,23,23,22,23] ∨ profile s=[2,23,23,23,23] :=
  (bound three_sites h).2 sz

/-- No saturation or ordering assumptions. -/
theorem floors {s : List Nat} (g : Good s) (n : 96≤s.length) :
    s.length ≤ column s 0 + 90 ∧ s.length ≤ column s 2 + 90 :=
  floors_if three_sites g n

theorem both_six {s : List Nat} (g : Good s) (n : 96≤s.length) :
    6≤column s 0 ∧ 6≤column s 2 := by
  obtain ⟨a,b⟩ := floors g n
  omega

theorem thin_sharp :
    (∀ s, Good s → (column s 0≤5 ∨ column s 2≤5) → s.length≤95) ∧
    (∃ s, Good s ∧ (column s 0≤5 ∨ column s 2≤5) ∧ s.length=95) := by
  constructor
  · intro s g low
    by_cases n : 96≤s.length
    · obtain ⟨a,b⟩ := both_six g n
      omega
    omega
  · have sz : column Strip.large 0=5 := (List.cons.inj Strip.large_ok.2.2).1
    exact ⟨Strip.large,Strip.large_ok.1.1,.inl (by omega),Strip.large_ok.2.1⟩

theorem thirtySeven : Zero.Exact Zero.allPhotos 37 (At 0) := album three_sites

theorem seventyFour : Census := census_if three_sites

#print axioms edges
#print axioms sharp
#print axioms profile94
#print axioms floors
#print axioms both_six
#print axioms thin_sharp
#print axioms thirtySeven
#print axioms seventyFour
end Third
