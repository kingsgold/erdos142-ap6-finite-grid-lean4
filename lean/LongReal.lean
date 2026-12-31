import Pair

/- Extract the in-range set before importing the large proof tables.
   The mask-size argument is the structural one from Columns.finish_half. -/
namespace Eleven
open Columns Saturation PairCut
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

private def core (l : List Nat) := (List.range 149).filter (fun x => decide (0 < x ∧ x ∈ l))

private theorem core_good {l : List Nat} (f : Free l) : Good (core l) := by
  have sub : core l ⊆ l := fun _ h => (of_decide_eq_true (List.mem_filter.mp h).2).2
  refine ⟨List.filter_sublist.nodup List.nodup_range,?_,?_⟩
  · intro x hx
    simp [core] at hx
    omega
  · intro a d hd h0 h1 h2 h3 h4 h5
    exact f a d hd (sub h0) (sub h1) (sub h2) (sub h3) (sub h4) (sub h5)

private theorem keep {r : Nat} {w l : List Nat} (hr : r < 5) (nd : w.Nodup)
    (loc : ∀ x ∈ w, x ∈ (List.range 30).map (point r) ∧ x ≤ 148)
    (sub : w ⊆ l) : w.length ≤ column (core l) r := by
  apply nd.length_le_of_subset (l₂ := openCol (core l) r)
  intro x hx
  have ml := sub hx
  obtain ⟨mem,lim⟩ := loc x hx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
  simp only [openCol,core,List.mem_filter,List.mem_range,decide_eq_true_eq,beq_iff_eq]
  unfold point at *
  exact ⟨⟨by omega,by omega,ml⟩,by omega⟩

private theorem fixed_length {r m : Nat} {l : List Nat} (hr : r < 5)
    (hm : m ∈ allowed r) (sub : sites r m ⊆ l) : 23 ≤ column (core l) r := by
  have check : bank.all (fun b => ((List.range 30).filter b.testBit).length == 23) = true := by decide +kernel
  have ok : m ∈ bank := by
    unfold allowed at hm
    split at hm
    · simp [shortBank] at hm
      rcases hm with rfl|rfl <;> decide
    · exact hm
  have sz : (sites r m).length = 23 := by
    rw [sites,List.length_map]
    exact beq_iff_eq.mp (List.all_eq_true.mp check m ok)
  have nd : (sites r m).Nodup := by
    apply List.Pairwise.map (point r) _ (List.filter_sublist.nodup List.nodup_range)
    intro a b ne
    unfold point
    omega
  rw [← sz]
  apply keep hr nd _ sub
  intro x hx
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  obtain ⟨ir,hb⟩ := List.mem_filter.mp hi
  have lt := List.mem_range.mp ir
  refine ⟨List.mem_map.mpr ⟨i,ir,rfl⟩,?_⟩
  unfold point
  by_cases short : 3 ≤ r
  · have nt : m.testBit 29 = false := by
      simp [allowed,short,shortBank] at hm
      rcases hm with rfl|rfl <;> decide
    have ni : i ≠ 29 := by intro e; subst i; simp [nt] at hb
    omega
  · omega

theorem realize {l : List Nat} (f : Free l) :
    ∃ s, Good s ∧ (∀ c, c<5 → ∀ m∈allowed c, sites c m ⊆ l → 23 ≤ column s c) ∧
      ∀ c, c<5 → ∀ w : List Nat, w.Nodup → Loc w c → w ⊆ l → w.length ≤ column s c := by
  refine ⟨core l,core_good f,?_,?_⟩
  · exact fun _ hi _ hm sub => fixed_length hi hm sub
  · exact fun _ hi _ nd loc sub => keep hi nd loc sub

#print axioms realize
end Eleven
