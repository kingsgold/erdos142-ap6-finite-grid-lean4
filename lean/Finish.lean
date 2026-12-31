import Sharp

namespace Columns
open Saturation
set_option maxHeartbeats 1600000

/-- Remaining input to the conditional proof. No k=4 disjunct remains. -/
def Five : Prop := ∀ a b c u v, [a,b,c,u,v].Perm [0,1,2,3,4] → a<b → b<c →
  oriented u v → ∀ A ∈ allowed a, ∀ B ∈ allowed b, ∀ C ∈ allowed c,
  ∀ k, 5 ≤ k → k ≤ 13 →
  ∀ U V : List Nat, U.Nodup → V.Nodup → U.length = k → V.length = 27-k →
  (∀ x ∈ U, x ∈ (List.range 30).map (point u) ∧ x ≤ 148) →
  (∀ x ∈ V, x ∈ (List.range 30).map (point v) ∧ x ≤ 148) →
  ¬ Free (sites a A ++ sites b B ++ sites c C ++ U ++ V)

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
  have check : bank.all (fun b => ((List.range 30).filter b.testBit).length == 23) = true := by decide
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

/-- Consume the unconditional four-column theorem in the original data format. -/
theorem finish_half (rem : Five) : Half := by
  intro a b c u v p ab bc side A ma B mb C mc k lo hi U V du dv su sv lu lv _
  by_cases big : 5 ≤ k
  · exact rem a b c u v p ab bc side A ma B mb C mc k big hi U V du dv su sv lu lv
  intro f
  let l := sites a A ++ sites b B ++ sites c C ++ U ++ V
  have g : Good (core l) := core_good f
  have bounds : ∀ x ∈ [a,b,c,u,v], x < 5 := by
    intro x hx
    have z := p.mem_iff.mp hx
    simp at z
    omega
  have ru := bounds u (by simp)
  have fa : 23 ≤ column (core l) a := fixed_length (bounds a (by simp)) ma (by intro x h; simp [l,h])
  have fb : 23 ≤ column (core l) b := fixed_length (bounds b (by simp)) mb (by intro x h; simp [l,h])
  have fc : 23 ≤ column (core l) c := fixed_length (bounds c (by simp)) mc (by intro x h; simp [l,h])
  have fv : V.length ≤ column (core l) v := keep (bounds v (by simp)) dv lv (by intro x h; simp [l,h])
  have fu : U.length ≤ column (core l) u := keep ru du lu (by intro x h; simp [l,h])
  have four : Four.full (core l) u := by
    intro z hz ne
    apply Nat.le_antisymm (cap allSlices _ g z)
    have hz' : z ∈ [0,1,2,3,4] := by simp; omega
    have pos := p.mem_iff.mpr hz'
    simp at pos
    rcases pos with rfl|rfl|rfl|rfl|rfl <;> omega
  have impossible := Four.column_cap g ru four
  split at impossible <;> omega

theorem remaining (rem : Five) : ResidualCheck := by_half (finish_half rem)

theorem final_cut (rem : Five) (s : List Nat) (g : Good s) (sz : 96 ≤ s.length) :
    (profile s).count 23 ≤ 2 ∧ ∀ x ∈ profile s, 6 ≤ x :=
  transfer domain (remaining rem) s g sz

#print axioms finish_half
#print axioms remaining
#print axioms final_cut
end Columns
