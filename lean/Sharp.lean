import CheckFour
import Prune

namespace Columns.Four
open Saturation
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

private theorem mirrored {s : List Nat} (g : Good s) {r : Nat} (_hr : r < 5)
    (h : full s r) : full (s.map mirror) (mc r) := by
  intro z hz ne
  have flip : mc (mc z) = z ∧ mc z < 5 := by
    have : z=0 ∨ z=1 ∨ z=2 ∨ z=3 ∨ z=4 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl <;> decide
  have diff : mc z ≠ r := by
    intro e
    exact ne (flip.1.symm.trans (congrArg mc e))
  have col := reflect_col g.2.1 (mc z) flip.2
  rw [flip.1] at col
  exact col.trans (h _ flip.2 diff)

/-- The fifth column bound does not assume any missing endpoint. -/
theorem column_cap {s : List Nat} (g : Good s) {r : Nat} (hr : r < 5) (h : full s r) :
    column s r ≤ if r < 3 then 2 else 1 := by
  have : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl
  · exact bound_of 0 check0 s g h
  · exact bound_of 1 check1 s g h
  · rw [← reflect_col g.2.1 2 hr]
    exact bound_of 0 check0 _ (reflect_good g) (mirrored g hr h)
  · exact bound_of 3 check3 s g h
  · rw [← reflect_col g.2.1 4 hr]
    exact bound_of 3 check3 _ (reflect_good g) (mirrored g hr h)

private theorem mass (s : List Nat) : (profile s).sum = s.length := by
  induction s with
  | nil => rfl
  | cons x l ih =>
    have possible : (x-1)%5=0 ∨ (x-1)%5=1 ∨ (x-1)%5=2 ∨ (x-1)%5=3 ∨ (x-1)%5=4 := by omega
    unfold profile column at *
    simp only [List.sum_cons, List.sum_nil] at ih
    rcases possible with h|h|h|h|h <;>
      simp only [List.sum_cons, List.sum_nil, List.filter_cons, h, List.length_cons] <;>
      simp <;> omega

def limit (r : Nat) := if r < 3 then 94 else 93

theorem upper {s : List Nat} (g : Good s) {r : Nat} (hr : r < 5) (h : full s r) :
    s.length ≤ limit r := by
  have bound := column_cap g hr h
  have c0 := cap allSlices s g 0
  have c1 := cap allSlices s g 1
  have c2 := cap allSlices s g 2
  have c3 := cap allSlices s g 3
  have c4 := cap allSlices s g 4
  have sum := mass s
  simp only [profile,List.sum_cons,List.sum_nil] at sum
  have options : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 := by omega
  rcases options with rfl|rfl|rfl|rfl|rfl <;> simp [limit] at bound ⊢ <;> omega

def masks : List Nat := [175528443508570217741900466415588695506614206,
    351056804688078911334084783512478106320236350,
    702113527047096298518453417706256927947480638,
    333791542175346631563780912900550443920768318,
    667583084350693263127561825801100887841536636]

def witness (r : Nat) := bits 148 (masks[r]?.getD 0)

theorem lower (r : Nat) (hr : r < 5) :
    Good (witness r) ∧ full (witness r) r ∧ (witness r).length = limit r := by
  have options : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 := by omega
  have g : Good (witness r) := by
    rcases options with rfl|rfl|rfl|rfl|rfl <;>
      exact check _ _ (by decide) (by decide)
  refine ⟨g,?_,?_⟩
  · have tab : (List.range 5).all (fun i => (List.range 5).all (fun c =>
        i==c || column (witness i) c == 23)) = true := by decide
    intro c hc ne
    have z := List.all_eq_true.mp (List.all_eq_true.mp tab r (List.mem_range.mpr hr)) c
      (List.mem_range.mpr hc)
    simp [Ne.symm ne] at z
    exact z
  · rcases options with rfl|rfl|rfl|rfl|rfl <;> decide

/-- Exact maximum in each of the five possible four-saturated classes. -/
theorem sharp (r : Nat) (hr : r < 5) :
    (∀ s, Good s → full s r → s.length ≤ limit r) ∧
    (∃ s, Good s ∧ full s r ∧ s.length = limit r) :=
  ⟨fun _ g h => upper g hr h, witness r, lower r hr⟩

/-- A saturated column earns at most one additional point over 22. -/
private theorem charge (l : List Nat) (h : ∀ x ∈ l, x ≤ 23) :
    l.sum ≤ 22*l.length + l.count 23 := by
  induction l with
  | nil => decide
  | cons a l ih =>
    have ha := h a (by simp)
    have hi := ih (fun x hx => h x (by simp [hx]))
    rw [List.sum_cons,List.length_cons,List.count_cons]
    split <;> simp_all only [beq_iff_eq] <;> omega

private theorem reach {s : List Nat} (many : 4 ≤ (profile s).count 23) :
    ∃ r < 5, full s r := by
  have pos (z : Nat) : z<5 → z=0 ∨ z=1 ∨ z=2 ∨ z=3 ∨ z=4 := by omega
  simp only [profile,List.count_cons,List.count_nil,beq_iff_eq] at many
  have lim (z : Nat) :
      (if column s z = 23 then 1 else 0) ≤ 1 ∧
        ((if column s z = 23 then 1 else 0) = 0 ∨ column s z = 23) := by
    by_cases h : column s z = 23 <;> simp [h]
  have z0 := lim 0
  have z1 := lim 1
  have z2 := lim 2
  have z3 := lim 3
  have z4 := lim 4
  by_cases a : column s 0 = 23
  · by_cases b : column s 1 = 23
    · by_cases c : column s 2 = 23
      · by_cases d : column s 3 = 23
        · refine ⟨4,by decide,?_⟩
          intro z hz ne
          rcases pos z hz with rfl|rfl|rfl|rfl|rfl <;> first | assumption | contradiction
        · refine ⟨3,by decide,?_⟩
          intro z hz ne
          rcases pos z hz with rfl|rfl|rfl|rfl|rfl <;> omega
      · refine ⟨2,by decide,?_⟩
        intro z hz ne
        rcases pos z hz with rfl|rfl|rfl|rfl|rfl <;> omega
    · refine ⟨1,by decide,?_⟩
      intro z hz ne
      rcases pos z hz with rfl|rfl|rfl|rfl|rfl <;> omega
  · refine ⟨0,by decide,?_⟩
    intro z hz ne
    rcases pos z hz with rfl|rfl|rfl|rfl|rfl <;> omega

private theorem reordering {s t : List Nat} (p : s.Perm t) : s.sum = t.sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ h g => exact h.trans g

/-- Closed, including the original 95-point examples. No three-column oracle. -/
theorem challenger (s : List Nat) (g : Good s) (sz : 95 ≤ s.length) :
    (profile s).count 23 ≤ 3 ∧ ∀ x ∈ profile s, s.length ≤ 91+x := by
  have count : (profile s).count 23 ≤ 3 := by
    apply Nat.le_of_not_gt
    intro excess
    obtain ⟨r,hr,h⟩ := reach excess
    have := upper g hr h
    unfold limit at this
    split at this <;> omega
  refine ⟨count,?_⟩
  intro x hx
  have h := List.perm_cons_erase hx
  have rest := charge ((profile s).erase x)
    (fun z hz => domain s g z (h.mem_iff.mpr (List.mem_cons.mpr (Or.inr hz))))
  have n := h.length_eq
  have len : (profile s).length = 5 := rfl
  have k := h.count_eq 23
  have w := reordering h
  rw [List.length_cons] at n
  rw [List.count_cons] at k
  rw [mass,List.sum_cons] at w
  omega

#print axioms column_cap
#print axioms sharp
#print axioms challenger
end Columns.Four
