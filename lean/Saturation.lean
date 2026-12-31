import Init

/- The lower witnesses are closed proofs. The transfer theorem takes two
   external finite checks as explicit hypotheses, not trusted declarations. -/
namespace Saturation
set_option maxRecDepth 3000
set_option maxHeartbeats 1000000

def Good (s : List Nat) : Prop :=
  s.Nodup ∧ (∀ x ∈ s, 1 ≤ x ∧ x ≤ 148) ∧
  ∀ a d : Nat, 0 < d → a ∈ s → a+d ∈ s → a+2*d ∈ s →
    a+3*d ∈ s → a+4*d ∈ s → a+5*d ∈ s → False

def column (s : List Nat) (r : Nat) := (s.filter fun x => (x-1)%5 == r).length
def profile (s : List Nat) := [column s 0, column s 1, column s 2, column s 3, column s 4]

def readBits (b : Nat) := (List.range 149).filter b.testBit
def fresh := readBits 702113784665759923966357685059531699770030014
def historical := readBits 333791726042940383176369470190451623232206782

private def starts (b d : Nat) : Nat :=
  b &&& (b >>> d) &&& (b >>> (2*d)) &&& (b >>> (3*d)) &&&
    (b >>> (4*d)) &&& (b >>> (5*d))

private theorem valid (b : Nat) (nozero : 0 ∉ readBits b)
    (ok : (List.range 30).all (fun d => d == 0 || starts b d == 0) = true) :
    Good (readBits b) := by
  have bounds : ∀ x ∈ readBits b, 1 ≤ x ∧ x ≤ 148 := by
    intro x hx
    have h := List.mem_range.mp (List.mem_filter.mp hx).1
    have h0 : x ≠ 0 := fun he => nozero (he ▸ hx)
    omega
  refine ⟨List.filter_sublist.nodup List.nodup_range, bounds, ?_⟩
  intro a d hd h0 h1 h2 h3 h4 h5
  have ha := bounds _ h0
  have hz := bounds _ h5
  have step := List.all_eq_true.mp ok d (List.mem_range.mpr (by omega))
  have zero : starts b d = 0 := by
    simp only [Bool.or_eq_true, beq_iff_eq] at step
    omega
  have bit : ∀ i ∈ readBits b, b.testBit i = true := fun _ h => (List.mem_filter.mp h).2
  have test := congrArg (fun m : Nat => m.testBit a) zero
  simp only [starts, Nat.testBit_and, Nat.testBit_shiftRight, Nat.zero_testBit,
    Nat.add_comm _ a, bit _ h0, bit _ h1, bit _ h2, bit _ h3, bit _ h4, bit _ h5] at test
  contradiction

theorem fresh_lower : Good fresh ∧ fresh.length = 95 ∧ profile fresh = [6,23,20,23,23] := by
  exact ⟨valid _ (by decide) (by decide), by decide⟩

theorem historical_lower : Good historical ∧ historical.length = 95 ∧
    profile historical = [5,23,23,21,23] := by
  exact ⟨valid _ (by decide) (by decide), by decide⟩

/-- The *external* column domain check (both C++ programs). -/
def DomainCheck : Prop := ∀ s, Good s → ∀ z ∈ profile s, z ≤ 23

/-- The *external* residual test. For three full columns, a partial left
    column of size k together with 27-k right points must not survive.
    Taking subsets cannot create a progression. -/
def ResidualCheck : Prop :=
  ∀ s, Good s → ∀ x y, (profile s).Perm [23,23,23,x,y] →
    ∀ k, 4 ≤ k → k ≤ 13 → k ≤ x → 27 ≤ k + y → False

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

private theorem reordering {s t : List Nat} (p : s.Perm t) : s.sum = t.sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ h g => exact h.trans g

private theorem split {l : List Nat} (len : l.length = 5) (hot : 3 ≤ l.count 23) :
    ∃ x y : Nat, l.Perm [23,23,23,x,y] := by
  have a : 23 ∈ l := List.count_pos_iff.mp (by omega)
  have b : 23 ∈ l.erase 23 := List.count_pos_iff.mp (by rw [List.count_erase_self]; omega)
  have c : 23 ∈ (l.erase 23).erase 23 := List.count_pos_iff.mp (by
    rw [List.count_erase_self, List.count_erase_self]; omega)
  have p := (List.perm_cons_erase a).trans
    (List.Perm.cons 23 ((List.perm_cons_erase b).trans (List.Perm.cons 23 (List.perm_cons_erase c))))
  generalize (((l.erase 23).erase 23).erase 23) = tail at p
  have ht := p.length_eq
  simp [len] at ht
  match tail with
  | [x,y] => exact ⟨x,y,p⟩
  | [] | [_] | _::_::_::_ => simp at ht

private theorem sum_cap (l : List Nat) (h : ∀ x ∈ l, x ≤ 23) :
    l.sum ≤ 22*l.length + l.count 23 := by
  induction l with
  | nil => decide
  | cons a l ih =>
    have ha := h a (by simp)
    have hi := ih (fun x hx => h x (by simp [hx]))
    rw [List.sum_cons,List.length_cons,List.count_cons]
    split <;> simp_all only [beq_iff_eq] <;> omega

/-- Conditional on the two explicit finite checks, every challenger must
    have at most two saturated columns and at least six points in each. -/
theorem transfer (dom : DomainCheck) (res : ResidualCheck) (s : List Nat)
    (good : Good s) (size : 96 ≤ s.length) :
    (profile s).count 23 ≤ 2 ∧ ∀ x ∈ profile s, 6 ≤ x := by
  have cap := dom s good
  have len : (profile s).length = 5 := rfl
  have w := mass s
  have bound : (profile s).count 23 ≤ 2 := by
    apply Nat.le_of_not_gt
    intro hn
    obtain ⟨x,y,p⟩ := split len hn
    have a := cap x (p.mem_iff.mpr (by simp))
    have b := cap y (p.mem_iff.mpr (by simp))
    have hs := reordering p
    simp only [List.sum_cons,List.sum_nil] at hs
    by_cases h : x ≤ y
    · exact res s good x y p (min x 13) (by omega) (by omega) (by omega) (by omega)
    · have p' := p.trans (List.Perm.cons 23 (List.Perm.cons 23 (List.Perm.cons 23
        (List.Perm.swap y x []))))
      exact res s good y x p' (min y 13) (by omega) (by omega) (by omega) (by omega)
  refine ⟨bound, ?_⟩
  intro x hx
  have p := List.perm_cons_erase hx
  have limit := sum_cap ((profile s).erase x)
    (fun z hz => cap z (p.mem_iff.mpr (List.mem_cons.mpr (Or.inr hz))))
  have hc := p.count_eq 23
  have he := p.length_eq
  have hs := reordering p
  rw [List.count_cons] at hc
  rw [List.length_cons] at he
  rw [List.sum_cons] at hs
  omega

#print axioms fresh_lower
#print axioms historical_lower
#print axioms transfer
end Saturation
