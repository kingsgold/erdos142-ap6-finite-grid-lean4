import Endpoints
import Pin

namespace Columns
open Saturation Pin
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

def bits (n b : Nat) := (List.range (n+1)).filter b.testBit

private def starts (b d : Nat) : Nat :=
  b &&& (b >>> d) &&& (b >>> (2*d)) &&& (b >>> (3*d)) &&&
    (b >>> (4*d)) &&& (b >>> (5*d))

theorem check (n b : Nat) (nozero : 0 ∉ bits n b)
    (ok : (List.range (n/5+1)).all (fun d => d == 0 || starts b d == 0) = true) :
    Valid n (bits n b) := by
  have bounds : ∀ x ∈ bits n b, 1 ≤ x ∧ x ≤ n := by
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
  have bit : ∀ i ∈ bits n b, b.testBit i = true := fun _ h => (List.mem_filter.mp h).2
  have test := congrArg (fun m : Nat => m.testBit a) zero
  simp only [starts, Nat.testBit_and, Nat.testBit_shiftRight, Nat.zero_testBit,
    Nat.add_comm _ a, bit _ h0, bit _ h1, bit _ h2, bit _ h3, bit _ h4, bit _ h5] at test
  contradiction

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

/-- All columns other than r are saturated, with no selected row 29
    (in zero-based numbering). No assumption on r's own shape. -/
def Pinned (s : List Nat) (r : Nat) := ∀ c, c < 5 → c ≠ r → NoTop s c

theorem pinned_cap (cert : Slices) (s : List Nat) (g : Good s) (r : Nat)
    (hr : r < 5) (h : Pinned s r) : s.length ≤ 94 := by
  have bound := sparse cert s g r hr h
  have c0 := cap cert s g 0
  have c1 := cap cert s g 1
  have c2 := cap cert s g 2
  have c3 := cap cert s g 3
  have c4 := cap cert s g 4
  have sum := mass s
  simp only [profile,List.sum_cons,List.sum_nil] at sum
  have options : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 := by omega
  rcases options with rfl|rfl|rfl|rfl|rfl <;> omega

def w148 := bits 148 175528443508570217741900466415588695506614206
theorem lower148 : Valid 148 w148 ∧ w148.length = 94 :=
  ⟨check _ _ (by decide) (by decide), by decide⟩

def w176 := bits 176 188469493457292493857212707050052545000954793870423998
theorem lower176 : Valid 176 w176 ∧ w176.length = 106 :=
  ⟨check _ _ (by decide) (by decide), by decide⟩

def w180 := bits 180 3015555167950257647015130810197190612052918989453981630
theorem lower180 : Valid 180 w180 ∧ w180.length = 110 :=
  ⟨check _ _ (by decide) (by decide), by decide⟩

def w181 := bits 181 6031108743008493766348410748060606307547397697195407294
theorem lower181 : Valid 181 w181 ∧ w181.length = 110 :=
  ⟨check _ _ (by decide) (by decide), by decide⟩

def w186 := bits 186 192995564728646934486066748060398326709033570603594872766
theorem lower186 : Valid 186 w186 ∧ w186.length = 114 :=
  ⟨check _ _ (by decide) (by decide), by decide⟩

def w201 := bits 201 6321136363299551057574838097686631911709625557116702796216254
theorem lower201 : Valid 201 w201 ∧ w201.length = 122 :=
  ⟨check _ _ (by decide) (by decide), by decide⟩

theorem pinned_lower : Good w148 ∧ Pinned w148 0 ∧ w148.length = 94 := by
  refine ⟨lower148.1,?_,lower148.2⟩
  intro c hc hn
  have options : c=1 ∨ c=2 ∨ c=3 ∨ c=4 := by omega
  rcases options with rfl|rfl|rfl|rfl <;> unfold NoTop <;> decide

theorem lift_multiple (t : Nat) (ht : 0 < t) (s : List Nat) (ok : Valid (5*t) s) :
    Valid (25*t+1) (extend (5*t) s) ∧ (extend (5*t) s).length = 4*s.length+2 := by
  rw [show 25*t = 5*(5*t) by omega]
  apply endpoints _ _ (by omega) ok
  intro h
  obtain ⟨x,hx,lo,hi⟩ := in_slab h
  omega

#print axioms lower148
#print axioms lower176
#print axioms lower180
#print axioms lower181
#print axioms lower186
#print axioms lower201
#print axioms pinned_lower
#print axioms endpoints
#print axioms lift_multiple
end Columns
