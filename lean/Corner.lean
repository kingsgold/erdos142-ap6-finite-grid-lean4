import Trim

/- Eight holes at most. Three early holes at 1,2,3 force the late
   positions 27 and 29 to be occupied. This handles the one edge for
   which nine disjoint obligations are not available in the coloring. -/
namespace Tiles
open Columns Rim Packed PairCut
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

def digit (start t w i : Nat) := if start≤i ∧ i<start+6 then stripe t w 6 (i-start) else 0

def seen (z i : Nat) := (if i ∈ [1,2,3,z] then low 6480 else 0) |||
    digit 4 11 1 i ||| digit 10 8 6 i ||| digit 16 5 36 i ||| stripe 0 216 30 i

def alive (z : Nat) := both [1,2,3,4,5] (fun d =>
  both (List.range (30-5*d)) (fun a => seen z a ||| seen z (a+d) ||| seen z (a+2*d) |||
      seen z (a+3*d) ||| seen z (a+4*d) ||| seen z (a+5*d)) (low 6480)) (low 6480)

private theorem showDigit {j w t a i : Nat} (bounds : a ≤ i ∧ i<a+6)
    (pos : 0<w) (size : 6480 ≤ 6*w*2^t) (hj : j<6480)
    (eq : j%(6*w)/w=i-a) : (digit a t w i).testBit j=true := by
  rw [digit,ite_eq_left bounds,stripe_bit pos (by omega) (Nat.lt_of_lt_of_le hj size),eq]
  simp

private theorem modDiv {j i m w : Nat} (r q : Nat) (e : j=r+m*w*q)
    (h : r<m*w) (lo : i*w≤r) (hi : r<(i+1)*w) : j%(m*w)/w=i := by
  rw [e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]
  exact Nat.div_eq_of_lt_le lo hi

private theorem corner_aux {H : List Nat} {z : Nat} (g : hits H) (sz : H.length≤8)
    (bound : ∀ i∈H, i<30) (sub : [1,2,3,z] ⊆ H) (far : 22≤z) (none : alive z=0) : False := by
  obtain ⟨a,ma,ha⟩ := blockHole g 4 (by decide)
  obtain ⟨b,mb,hb⟩ := blockHole g 10 (by decide)
  obtain ⟨c,mc,hc⟩ := blockHole g 16 (by decide)
  let D := a::b::c::[1,2,3,z]
  have nd : D.Nodup := by simp [D]; omega
  have take : D ⊆ H := by
    intro i hi
    change i ∈ a::b::c::[1,2,3,z] at hi
    rcases List.mem_cons.mp hi with rfl|m
    · exact ma
    rcases List.mem_cons.mp m with rfl|m
    · exact mb
    rcases List.mem_cons.mp m with rfl|m
    · exact mc
    exact sub m
  have spare : ∃ t<30, H ⊆ t::D := by
    by_cases e : ∀ i∈H, i∈D
    · exact ⟨a,by omega,fun i hi => List.mem_cons_of_mem _ (e _ hi)⟩
    obtain ⟨t,h⟩ := Classical.not_forall.mp e
    obtain ⟨mt,nt⟩ := Decidable.not_imp_iff_and_not.mp h
    refine ⟨t,bound t mt,exact_holes (List.nodup_cons.mpr ⟨nt,nd⟩) ?_ (by simp [D]; omega)⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl|m
    · exact mt
    exact take m
  obtain ⟨t,ht,cover⟩ := spare
  let j := a-4+6*(b-10)+36*(c-16)+216*t
  have hj : j<6480 := by unfold j; omega
  have one {i} (hi : i∈H) : (seen z i).testBit j=true := by
    simp only [seen,Nat.testBit_or,Bool.or_eq_true]
    have hit := cover hi
    change i ∈ t::a::b::c::[1,2,3,z] at hit
    rcases List.mem_cons.mp hit with rfl|m
    · right
      rw [stripe_bit (by decide) ht (Nat.lt_of_lt_of_le hj (by decide)),decide_eq_true_eq]
      apply modDiv j 0 <;> unfold j <;> omega
    left
    rcases List.mem_cons.mp m with rfl|m
    · left; left; right
      apply showDigit ha (by decide) (by decide) hj
      apply modDiv (i-4) ((b-10)+6*(c-16)+36*t) <;> first | (unfold j; omega) | omega
    rcases List.mem_cons.mp m with rfl|m
    · left; right
      apply showDigit hb (by decide) (by decide) hj
      apply modDiv (a-4+6*(i-10)) ((c-16)+6*t) <;> first | (unfold j; omega) | omega
    rcases List.mem_cons.mp m with rfl|m
    · right
      apply showDigit hc (by decide) (by decide) hj
      apply modDiv (a-4+6*(b-10)+36*(i-16)) t <;> first | (unfold j; omega) | omega
    left; left; left
    rw [ite_eq_left m,low_bit,decide_eq_true hj]
  have init : (low 6480).testBit j=true := by rw [low_bit,decide_eq_true hj]
  have yes : (alive z).testBit j=true := by
    refine (both_bit ..).mpr ⟨init,fun d hd => (both_bit ..).mpr ⟨init,fun x hx => ?_⟩⟩
    simp at hd
    have := List.mem_range.mp hx
    simp only [Nat.testBit_or,Bool.or_eq_true,or_assoc]
    rcases g d (by omega) (by omega) x (by omega) with h|h|h|h|h|h <;> simp [one h]
  simp [none] at yes

theorem corner {H : List Nat} (g : hits H) (sz : H.length≤8) (bound : ∀ i∈H, i<30)
    (a : 1 ∈ H) (b : 2 ∈ H) (c : 3 ∈ H) (late : 27 ∈ H ∨ 29 ∈ H) : False := by
  rcases late with h|h
  · apply corner_aux (z:=27) g sz bound _ (by decide) (by decide)
    simp [List.cons_subset,a,b,c,h]
  · apply corner_aux (z:=29) g sz bound _ (by decide) (by decide)
    simp [List.cons_subset,a,b,c,h]

#print axioms corner
end Tiles
