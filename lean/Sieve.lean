import Density

/- Four forced holes beyond the first 24 rows. Four disjoint runs of six
   each need a hole. A V-column of size at least 21 has at most ONE other
   hole, with repetition allowed in the encoding. -/
namespace Rim.Sieve
open Columns Packed
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

def size := 38880

def mask (v i : Nat) :=
  let part := if i<6 then stripe 13 1 6 i
              else if i<12 then stripe 11 6 6 (i-6)
              else if i<18 then stripe 8 36 6 (i-12)
              else if i<24 then stripe 5 216 6 (i-18)
              else if i ∈ targets v then low size else 0
  part ||| stripe 0 1296 30 i

def live (v : Nat) := both [1,2,3,4,5] (fun d =>
  both (List.range (30-5*d)) (fun a =>
    mask v a ||| mask v (a+d) ||| mask v (a+2*d) ||| mask v (a+3*d) |||
      mask v (a+4*d) ||| mask v (a+5*d)) (low size)) (low size)

def trigger (v : Nat) (keys : List (List Nat)) := anyOf keys fun key =>
    both key (fun i => low size ^^^ mask v i) (low size)

def verified (v : Nat) (keys : List (List Nat)) := live v &&& trigger v keys = live v

private theorem digit {j m w i : Nat} (r q : Nat) (e : j = r+m*w*q) (h : r<m*w)
    (lo : i*w ≤ r) (hi : r<(i+1)*w) : j % (m*w) / w = i := by
  rw [e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]
  exact Nat.div_eq_of_lt_le lo hi

def code (a b c d t : Nat) := a+6*(b-6)+36*(c-12)+216*(d-18)+1296*t

private theorem decode {v a b c d t : Nat} (ha : a<6) (hb : 6≤b ∧ b<12)
    (hc : 12≤c ∧ c<18) (hd : 18≤d ∧ d<24) (ht : t<30) (i : Nat) (hi : i<30) :
    (mask v i).testBit (code a b c d t) = true ↔ i ∈ t::a::b::c::d::targets v := by
  let j := code a b c d t
  have hj : j<38880 := by unfold j code; omega
  have pos : 25 ≤ tailRow v := by unfold tailRow; split <;> decide
  have y : j % (30*1296)/1296 = t := by apply digit j 0 <;> unfold j code <;> omega
  change (mask v i).testBit j = true ↔ _
  simp only [mask,Nat.testBit_or,Bool.or_eq_true,List.mem_cons,targets,List.not_mem_nil,or_false]
  rw [stripe_bit (by decide) hi (Nat.lt_of_lt_of_le hj (by decide)),y,decide_eq_true_eq]
  split
  · rename_i h
    have x : j % (6*1)/1 = a := by
      apply digit a ((b-6)+6*(c-12)+36*(d-18)+216*t) <;> first | (unfold j code; omega) | omega
    rw [stripe_bit (by decide) h (Nat.lt_of_lt_of_le hj (by decide)),x,decide_eq_true_eq]
    omega
  split
  · have x : j % (6*6)/6 = b-6 := by
      apply digit (a+6*(b-6)) ((c-12)+6*(d-18)+36*t) <;> first | (unfold j code; omega) | omega
    rw [stripe_bit (by decide) (by omega) (Nat.lt_of_lt_of_le hj (by decide)),x,decide_eq_true_eq]
    omega
  split
  · have x : j % (6*36)/36 = c-12 := by
      apply digit (a+6*(b-6)+36*(c-12)) ((d-18)+6*t) <;> first | (unfold j code; omega) | omega
    rw [stripe_bit (by decide) (by omega) (Nat.lt_of_lt_of_le hj (by decide)),x,decide_eq_true_eq]
    omega
  split
  · have x : j % (6*216)/216 = d-18 := by
      apply digit (a+6*(b-6)+36*(c-12)+216*(d-18)) t <;> first | (unfold j code; omega) | omega
    rw [stripe_bit (by decide) (by omega) (Nat.lt_of_lt_of_le hj (by decide)),x,decide_eq_true_eq]
    omega
  split
  · rename_i yes
    rw [low_bit,decide_eq_true (show j<size from hj)]
    exact ⟨fun _ => .inr (.inr (.inr (.inr (.inr yes)))),fun _ => .inl rfl⟩
  · rename_i no
    simp only [Nat.zero_testBit,Bool.false_eq_true,false_or,no,or_false]
    omega

private theorem spare {D H : List Nat} (nd : D.Nodup) (sub : D ⊆ H) (ne : 25 ∈ D)
    (sz : H.length ≤ D.length+1) : ∃ t ∈ H, H ⊆ t::D := by
  by_cases all : ∀ x ∈ H, x ∈ D
  · exact ⟨25,sub ne,fun _ m => List.mem_cons_of_mem _ (all _ m)⟩
  obtain ⟨t,h⟩ := Classical.not_forall.mp all
  obtain ⟨yes,no⟩ := Decidable.not_imp_iff_and_not.mp h
  refine ⟨t,yes,exact_holes (List.nodup_cons.mpr ⟨no,nd⟩) ?_ sz⟩
  intro x hx
  rcases List.mem_cons.mp hx with rfl|m
  · exact yes
  · exact sub m

private theorem witness {v : Nat} {H : List Nat} (g : hits H) (sz : H.length ≤ 9)
    (bound : ∀ i ∈ H, i<30) (sub : targets v ⊆ H) :
    ∃ j<size, (live v).testBit j = true ∧ ∀ i<30, (mask v i).testBit j = true ↔ i ∈ H := by
  obtain ⟨a,ma,ha⟩ := blockHole g 0 (by decide)
  obtain ⟨b,mb,hb⟩ := blockHole g 6 (by decide)
  obtain ⟨c,mc,hc⟩ := blockHole g 12 (by decide)
  obtain ⟨d,md,hd⟩ := blockHole g 18 (by decide)
  let D := a::b::c::d::targets v
  have take : D ⊆ H := by
    intro i hi
    simp only [D,List.mem_cons] at hi
    rcases hi with rfl|rfl|rfl|rfl|m <;> first | assumption | exact sub m
  have nd : D.Nodup := by
    have : 28 ≤ tailRow v := by unfold tailRow; split <;> decide
    simp [D,targets]; omega
  obtain ⟨t,mt,back⟩ := spare nd take (by simp [D,targets]) sz
  have ht := bound _ mt
  let j := code a b c d t
  have hj : j<size := by unfold j code size; omega
  have eq (i : Nat) (hi : i<30) : (mask v i).testBit j = true ↔ i ∈ H := by
    rw [decode ha.2 hb hc hd ht i hi]
    refine ⟨?_,fun m => back m⟩
    intro h
    rcases List.mem_cons.mp h with rfl|m
    · exact mt
    · exact take m
  refine ⟨j,hj,?_,eq⟩
  have init : (low size).testBit j = true := by rw [low_bit,decide_eq_true hj]
  refine (both_bit ..).mpr ⟨init,fun step h => (both_bit ..).mpr ⟨init,fun x hx => ?_⟩⟩
  simp at h
  have endpt := List.mem_range.mp hx
  have six := g step (by omega) (by omega) x (by omega)
  simp only [Nat.testBit_or,Bool.or_eq_true]
  rw [eq _ (by omega),eq _ (by omega),eq _ (by omega),eq _ (by omega),eq _ (by omega),eq _ (by omega)]
  simpa only [or_assoc] using six

/-- A key is a small set of rows proved PRESENT together. -/
theorem obtain_key {v : Nat} {V : List Nat} {keys : List (List Nat)}
    (cert : verified v keys) (limits : ∀ key ∈ keys, ∀ i ∈ key, i<30)
    (g : hits (holes V v)) (sz : (holes V v).length ≤ 9) (sub : targets v ⊆ holes V v) :
    ∃ key ∈ keys, ∀ i ∈ key, point v i ∈ V := by
  obtain ⟨j,hj,alive,eq⟩ := witness g sz (fun _ m => ((hmem ..).mp m).1) sub
  have forced := congrArg (fun x : Nat => x.testBit j) cert
  simp only [Nat.testBit_and,alive,Bool.true_and] at forced
  obtain ⟨key,mem,bit⟩ := (anyOf_bit ..).mp forced
  refine ⟨key,mem,?_⟩
  intro i hi
  apply Classical.byContradiction
  intro no
  have lt := limits key mem i hi
  have occ := (eq i lt).mpr ((hmem ..).mpr ⟨lt,no⟩)
  have clear := ((both_bit ..).mp bit).2 i hi
  simp [Nat.testBit_xor,low_bit,hj,occ] at clear

#print axioms obtain_key
end Rim.Sieve
