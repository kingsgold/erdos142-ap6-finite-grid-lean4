import Sieve

/- Five prescribed omissions in rows 18..29, three disjoint initial blocks,
   and at most one further hole. The spare digit can repeat any old hole. -/
namespace PairCut.Rows
open Columns Packed Rim
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

def size := 6480

def mask (G : List Nat) (i : Nat) :=
  let part := if i<6 then stripe 11 1 6 i
              else if i<12 then stripe 8 6 6 (i-6)
              else if i<18 then stripe 5 36 6 (i-12)
              else if i ∈ G then low size else 0
  part ||| stripe 0 216 30 i

def live (G : List Nat) := both [1,2,3,4,5] (fun d =>
  both (List.range (30-5*d)) (fun a =>
    mask G a ||| mask G (a+d) ||| mask G (a+2*d) ||| mask G (a+3*d) |||
      mask G (a+4*d) ||| mask G (a+5*d)) (low size)) (low size)

def trigger (G : List Nat) (keys : List (List Nat)) := anyOf keys fun key =>
    both key (fun i => low size ^^^ mask G i) (low size)

def verified (G : List Nat) (keys : List (List Nat)) := live G &&& trigger G keys = live G

private theorem digit {j m w i : Nat} (r q : Nat) (e : j = r+m*w*q) (h : r<m*w)
    (lo : i*w ≤ r) (hi : r<(i+1)*w) : j % (m*w) / w = i := by
  rw [e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]
  exact Nat.div_eq_of_lt_le lo hi

def code (a b c t : Nat) := a+6*(b-6)+36*(c-12)+216*t

private theorem decode {G : List Nat} (bound : ∀ i ∈ G, 18≤i)
    {a b c t : Nat} (ha : a<6) (hb : 6≤b ∧ b<12) (hc : 12≤c ∧ c<18)
    (ht : t<30) (i : Nat) (hi : i<30) :
    (mask G i).testBit (code a b c t) = true ↔ i ∈ t::a::b::c::G := by
  let j := code a b c t
  have hj : j<6480 := by unfold j code; omega
  have far := bound i
  have y : j % (30*216)/216 = t := by apply digit j 0 <;> unfold j code <;> omega
  change (mask G i).testBit j = true ↔ _
  simp only [mask,Nat.testBit_or,Bool.or_eq_true,List.mem_cons]
  rw [stripe_bit (by decide) hi (Nat.lt_of_lt_of_le hj (by decide)),y,decide_eq_true_eq]
  split
  · rename_i h
    have x : j % (6*1)/1 = a := by
      apply digit a ((b-6)+6*(c-12)+36*t) <;> first | (unfold j code; omega) | omega
    rw [stripe_bit (by decide) h (Nat.lt_of_lt_of_le hj (by decide)),x,decide_eq_true_eq]
    have no : i ∉ G := fun m => by have := far m; omega
    simp only [no,or_false]
    omega
  split
  · have x : j % (6*6)/6 = b-6 := by
      apply digit (a+6*(b-6)) ((c-12)+6*t) <;> first | (unfold j code; omega) | omega
    rw [stripe_bit (by decide) (by omega) (Nat.lt_of_lt_of_le hj (by decide)),x,decide_eq_true_eq]
    have no : i ∉ G := fun m => by have := far m; omega
    simp only [no,or_false]
    omega
  split
  · have x : j % (6*36)/36 = c-12 := by
      apply digit (a+6*(b-6)+36*(c-12)) t <;> first | (unfold j code; omega) | omega
    rw [stripe_bit (by decide) (by omega) (Nat.lt_of_lt_of_le hj (by decide)),x,decide_eq_true_eq]
    have no : i ∉ G := fun m => by have := far m; omega
    simp only [no,or_false]
    omega
  split
  · rename_i yes
    simp [low_bit,show j<size from hj,yes]
  · rename_i no
    simp only [Nat.zero_testBit,Bool.false_eq_true,false_or,no,or_false]
    omega

private theorem spare {D H : List Nat} (nd : D.Nodup) (sub : D ⊆ H) {a : Nat} (ne : a ∈ D)
    (sz : H.length ≤ D.length+1) : ∃ t ∈ H, H ⊆ t::D := by
  by_cases all : ∀ x ∈ H, x ∈ D
  · exact ⟨a,sub ne,fun _ m => List.mem_cons_of_mem _ (all _ m)⟩
  obtain ⟨t,h⟩ := Classical.not_forall.mp all
  obtain ⟨yes,no⟩ := Decidable.not_imp_iff_and_not.mp h
  refine ⟨t,yes,exact_holes (List.nodup_cons.mpr ⟨no,nd⟩) ?_ sz⟩
  intro x hx
  rcases List.mem_cons.mp hx with rfl|m
  · exact yes
  · exact sub m

private theorem witness {G H : List Nat} (gd : G.Nodup) (len : G.length=5)
    (far : ∀ i ∈ G, 18≤i) (g : hits H) (sz : H.length ≤ 9)
    (bound : ∀ i ∈ H, i<30) (sub : G ⊆ H) :
    ∃ j<size, (live G).testBit j = true ∧ ∀ i<30, (mask G i).testBit j = true ↔ i ∈ H := by
  obtain ⟨a,ma,ha⟩ := blockHole g 0 (by decide)
  obtain ⟨b,mb,hb⟩ := blockHole g 6 (by decide)
  obtain ⟨c,mc,hc⟩ := blockHole g 12 (by decide)
  let D := a::b::c::G
  have take : D ⊆ H := by
    intro i hi
    simp only [D,List.mem_cons] at hi
    rcases hi with rfl|rfl|rfl|m <;> first | assumption | exact sub m
  have nd : D.Nodup := by
    have never (i : Nat) (hi : i<18) : i ∉ G := fun h => by have := far i h; omega
    simp [D,gd,never a (by omega),never b (by omega),never c (by omega)]; omega
  obtain ⟨t,mt,back⟩ := spare nd take (a:=a) (by simp [D]) (by simp [D,len]; omega)
  have ht := bound _ mt
  let j := code a b c t
  have hj : j<size := by unfold j code size; omega
  have eq (i : Nat) (hi : i<30) : (mask G i).testBit j = true ↔ i ∈ H := by
    rw [decode far ha.2 hb hc ht i hi]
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

theorem obtain_key {G : List Nat} {V : List Nat} {keys : List (List Nat)}
    (cert : verified G keys) (limits : ∀ key ∈ keys, ∀ i ∈ key, i<30)
    (gd : G.Nodup) (len : G.length=5) (far : ∀ i ∈ G, 18≤i)
    (g : hits (holes V 2)) (sz : (holes V 2).length ≤ 9) (sub : G ⊆ holes V 2) :
    ∃ key ∈ keys, ∀ i ∈ key, point 2 i ∈ V := by
  obtain ⟨j,hj,alive,eq⟩ := witness gd len far g sz (fun _ m => ((hmem ..).mp m).1) sub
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
end PairCut.Rows
