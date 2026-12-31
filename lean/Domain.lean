import Saturation
import Packed

namespace Columns
open Saturation Packed
set_option maxHeartbeats 500000
set_option maxRecDepth 3000

def bank : List Nat := [524188639,528207775,798965231,935131639,936353527,
  1001901791,1004436731,1005046751,1005047675,1005047711,1035855599,1035878111,
  1037692783,1038602143,1039089277,1048039327,1048301471,1048345567,1048374239,
  1048375199,1048377247,1048377278,1048377823,1048377839,1048377847,1048378271,
  1048432543,1054669687,1054809967,1055379359,1056242167,1056296863,1056411551,1056415550]

def zeros (b : Nat) := (List.range 30).filter fun i => !b.testBit i

theorem bank_size (b : Nat) (h : b ∈ bank) : (zeros b).length = 7 := by
  have check : bank.all (fun m => (zeros m).length == 7) = true := by decide
  exact beq_iff_eq.mp (List.all_eq_true.mp check b h)

def hits (H : List Nat) : Prop := ∀ d, 1 ≤ d → d ≤ 5 → ∀ a, a+5*d < 30 →
  a ∈ H ∨ a+d ∈ H ∨ a+2*d ∈ H ∨ a+3*d ∈ H ∨ a+4*d ∈ H ∨ a+5*d ∈ H

/-- In each of five disjoint runs one point must be missing. The first run
    selects the slice. Four digits in base six and two in base thirty select
    a bit within the slice. Spare digits can repeat already missing points. -/
def lanes := 1166400

def omitAt (a i : Nat) : Nat :=
  let first := if i<6 then (if i=a then low lanes else 0)
               else if i<12 then stripe 18 1 6 (i%6)
               else if i<18 then stripe 15 6 6 (i%6)
               else if i<24 then stripe 13 36 6 (i%6)
               else stripe 10 216 6 (i%6)
  first ||| stripe 5 1296 30 i ||| stripe 0 38880 30 i

def survives (a : Nat) := both [1,2,3,4,5] (fun d =>
  both (List.range (30-5*d)) (fun x =>
    omitAt a x ||| omitAt a (x+d) ||| omitAt a (x+2*d) ||| omitAt a (x+3*d) |||
    omitAt a (x+4*d) ||| omitAt a (x+5*d)) (low lanes)) (low lanes)

def classified (a : Nat) := anyOf bank (fun b => both (zeros b) (omitAt a) (low lanes))

def SliceOK (a : Nat) : Prop := survives a &&& classified a = survives a

def Slices := ∀ a, a < 6 → SliceOK a

def code (b c d e u v : Nat) := (b-6)+6*(c-12)+36*(d-18)+216*(e-24)+1296*u+38880*v

private theorem digit {j m w v : Nat} (lo hi : Nat)
    (e : j = lo+m*w*hi) (h : lo < m*w) (h₁ : v*w ≤ lo) (h₂ : lo < (v+1)*w) :
    j % (m*w) / w = v := by
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]
  exact Nat.div_eq_of_lt_le h₁ h₂

private theorem decode {b c d e u v : Nat} (hb : 6 ≤ b ∧ b < 12)
    (hc : 12 ≤ c ∧ c < 18) (hd : 18 ≤ d ∧ d < 24) (he : 24 ≤ e ∧ e < 30)
    (hu : u < 30) (hv : v < 30) :
    let j := code b c d e u v
    j % (6*1)/1 = b-6 ∧ j % (6*6)/6 = c-12 ∧ j % (6*36)/36 = d-18 ∧
    j % (6*216)/216 = e-24 ∧ j % (30*1296)/1296 = u ∧ j % (30*38880)/38880 = v := by
  intro j
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · refine digit (1*(b-6)) (1*(c-12)+6*(d-18)+36*(e-24)+216*(u)+6480*(v)) ?_ ?_ ?_ ?_ <;> first | (unfold j code; omega) | omega
  · refine digit (1*(b-6)+6*(c-12)) (1*(d-18)+6*(e-24)+36*(u)+1080*(v)) ?_ ?_ ?_ ?_ <;> first | (unfold j code; omega) | omega
  · refine digit (1*(b-6)+6*(c-12)+36*(d-18)) (1*(e-24)+6*(u)+180*(v)) ?_ ?_ ?_ ?_ <;> first | (unfold j code; omega) | omega
  · refine digit (1*(b-6)+6*(c-12)+36*(d-18)+216*(e-24)) (1*(u)+30*(v)) ?_ ?_ ?_ ?_ <;> first | (unfold j code; omega) | omega
  · refine digit (1*(b-6)+6*(c-12)+36*(d-18)+216*(e-24)+1296*(u)) (1*(v)) ?_ ?_ ?_ ?_ <;> first | (unfold j code; omega) | omega
  · refine digit (1*(b-6)+6*(c-12)+36*(d-18)+216*(e-24)+1296*(u)+38880*(v)) (0) ?_ ?_ ?_ ?_ <;> first | (unfold j code; omega) | omega

private theorem decoded {a b c d e u v i : Nat} (ha : a < 6) (hb : 6 ≤ b ∧ b < 12)
    (hc : 12 ≤ c ∧ c < 18) (hd : 18 ≤ d ∧ d < 24) (he : 24 ≤ e ∧ e < 30)
    (hi : i < 30) :
    ((if i<6 then decide (i=a)
      else if i<12 then decide (b-6=i%6)
      else if i<18 then decide (c-12=i%6)
      else if i<24 then decide (d-18=i%6)
      else decide (e-24=i%6)) = true ∨ u=i) ∨ v=i ↔ i ∈ [a,b,c,d,e,u,v] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, show u=i ↔ i=u by exact eq_comm, show v=i ↔ i=v by exact eq_comm]
  split <;> try split <;> try split <;> try split
  · simp only [decide_eq_true_eq, show i ≠ b by omega, show i ≠ c by omega, show i ≠ d by omega, show i ≠ e by omega,
      false_or, or_assoc]
  · simp only [decide_eq_true_eq, show (b-6=i%6) ↔ i=b by omega,
      show i ≠ a by omega, show i ≠ c by omega, show i ≠ d by omega, show i ≠ e by omega,
      false_or, or_assoc]
  · simp only [decide_eq_true_eq, show (c-12=i%6) ↔ i=c by omega,
      show i ≠ a by omega, show i ≠ b by omega, show i ≠ d by omega, show i ≠ e by omega,
      false_or, or_assoc]
  · simp only [decide_eq_true_eq, show (d-18=i%6) ↔ i=d by omega,
      show i ≠ a by omega, show i ≠ b by omega, show i ≠ c by omega, show i ≠ e by omega,
      false_or, or_assoc]
  · simp only [decide_eq_true_eq, show (e-24=i%6) ↔ i=e by omega,
      show i ≠ a by omega, show i ≠ b by omega, show i ≠ c by omega, show i ≠ d by omega,
      false_or, or_assoc]

theorem occupy {a b c d e u v : Nat} (ha : a < 6) (hb : 6 ≤ b ∧ b < 12)
    (hc : 12 ≤ c ∧ c < 18) (hd : 18 ≤ d ∧ d < 24) (he : 24 ≤ e ∧ e < 30)
    (hu : u < 30) (hv : v < 30) (i : Nat) (hi : i < 30) :
    (omitAt a i).testBit (code b c d e u v) = true ↔ i ∈ [a,b,c,d,e,u,v] := by
  let j := code b c d e u v
  have hj : j < lanes := by unfold j code lanes; omega
  have z : j < 1166400 := hj
  change (omitAt a i).testBit j = true ↔ _
  have g : i%6 < 6 := by omega
  unfold omitAt
  dsimp only
  rw [Nat.testBit_or, Nat.testBit_or, stripe_bit (by decide) hi (by omega),
    stripe_bit (by decide) hi (by omega)]
  obtain ⟨r0,r1,r2,r3,r4,r5⟩ := decode hb hc hd he hu hv
  have p0 : (stripe 18 1 6 (i%6)).testBit j = decide (b-6=i%6) := by
    rw [stripe_bit (by decide) g (Nat.lt_of_lt_of_le z (by decide)), r0]
  have p1 : (stripe 15 6 6 (i%6)).testBit j = decide (c-12=i%6) := by
    rw [stripe_bit (by decide) g (Nat.lt_of_lt_of_le z (by decide)), r1]
  have p2 : (stripe 13 36 6 (i%6)).testBit j = decide (d-18=i%6) := by
    rw [stripe_bit (by decide) g (Nat.lt_of_lt_of_le z (by decide)), r2]
  have p3 : (stripe 10 216 6 (i%6)).testBit j = decide (e-24=i%6) := by
    rw [stripe_bit (by decide) g (Nat.lt_of_lt_of_le z (by decide)), r3]
  rw [r4,r5, ← decoded ha hb hc hd he hi]
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  split
  · by_cases hi' : i = a <;> simp [hi', low_bit, hj]
  · split
    · rw [p0]
    · split
      · rw [p1]
      · split
        · rw [p2]
        · rw [p3]

private theorem pick (H : List Nat) (hp : hits H) (i : Nat) (hi : i+5 < 30) :
    ∃ x ∈ H, i ≤ x ∧ x < i+6 := by
  rcases hp 1 (by decide) (by decide) i hi with h|h|h|h|h|h <;> exact ⟨_, h, by omega⟩

private theorem extra (L : List Nat) (D : List Nat) (a : Nat) (h : a ∈ D)
    (sub : D ⊆ L) (nodup : D.Nodup) (len : L.length ≤ D.length+2) :
    ∃ u ∈ L, ∃ v ∈ L, ∀ x ∈ L, x ∈ D ∨ x=u ∨ x=v := by
  by_cases h1 : ∀ x ∈ L, x ∈ D
  · exact ⟨a, sub h, a, sub h, fun x hx => .inl (h1 x hx)⟩
  · obtain ⟨u, hu⟩ := Classical.not_forall.mp h1
    have hu' := Decidable.not_imp_iff_and_not.mp hu
    by_cases h2 : ∀ x ∈ L, x ∈ u::D
    · refine ⟨u,hu'.1,a,sub h,fun x hx => ?_⟩
      rcases List.mem_cons.mp (h2 x hx) with eq|mem
      · exact .inr (.inl eq)
      · exact .inl mem
    · obtain ⟨v,hv⟩ := Classical.not_forall.mp h2
      have hv' := Decidable.not_imp_iff_and_not.mp hv
      refine ⟨u,hu'.1,v,hv'.1,fun x hx => ?_⟩
      apply Classical.byContradiction
      intro bad
      have nd : (x::v::u::D).Nodup := by
        simp only [List.nodup_cons]
        refine ⟨?_, hv'.2, hu'.2, nodup⟩
        simp only [List.mem_cons]
        intro m
        exact bad (m.elim (fun e => .inr (.inr e)) (fun h' =>
          h'.elim (fun e => .inr (.inl e)) (fun k => .inl k)))
      have sz := nd.length_le_of_subset (l₂ := L) (by
        intro y hy
        simp only [List.mem_cons] at hy
        rcases hy with rfl|rfl|rfl|h'
        · exact hx
        · exact hv'.1
        · exact hu'.1
        · exact sub h')
      simp only [List.length_cons] at sz
      omega

theorem cover (cert : Slices) (H : List Nat) (bound : ∀ i ∈ H, i < 30)
    (hp : hits H) (small : H.length ≤ 7) : ∃ m ∈ bank, zeros m ⊆ H := by
  obtain ⟨a,ma,ha⟩ := pick H hp 0 (by decide)
  obtain ⟨b,mb,hb⟩ := pick H hp 6 (by decide)
  obtain ⟨c,mc,hc⟩ := pick H hp 12 (by decide)
  obtain ⟨d,md,hd⟩ := pick H hp 18 (by decide)
  obtain ⟨e,me,he⟩ := pick H hp 24 (by decide)
  have sub : [a,b,c,d,e] ⊆ H := by
    intro x hx
    simp at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl <;> assumption
  obtain ⟨u,mu,v,mv,rest⟩ := extra H _ a (by simp) sub (by simp; omega) small
  have hu := bound _ mu
  have hv := bound _ mv
  let j := code b c d e u v
  have hj : j < lanes := by unfold j code lanes; omega
  have eq (x : Nat) (hx : x < 30) : (omitAt a x).testBit j = true ↔ x ∈ H := by
    rw [occupy ha.2 hb hc hd he hu hv x hx]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · intro h
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
    · intro h
      have := rest x h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      simpa only [or_assoc] using this
  have live : (survives a).testBit j = true := by
    have init : (low lanes).testBit j = true := by rw [low_bit]; exact decide_eq_true hj
    refine (both_bit ..).mpr ⟨init, fun t ht => (both_bit ..).mpr ⟨init, fun x hx => ?_⟩⟩
    simp at ht
    have endpt := List.mem_range.mp hx
    have six := hp t (by omega) (by omega) x (by omega)
    simp only [Nat.testBit_or, Bool.or_eq_true]
    rw [eq _ (by omega), eq _ (by omega), eq _ (by omega), eq _ (by omega),
        eq _ (by omega), eq _ (by omega)]
    simpa only [or_assoc] using six
  have cs := congrArg (fun m : Nat => m.testBit j) (cert a ha.2)
  simp only [Nat.testBit_and, live, Bool.true_and] at cs
  obtain ⟨m,hm,h⟩ := (anyOf_bit ..).mp cs
  refine ⟨m,hm,fun x hx => (eq x (List.mem_range.mp (List.mem_filter.mp hx).1)).mp ?_⟩
  exact ((both_bit ..).mp h).2 x hx

end Columns
