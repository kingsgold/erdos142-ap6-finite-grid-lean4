import Columns
import Hints

/- Pack the independent choices of five column masks into one bit index.
   The digit belonging to the free column is a dummy; in particular none
   of its selected sites contribute to a forbidden progression. -/
namespace Columns.Four
open Saturation Packed
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

def total := 157216
def step (c : Nat) := [1,34,1156,39304,78608][c]?.getD 1
def depth (c : Nat) := [13,8,2,1,0][c]?.getD 0
def width (c : Nat) := (allowed c).length
def key (c j : Nat) := j % (width c * step c) / step c
def entry (c i : Nat) := (allowed c)[i]?.getD 0
def full (s : List Nat) (r : Nat) := ∀ c, c < 5 → c ≠ r → column s c = 23

def View (s : List Nat) (r j : Nat) := ∀ c, c < 5 → c ≠ r →
    Represents s c (entry c (key c j))

private theorem choose {s : List Nat} (g : Good s) {r : Nat} (h : full s r)
    (c : Nat) (hc : c < 5) : ∃ i < width c, c ≠ r → Represents s c (entry c i) := by
  by_cases e : c = r
  · refine ⟨0,?_,fun ne => False.elim (ne e)⟩
    unfold width allowed
    split <;> decide
  obtain ⟨m,hm,view⟩ := hot_columns s g c (h c hc e)
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hm
  refine ⟨i,hi,fun _ => ?_⟩
  simp only [entry,List.getElem?_eq_getElem hi,Option.getD_some,he]
  exact view

private theorem digit {j m w v : Nat} (lo hi : Nat)
    (e : j = lo+m*w*hi) (h : lo < m*w) (h₁ : v*w ≤ lo) (h₂ : lo < (v+1)*w) :
    j % (m*w) / w = v := by
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]
  exact Nat.div_eq_of_lt_le h₁ h₂

private theorem encode {s : List Nat} (g : Good s) {r : Nat} (h : full s r) :
    ∃ j < total, View s r j := by
  obtain ⟨a,ha,va⟩ := choose g h 0 (by decide)
  obtain ⟨b,hb,vb⟩ := choose g h 1 (by decide)
  obtain ⟨c,hc,vc⟩ := choose g h 2 (by decide)
  obtain ⟨d,hd,vd⟩ := choose g h 3 (by decide)
  obtain ⟨e,he,ve⟩ := choose g h 4 (by decide)
  change a < 34 at ha
  change b < 34 at hb
  change c < 34 at hc
  change d < 2 at hd
  change e < 2 at he
  let j := a + 34*b + 1156*c + 39304*d + 78608*e
  have k0 : key 0 j = a := by
    change j % (34*1)/1 = a
    apply digit a (b + 34*c + 1156*d + 2312*e) <;> omega
  have k1 : key 1 j = b := by
    change j % (34*34)/34 = b
    apply digit (a+34*b) (c + 34*d + 68*e) <;> omega
  have k2 : key 2 j = c := by
    change j % (34*1156)/1156 = c
    apply digit (a+34*b+1156*c) (d + 2*e) <;> omega
  have k3 : key 3 j = d := by
    change j % (2*39304)/39304 = d
    apply digit (a+34*b+1156*c+39304*d) e <;> omega
  have k4 : key 4 j = e := by
    change j % (2*78608)/78608 = e
    apply digit j 0 <;> omega
  refine ⟨j,by unfold total; omega,?_⟩
  intro z hz ne
  have : z=0 ∨ z=1 ∨ z=2 ∨ z=3 ∨ z=4 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl
  · rw [k0]; exact va ne
  · rw [k1]; exact vb ne
  · rw [k2]; exact vc ne
  · rw [k3]; exact vd ne
  · rw [k4]; exact ve ne

/-- A set bit is a claim that x belongs to a *fixed* column. -/
def panel (x : Nat) :=
  let c := (x-1)%5
  let i := (x-1)/5
  anyOf ((List.range (width c)).filter fun a => (entry c a).testBit i)
    (stripe (depth c) (step c) (width c))

/- Indirection matters for reduction: share the closed panel at position x
   among progressions with different syntactic expressions for that x. -/
def panels := (List.range 149).map panel

def known (r x : Nat) := if x=0 ∨ 148<x ∨ (x-1)%5=r then 0 else panels[x]?.getD 0

private theorem inside {s : List Nat} {r j x : Nat} (hj : j < total) (v : View s r j)
    (h : (known r x).testBit j = true) : x ∈ s := by
  unfold known at h
  split at h
  · simp at h
  rename_i ok
  have lim : x < 149 := by omega
  have atx : panels[x]?.getD 0 = panel x := by
    simp [panels,lim]
  rw [atx] at h
  let c := (x-1)%5
  have hc : c<5 := by unfold c; omega
  have range : 0 < step c ∧ total ≤ width c * step c * 2^depth c := by
    have : c=0 ∨ c=1 ∨ c=2 ∨ c=3 ∨ c=4 := by omega
    rcases this with eq|eq|eq|eq|eq <;> rw [eq] <;> decide
  obtain ⟨a,mem,test⟩ := (anyOf_bit ..).mp h
  obtain ⟨ma,bit⟩ := List.mem_filter.mp mem
  have idx : key c j = a := of_decide_eq_true ((stripe_bit range.1
    (List.mem_range.mp ma) (Nat.lt_of_lt_of_le hj range.2)).symm.trans test)
  have rep := v c hc (by unfold c; omega) ((x-1)/5) (by omega)
  rw [idx,show point c ((x-1)/5) = x by unfold point c; omega] at rep
  exact rep.mp bit

/-- j is the index of x between the endpoints, a is the starting term. -/
def line (r x d j : Nat) :=
  let a := x-j*d
  if a=0 ∨ 148<a+5*d then 0 else
  both (List.range 6) (fun t => if t=j then low total else known r (a+t*d)) (low total)

def blocked (r x : Nat) := anyOf (plan[x]?.getD []) fun q =>
  line r x (q/4+1) (q%4+1)

private theorem safe {s : List Nat} {r j x : Nat} (g : Good s) (hj : j < total)
    (v : View s r j) (hx : x ∈ s) : (blocked r x).testBit j = false := by
  apply Bool.eq_false_iff.mpr
  intro bad
  obtain ⟨q,_,hb⟩ := (anyOf_bit ..).mp bad
  let k := q/4
  let b := q%4+1
  change (line r x (k+1) b).testBit j = true at hb
  unfold line at hb
  dsimp only at hb
  split at hb
  · simp at hb
  rename_i ok
  let a := x-b*(k+1)
  have all (i : Nat) (hi : i < 6) : a + i*(k+1) ∈ s := by
    have t := ((both_bit ..).mp hb).2 i (List.mem_range.mpr hi)
    by_cases eq : i=b
    · subst i
      rw [show a+b*(k+1) = x by unfold a; omega]
      exact hx
    · rw [ite_eq_right eq] at t
      exact inside hj v t
  apply g.2.2 a (k+1) (by omega)
  · simpa using all 0 (by decide)
  · simpa using all 1 (by decide)
  · exact all 2 (by decide)
  · exact all 3 (by decide)
  · exact all 4 (by decide)
  · exact all 5 (by decide)

def live (r i : Nat) := if point r i ≤ 148 then
    low total &&& (low total ^^^ blocked r (point r i)) else 0

def scan (f : Nat → Nat) : List Nat → Nat × Nat × Nat
  | [] => (0,0,0)
  | i::l => let z := scan f l
            (f i ||| z.1, (f i &&& z.1) ||| z.2.1, (f i &&& z.2.1) ||| z.2.2)

private theorem scan_spec (f : Nat → Nat) (l : List Nat) (j : Nat) :
    let p := (l.filter fun i => (f i).testBit j).length
    let z := scan f l
    (1 ≤ p → z.1.testBit j = true) ∧ (2 ≤ p → z.2.1.testBit j = true) ∧
      (3 ≤ p → z.2.2.testBit j = true) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [scan,List.filter_cons,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true]
    split
    · rename_i e
      simp only [List.length_cons]
      exact ⟨fun _ => Or.inl e,fun k => Or.inl ⟨e,ih.1 (by omega)⟩,
        fun k => Or.inl ⟨e,ih.2.1 (by omega)⟩⟩
    · exact ⟨fun k => Or.inr (ih.1 k),fun k => Or.inr (ih.2.1 k),fun k => Or.inr (ih.2.2 k)⟩

def Test (r : Nat) :=
  let z := scan (live r) (List.range 30)
  (if r < 3 then z.2.2 else z.2.1) = 0

theorem bound_of (r : Nat) (ok : Test r) (s : List Nat) (g : Good s) (h : full s r) :
    column s r ≤ if r < 3 then 2 else 1 := by
  obtain ⟨j,hj,v⟩ := encode g h
  let rows := (List.range 30).filter fun i => (live r i).testBit j
  have sub : openCol s r ⊆ rows.map (point r) := by
    intro x hx
    obtain ⟨m,hcol⟩ := List.mem_filter.mp hx
    have eq := beq_iff_eq.mp hcol
    have b := g.2.1 x m
    have loc : point r ((x-1)/5) = x := by unfold point; omega
    refine List.mem_map.mpr ⟨(x-1)/5,List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),?_⟩,loc⟩
    simp [live,loc,b.2,Nat.testBit_and,Nat.testBit_xor,low_bit,hj,safe g hj v m]
  have le : column s r ≤ rows.length := by
    have z := (List.filter_sublist.nodup g.1).length_le_of_subset sub
    rw [List.length_map] at z
    exact z
  have cnt := scan_spec (live r) (List.range 30) j
  apply Nat.le_trans le
  unfold Test at ok
  dsimp only at ok
  split at ok <;> rename_i side
  · rw [ite_eq_left side]
    apply Nat.le_of_not_gt
    intro big
    have b := cnt.2.2 (show 3 ≤ rows.length by omega)
    rw [ok] at b
    simp at b
  · rw [ite_eq_right side]
    apply Nat.le_of_not_gt
    intro big
    have b := cnt.2.1 (show 2 ≤ rows.length by omega)
    rw [ok] at b
    simp at b

#print axioms bound_of
end Columns.Four
