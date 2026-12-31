import Density

/- Four independent digits (column 0 is NOT saturated). The digit of v is
   ignored. Neither the ordering of the other three columns nor their masks
   is assumed to enjoy a symmetry. -/
namespace Rim
open Columns Packed
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

def Fixed (l : List Nat) (v : Nat) := ∀ c, 1 ≤ c → c < 5 → c ≠ v →
    ∃ m ∈ allowed c, sites c m ⊆ l

def N := 4624
def base (c : Nat) := [0,1,34,1156,2312][c]?.getD 0
def times (c : Nat) := [0,8,2,1,0][c]?.getD 0
def width (c : Nat) := (allowed c).length
def entry (c i : Nat) := (allowed c)[i]?.getD 0
def index (c j : Nat) := j % (width c * base c) / base c
def View (l : List Nat) (v j : Nat) := ∀ c, 1 ≤ c → c < 5 → c ≠ v →
    sites c (entry c (index c j)) ⊆ l

private theorem pick {l : List Nat} {v : Nat} (h : Fixed l v) (c : Nat) (lo : 1 ≤ c) (hi : c < 5) :
    ∃ i < width c, c ≠ v → sites c (entry c i) ⊆ l := by
  by_cases hv : c=v
  · refine ⟨0,?_,fun ne => False.elim (ne hv)⟩
    unfold width allowed
    split <;> decide
  obtain ⟨m,hm,sub⟩ := h c lo hi hv
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hm
  refine ⟨i,hi,fun _ => ?_⟩
  simp only [entry,List.getElem?_eq_getElem hi,Option.getD_some,he]
  exact sub

private theorem digit {j m w i : Nat} (r q : Nat) (e : j = r+m*w*q) (h : r<m*w)
    (lo : i*w ≤ r) (hi : r<(i+1)*w) : j % (m*w) / w = i := by
  rw [e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]
  exact Nat.div_eq_of_lt_le lo hi

theorem choose {l : List Nat} {v : Nat} (h : Fixed l v) : ∃ j<N, View l v j := by
  obtain ⟨a,ha,sa⟩ := pick h 1 (by decide) (by decide)
  obtain ⟨b,hb,sb⟩ := pick h 2 (by decide) (by decide)
  obtain ⟨c,hc,sc⟩ := pick h 3 (by decide) (by decide)
  obtain ⟨d,hd,sd⟩ := pick h 4 (by decide) (by decide)
  change a<34 at ha
  change b<34 at hb
  change c<2 at hc
  change d<2 at hd
  let j := a+34*b+1156*c+2312*d
  have a1 : index 1 j = a := by
    change j % (34*1)/1 = a
    apply digit a (b+34*c+68*d) <;> omega
  have a2 : index 2 j = b := by
    change j % (34*34)/34 = b
    apply digit (a+34*b) (c+2*d) <;> omega
  have a3 : index 3 j = c := by
    change j % (2*1156)/1156 = c
    apply digit (a+34*b+1156*c) d <;> omega
  have a4 : index 4 j = d := by
    change j % (2*2312)/2312 = d
    apply digit j 0 <;> omega
  refine ⟨j,by unfold N; omega,?_⟩
  intro z lo hi ne
  have : z=1 ∨ z=2 ∨ z=3 ∨ z=4 := by omega
  rcases this with rfl|rfl|rfl|rfl
  · rw [a1]; exact sa ne
  · rw [a2]; exact sb ne
  · rw [a3]; exact sc ne
  · rw [a4]; exact sd ne

def panel (x : Nat) :=
  let c := (x-1)%5
  let i := (x-1)/5
  anyOf ((List.range (width c)).filter fun a => (entry c a).testBit i)
    (stripe (times c) (base c) (width c))

def table := (List.range 149).map panel

def cell (v : Nat) (assumed : List Nat) (x : Nat) :=
  if x ∈ assumed then low N else
  if x=0 ∨ 148<x ∨ (x-1)%5=0 ∨ (x-1)%5=v then 0 else table[x]?.getD 0

private theorem sound {l t : List Nat} {v j x : Nat} (hj : j<N) (h : View l v j) (ht : t ⊆ l)
    (bit : (cell v t x).testBit j = true) : x ∈ l := by
  unfold cell at bit
  split at bit
  · exact ht (by assumption)
  split at bit
  · simp at bit
  rename_i ok
  have lim : x < 149 := by omega
  have atx : table[x]?.getD 0 = panel x := by simp [table,lim]
  rw [atx] at bit
  let c := (x-1)%5
  have hc : 1≤c ∧ c<5 := by unfold c; omega
  have range : 0 < base c ∧ N ≤ width c * base c * 2^times c := by
    have : c=1 ∨ c=2 ∨ c=3 ∨ c=4 := by omega
    rcases this with eq|eq|eq|eq <;> rw [eq] <;> decide
  obtain ⟨a,mem,test⟩ := (anyOf_bit ..).mp bit
  obtain ⟨ma,present⟩ := List.mem_filter.mp mem
  have idx : index c j = a := of_decide_eq_true ((stripe_bit range.1
    (List.mem_range.mp ma) (Nat.lt_of_lt_of_le hj range.2)).symm.trans test)
  have sub := h c hc.1 hc.2 (by unfold c; omega)
  rw [idx] at sub
  exact sub (List.mem_map.mpr ⟨(x-1)/5,List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),present⟩,
    by unfold point c; omega⟩)

abbrev Lines := List (Nat × Nat)

def cover (v : Nat) (t : List Nat) (hints : Lines) := anyOf hints fun p =>
  if p.2=0 then 0 else both (List.range 6) (fun i => cell v t (p.1+i*p.2)) (low N)

/-- A bad hint cannot create a false contradiction. Ignored and duplicate
    lines, including zero strides, can only reduce coverage. -/
theorem exclude {l t : List Nat} {v : Nat} (f : Free l) (fixed : Fixed l v) (ht : t ⊆ l)
    {hints : Lines} (cert : cover v t hints = low N) : False := by
  obtain ⟨j,hj,view⟩ := choose fixed
  have yes : (cover v t hints).testBit j = true := by rw [cert,low_bit,decide_eq_true hj]
  obtain ⟨⟨a,d⟩,_,e⟩ := (anyOf_bit ..).mp yes
  dsimp only at e
  split at e
  · simp at e
  have each (i : Nat) (hi : i<6) : a+i*d ∈ l :=
    sound hj view ht (((both_bit ..).mp e).2 i (List.mem_range.mpr hi))
  exact f a d (by omega) (by simpa using each 0 (by decide)) (by simpa using each 1 (by decide))
    (each 2 (by decide)) (each 3 (by decide)) (each 4 (by decide)) (each 5 (by decide))

#print axioms choose
#print axioms exclude
end Rim
