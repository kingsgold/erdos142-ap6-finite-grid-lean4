import SevenHeads

/- There is exactly one long fixed column. v itself is the long
   partner; the other variable column need not have smaller index. -/
namespace Eleven
open Columns Rim Packed Saturation
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

def Valid (v : Nat) := v<3
def sparse (v : Nat) := if v=0 then 1 else 0
def A (v : Nat) := if v=2 then 1 else 2

def Frame (v : Nat) (l : List Nat) := ∀ c, c<5 → c≠sparse v → c≠v →
    ∃ m∈allowed c, sites c m ⊆ l

def seats (v : Nat) := [A v,3,4]
def span := 136
def step (c : Nat) := if c<3 then 1 else if c=3 then 34 else 68
def cycles (c : Nat) := if c<3 then 2 else if c=3 then 1 else 0
def readAt (c j : Nat) := j % (width c * step c) / step c
def Grid (v j : Nat) (l : List Nat) := ∀ c ∈ seats v, sites c (entry c (readAt c j)) ⊆ l

private theorem pick {l : List Nat} {v : Nat} (h : Frame v l) (c : Nat)
    (hi : c<5) (ne : c≠sparse v) (nv : c≠v) : ∃ i<width c, sites c (entry c i) ⊆ l := by
  obtain ⟨m,hm,sub⟩ := h c hi ne nv
  obtain ⟨i,lt,he⟩ := List.mem_iff_getElem.mp hm
  refine ⟨i,lt,?_⟩
  simp only [entry,List.getElem?_eq_getElem lt,Option.getD_some,he]
  exact sub

private theorem digit {j m w i : Nat} (r q : Nat) (e : j = r+m*w*q) (h : r<m*w)
    (lo : i*w ≤ r) (hi : r<(i+1)*w) : j % (m*w) / w = i := by
  rw [e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]
  exact Nat.div_eq_of_lt_le lo hi

theorem grid {l : List Nat} {v : Nat} (hv : Valid v) (h : Frame v l) : ∃ j<span, Grid v j l := by
  have spec : A v<3 ∧ A v ≠ sparse v ∧ A v ≠ v ∧ width (A v)=34 ∧ step (A v)=1 := by
    have e : v=0 ∨ v=1 ∨ v=2 := by unfold Valid at hv; omega
    rcases e with rfl|rfl|rfl <;> decide
  obtain ⟨ia,na,va,wa,sa⟩ := spec
  have hu : sparse v<2 := by unfold sparse; split <;> decide
  unfold Valid at hv
  obtain ⟨a,ha,ma⟩ := pick h (A v) (by omega) na va
  obtain ⟨b,hb,mb⟩ := pick h 3 (by decide) (by omega) (by omega)
  obtain ⟨d,hd,md⟩ := pick h 4 (by decide) (by omega) (by omega)
  rw [wa] at ha
  change b<2 at hb
  change d<2 at hd
  let j := a+34*b+68*d
  have da : readAt (A v) j = a := by
    rw [readAt,sa,wa]
    dsimp [j]
    apply digit (m:=34) (w:=1) a (b+2*d) <;> omega
  have db : readAt 3 j = b := by
    change j % (2*34)/34=b
    apply digit (a+34*b) d <;> omega
  have dd : readAt 4 j = d := by
    change j % (2*68)/68=d
    apply digit j 0 <;> omega
  refine ⟨j,by unfold span j; omega,?_⟩
  intro c hc
  simp [seats] at hc
  rcases hc with rfl|rfl|rfl
  · rw [da]; exact ma
  · rw [db]; exact mb
  · rw [dd]; exact md

def slice (x : Nat) :=
  let c := (x-1)%5
  let i := (x-1)/5
  anyOf ((List.range (width c)).filter fun a => (entry c a).testBit i)
    (stripe (cycles c) (step c) (width c))

def board := (List.range 149).map slice

def cellAt (v : Nat) (t : List Nat) (x : Nat) :=
  if x ∈ t then low (span) else
  if x=0 ∨ 148<x ∨ (x-1)%5 ∉ seats v then 0 else (board)[x]?.getD 0

private theorem periods {v c : Nat} (hv : Valid v) (hc : c∈seats v) :
    0<step c ∧ span ≤ width c * step c * 2^cycles c := by
  have e : v=0 ∨ v=1 ∨ v=2 := by unfold Valid at hv; omega
  simp [seats] at hc
  rcases hc with rfl|rfl|rfl <;> rcases e with rfl|rfl|rfl <;> decide

theorem sound {l t : List Nat} {v j x : Nat} (hv : Valid v) (hj : j<span)
    (h : Grid v j l) (ht : t ⊆ l) (bit : (cellAt v t x).testBit j=true) : x ∈ l := by
  unfold cellAt at bit
  split at bit
  · exact ht (by assumption)
  split at bit
  · simp at bit
  rename_i ok
  have lim : x<149 := by omega
  have atx : (board)[x]?.getD 0 = slice x := by simp [board,lim]
  rw [atx] at bit
  let c := (x-1)%5
  have hc : c∈seats v := Classical.byContradiction fun n => ok (.inr (.inr n))
  have range := periods hv hc
  obtain ⟨a,mem,test⟩ := (anyOf_bit ..).mp bit
  obtain ⟨ma,present⟩ := List.mem_filter.mp mem
  have idx : readAt c j = a := of_decide_eq_true ((stripe_bit range.1
    (List.mem_range.mp ma) (Nat.lt_of_lt_of_le hj range.2)).symm.trans test)
  have sub := h c hc
  rw [idx] at sub
  exact sub (List.mem_map.mpr ⟨(x-1)/5,List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),present⟩,
    by unfold point c; omega⟩)

#print axioms grid
#print axioms sound
end Eleven
