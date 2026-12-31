import TrayEnd

/- The three actual saturated columns in increasing order. All bands are
   addressed at once: two bands of 68 or 1156 lanes. -/
namespace Decade
open Columns Rim Packed Saturation
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

def Valid (v : Nat) := v=0 ∨ v=3 ∨ v=4

def sparse (v : Nat) := if v=0 then 1 else 0

def A (v : Nat) := if v=0 then 2 else 1
def B (v : Nat) := if v=0 then 3 else 2
def C (v : Nat) := if v=4 then 3 else 4

def Frame (v : Nat) (l : List Nat) := ∀ c, c<5 → c≠sparse v → c≠v →
    ∃ m∈allowed c, sites c m ⊆ l

def seats (v : Nat) := [A v,B v,C v]
def pitch (v : Nat) := if v=0 then 68 else 1156
def span (v : Nat) := pitch v * 2
def step (v c : Nat) := if c=A v then 1 else if c=B v then 34 else pitch v
def cycles (v c : Nat) := if c=A v then (if v=0 then 2 else 7) else
    if c=B v then 1 else 0
def readAt (v c j : Nat) := j % (width c * step v c) / step v c

def Grid (v j : Nat) (l : List Nat) := ∀ c ∈ seats v, sites c (entry c (readAt v c j)) ⊆ l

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

theorem grid {l : List Nat} {v : Nat} (hv : Valid v) (h : Frame v l) : ∃ j<span v, Grid v j l := by
  have specs : (A v < 5 ∧ A v ≠ sparse v ∧ A v ≠ v) ∧ (B v < 5 ∧ B v ≠ sparse v ∧ B v ≠ v) ∧
      (C v < 5 ∧ C v ≠ sparse v ∧ C v ≠ v) ∧ width (A v)=34 ∧ width (C v)=2 ∧
      step v (A v)=1 ∧ step v (B v)=34 ∧ step v (C v)=pitch v := by
    rcases hv with rfl|rfl|rfl <;> decide
  obtain ⟨⟨ia,na,va⟩,⟨ib,nb,vb⟩,⟨ic,nc,vc⟩,wa,wc,ea,eb,ec⟩ := specs
  obtain ⟨a,ha,sa⟩ := pick h _ ia na va
  obtain ⟨b,hb,sb⟩ := pick h _ ib nb vb
  obtain ⟨d,hd,sd⟩ := pick h _ ic nc vc
  rw [wa] at ha
  rw [wc] at hd
  have range : (pitch v=68 ∧ width (B v)=2) ∨ (pitch v=1156 ∧ width (B v)=34) := by
    rcases hv with rfl|rfl|rfl <;> decide
  let j := a+34*b+pitch v*d
  have da : readAt v (A v) j = a := by
    rw [readAt,ea,wa]
    dsimp [j]
    rcases range with ⟨e,_⟩|⟨e,_⟩
    · rw [e]; apply digit (m:=34) (w:=1) a (b+2*d) <;> omega
    · rw [e]; apply digit (m:=34) (w:=1) a (b+34*d) <;> omega
  have db : readAt v (B v) j = b := by
    rw [readAt,eb]
    dsimp [j]
    rcases range with ⟨e,w⟩|⟨e,w⟩ <;> rw [e,w] <;> apply digit (a+34*b) d <;> omega
  have dc : readAt v (C v) j = d := by
    rw [readAt,ec,wc]
    dsimp [j]
    rcases range with ⟨e,_⟩|⟨e,_⟩
    · rw [e]; apply digit (a+34*b+68*d) 0 <;> omega
    · rw [e]; apply digit (a+34*b+1156*d) 0 <;> omega
  refine ⟨j,?_,?_⟩
  · unfold span j
    rcases range with ⟨e,_⟩|⟨e,_⟩ <;> rw [e] <;> omega
  intro c hc
  simp [seats] at hc
  rcases hc with rfl|rfl|rfl
  · rw [da]; exact sa
  · rw [db]; exact sb
  · rw [dc]; exact sd

def slice (v x : Nat) :=
  let c := (x-1)%5
  let i := (x-1)/5
  anyOf ((List.range (width c)).filter fun a => (entry c a).testBit i)
    (stripe (cycles v c) (step v c) (width c))

def board (v : Nat) := (List.range 149).map (slice v)

def cellAt (v : Nat) (t : List Nat) (x : Nat) :=
  if x ∈ t then low (span v) else
  if x=0 ∨ 148<x ∨ (x-1)%5 ∉ seats v then 0 else (board v)[x]?.getD 0

private theorem periods {v c : Nat} (hv : Valid v) (hc : c∈seats v) :
    0<step v c ∧ span v ≤ width c * step v c * 2^cycles v c := by
  simp [seats] at hc
  rcases hc with rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl <;> decide

theorem sound {l t : List Nat} {v j x : Nat} (hv : Valid v) (hj : j<span v)
    (h : Grid v j l) (ht : t ⊆ l) (bit : (cellAt v t x).testBit j=true) : x ∈ l := by
  unfold cellAt at bit
  split at bit
  · exact ht (by assumption)
  split at bit
  · simp at bit
  rename_i ok
  have lim : x<149 := by omega
  have atx : (board v)[x]?.getD 0 = slice v x := by simp [board,lim]
  rw [atx] at bit
  let c := (x-1)%5
  have hc : c∈seats v := Classical.byContradiction fun n => ok (.inr (.inr n))
  have range := periods hv hc
  obtain ⟨a,mem,test⟩ := (anyOf_bit ..).mp bit
  obtain ⟨ma,present⟩ := List.mem_filter.mp mem
  have idx : readAt v c j = a := of_decide_eq_true ((stripe_bit range.1
    (List.mem_range.mp ma) (Nat.lt_of_lt_of_le hj range.2)).symm.trans test)
  have sub := h c hc
  rw [idx] at sub
  exact sub (List.mem_map.mpr ⟨(x-1)/5,List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),present⟩,
    by unfold point c; omega⟩)

#print axioms grid
#print axioms sound
end Decade
