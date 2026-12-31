import ThirdMax

/- Real saturated columns 0,2,4 occupy the old panel digits 1,2,4.
   Slots only address masks; no AP is translated or permuted. -/
namespace MidShort
open Columns Rim PairCut Packed Tiles Saturation
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

def Frame (l : List Nat) := ∀ c, c<5 → c≠1 → c≠3 →
    ∃ m ∈ allowed c, sites c m ⊆ l

def slot (c : Nat) := if c=0 then 1 else c

def Grid (l : List Nat) (j : Nat) := ∀ c, c<5 → c≠1 → c≠3 →
    sites c (entry (slot c) (index (slot c) j)) ⊆ l

private theorem pick {l : List Nat} (h : Frame l) (c : Nat) (hi : c<5)
    (ne : c≠1) (nv : c≠3) : ∃ i<width (slot c), sites c (entry (slot c) i) ⊆ l := by
  have eq : allowed c = allowed (slot c) := by
    have : c=0 ∨ c=2 ∨ c=4 := by omega
    rcases this with rfl|rfl|rfl <;> rfl
  obtain ⟨m,hm,sub⟩ := h c hi ne nv
  rw [eq] at hm
  obtain ⟨i,lt,he⟩ := List.mem_iff_getElem.mp hm
  refine ⟨i,lt,?_⟩
  simp only [entry,List.getElem?_eq_getElem lt,Option.getD_some,he]
  exact sub

private theorem digit {j m w i : Nat} (r q : Nat) (e : j = r+m*w*q) (h : r<m*w)
    (lo : i*w ≤ r) (hi : r<(i+1)*w) : j % (m*w) / w = i := by
  rw [e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]
  exact Nat.div_eq_of_lt_le lo hi

theorem grid {l : List Nat} (h : Frame l) : ∃ j<N, Grid l j := by
  obtain ⟨a,ha,sa⟩ := pick h 0 (by decide) (by decide) (by decide)
  obtain ⟨b,hb,sb⟩ := pick h 2 (by decide) (by decide) (by decide)
  obtain ⟨d,hd,sd⟩ := pick h 4 (by decide) (by decide) (by decide)
  change a<34 at ha
  change b<34 at hb
  change d<2 at hd
  let j := a+34*b+2312*d
  have a0 : index (slot 0) j = a := by
    change j % (34*1)/1 = a
    apply digit a (b+68*d) <;> omega
  have a2 : index (slot 2) j = b := by
    change j % (34*34)/34 = b
    apply digit (a+34*b) (2*d) <;> omega
  have a4 : index (slot 4) j = d := by
    change j % (2*2312)/2312 = d
    apply digit j 0 <;> omega
  refine ⟨j,by unfold N; omega,?_⟩
  intro z hi ne nv
  have : z=0 ∨ z=2 ∨ z=4 := by omega
  rcases this with rfl|rfl|rfl
  · rw [a0]; exact sa
  · rw [a2]; exact sb
  · rw [a4]; exact sd

def pane0 (x : Nat) :=
  let c := slot ((x-1)%5)
  let i := (x-1)/5
  anyOf ((List.range (width c)).filter fun a => (entry c a).testBit i)
    (stripe (times c) (base c) (width c))

def map0 := (List.range 149).map pane0

def cell0 (t : List Nat) (x : Nat) :=
  if x ∈ t then low N else
  if x=0 ∨ 148<x ∨ (x-1)%5=1 ∨ (x-1)%5=3 then 0 else map0[x]?.getD 0

theorem sound {l t : List Nat} {j x : Nat} (hj : j<N) (h : Grid l j) (ht : t ⊆ l)
    (bit : (cell0 t x).testBit j = true) : x ∈ l := by
  unfold cell0 at bit
  split at bit
  · exact ht (by assumption)
  split at bit
  · simp at bit
  rename_i ok
  have lim : x < 149 := by omega
  have atx : map0[x]?.getD 0 = pane0 x := by simp [map0,lim]
  rw [atx] at bit
  let z := (x-1)%5
  let c := slot z
  have range : 0 < base c ∧ N ≤ width c * base c * 2^times c := by
    have : z=0 ∨ z=2 ∨ z=4 := by unfold z; omega
    unfold c
    rcases this with eq|eq|eq <;> rw [eq] <;> decide
  obtain ⟨a,mem,test⟩ := (anyOf_bit ..).mp bit
  obtain ⟨ma,present⟩ := List.mem_filter.mp mem
  have idx : index c j = a := of_decide_eq_true ((stripe_bit range.1
    (List.mem_range.mp ma) (Nat.lt_of_lt_of_le hj range.2)).symm.trans test)
  have sub := h z (by unfold z; omega) (by unfold z; omega) (by unfold z; omega)
  unfold c at idx
  rw [idx] at sub
  exact sub (List.mem_map.mpr ⟨(x-1)/5,List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),present⟩,
    by unfold point z; omega⟩)

def test3 (p : List Nat) (a : Atom) :=
  if a.1.all (· < 29) then
    LinesAt (cell0 (a.1.map (point 3) ++ p)) a.2
  else 0

structure Wide (l V : List Nat) : Prop where
  free : Free l
  fixed : Frame l
  sub : V ⊆ l
  hit : hits (holes V 3)
  limit : (holes V 3).length≤8
  last : 29 ∈ holes V 3

theorem wide {l V : List Nat} (f : Free l) (fx : Frame l) (sv : V ⊆ l)
    (dv : V.Nodup) (lv : Loc V 3) (size : 22≤V.length) : Wide l V := by
  obtain ⟨hit,n⟩ := Third.account3 f sv dv lv
  refine ⟨f,fx,sv,hit,by omega,(hmem ..).mpr ⟨by decide,?_⟩⟩
  intro bad
  have out := (lv _ bad).2
  exact absurd out (by decide)

theorem obligation {j : Nat} {l V pins : List Nat} (hj : j<N) (view : Grid l j)
    (h : Wide l V) (sub : pins ⊆ l) (a : Atom) (ok : (test3 pins a).testBit j=true) :
    ∃ i∈a.1, i∈holes V 3 := by
  unfold test3 at ok
  split at ok
  · rename_i lim
    apply Classical.byContradiction
    intro no
    have known : a.1.map (point 3) ++ pins ⊆ l := by
      intro x hx
      rcases List.mem_append.mp hx with m|m
      · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp m
        apply h.sub
        exact Classical.byContradiction fun miss => no ⟨i,hi,(hmem ..).mpr
          ⟨Nat.lt_trans (of_decide_eq_true (List.all_eq_true.mp lim i hi)) (by decide),miss⟩⟩
      exact sub m
    exact falsify h.free (fun _ e => sound hj view known e) ok
  · simp at ok


/-- For overlapping demands the out-of-range row is already one of the five
    heads. The remaining obligations still share the same three digits. -/
def exception (p : List Nat) (as : List Atom) :=
  if Near.close5 ([29] :: as.map Prod.fst) then both as (test3 p) (low N)
  else 0

theorem impossible {j : Nat} {l V pins : List Nat} (hj : j<N) (view : Grid l j)
    (h : Wide l V) (sub : pins ⊆ l) (as : List Atom)
    (bit : (exception pins as).testBit j=true) : False := by
  unfold exception at bit
  split at bit
  · rename_i ok
    apply Near.close5_sound ok _ h.hit h.limit (fun _ m => ((hmem ..).mp m).1)
    intro g hg
    rcases List.mem_cons.mp hg with rfl|m
    · exact ⟨29,by simp,h.last⟩
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp m
    exact obligation hj view h sub a (((both_bit ..).mp bit).2 _ ha)
  · simp at bit

#print axioms grid
#print axioms sound
#print axioms wide
#print axioms obligation
#print axioms impossible
end MidShort
