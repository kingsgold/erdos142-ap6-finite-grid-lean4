import Panels

/- Reuse the dummy digit 2 to index actual dense-column row sets. The three
   saturated digits keep their old meaning. Width 34 suffices per pin pair. -/
namespace PairCut
open Columns Packed Rim
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

private theorem at_fixed {l t : List Nat} {j x : Nat} (hj : j<N)
    (h : View l 2 j) (ht : t ⊆ l) (bit : (cell 2 t x).testBit j = true) : x ∈ l := by
  unfold cell at bit
  split at bit
  · exact ht (by assumption)
  split at bit
  · simp at bit
  rename_i ok
  have lim : x<149 := by omega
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

def LinesAt (F : Nat → Nat) (plans : Lines) := anyOf plans fun p =>
  if p.2=0 then 0 else both (List.range 6) (fun i => F (p.1+i*p.2)) (low N)

theorem falsify {l : List Nat} {F : Nat → Nat} {j : Nat} {plans : Lines} (f : Free l)
    (good : ∀ x, (F x).testBit j = true → x ∈ l) (bit : (LinesAt F plans).testBit j = true) : False := by
  obtain ⟨⟨a,d⟩,_,e⟩ := (anyOf_bit ..).mp bit
  dsimp only at e
  split at e
  · simp at e
  have each (i : Nat) (hi : i<6) : a+i*d ∈ l :=
    good _ (((both_bit ..).mp e).2 i (List.mem_range.mpr hi))
  exact f a d (by omega) (by simpa using each 0 (by decide)) (by simpa using each 1 (by decide))
    (each 2 (by decide)) (each 3 (by decide)) (each 4 (by decide)) (each 5 (by decide))

abbrev Bans := List (Nat × Lines)

def strike (pins : List Nat) (bans : Bans) (i : Nat) := anyOf bans fun p =>
  if p.1=i then LinesAt (cell 2 (point 2 i::pins)) p.2 else 0

def complete (pins : List Nat) (bans : Bans) (groups : List (List Nat)) :=
  anyOf groups (fun G => both G (strike pins bans) (low N)) = low N

/-- The certified group may depend on the saturated masks. -/
theorem omissions {l V pins : List Nat} {bans : Bans} {groups : List (List Nat)}
    (f : Free l) (fixed : Fixed l 2) (sub : V ⊆ l) (pin : pins ⊆ l)
    (lim : ∀ G ∈ groups, ∀ i ∈ G, i<30) (ok : complete pins bans groups) :
    ∃ G ∈ groups, G ⊆ holes V 2 := by
  obtain ⟨j,hj,h⟩ := Rim.choose fixed
  have bit := congrArg (fun z : Nat => z.testBit j) ok
  rw [low_bit,decide_eq_true hj] at bit
  obtain ⟨G,hG,all⟩ := (anyOf_bit ..).mp bit
  refine ⟨G,hG,?_⟩
  intro i hi
  refine (hmem ..).mpr ⟨lim _ hG _ hi,?_⟩
  intro present
  have t : point 2 i::pins ⊆ l := by
    intro x m
    rcases List.mem_cons.mp m with rfl|m
    · exact sub present
    · exact pin m
  obtain ⟨p,_,active⟩ := (anyOf_bit ..).mp (((both_bit ..).mp all).2 i hi)
  split at active
  · exact falsify f (fun _ => at_fixed hj h t) active
  · simp at active

def readKey (keys : List Nat) (d : Nat) := keys[d]?.getD (keys.headD 0)
def pane (keys : List Nat) (i : Nat) := anyOf
    ((List.range 34).filter fun b => (readKey keys b).testBit i) (stripe 2 34 34)
def panes (keys : List Nat) := (List.range 30).map (pane keys)
def value (keys t : List Nat) (x : Nat) :=
  if 1≤x ∧ x≤148 ∧ (x-1)%5=2 then (panes keys)[(x-1)/5]?.getD 0 else cell 2 t x

def Known (l keys : List Nat) (j : Nat) :=
    View l 2 j ∧ sites 2 (readKey keys (index 2 j)) ⊆ l

theorem select {l keys : List Nat} (fx : Fixed l 2) (short : keys.length≤34)
    (existsKey : ∃ m ∈ keys, sites 2 m ⊆ l) : ∃ j<N, Known l keys j := by
  obtain ⟨m,hm,sub⟩ := existsKey
  obtain ⟨b,hb,eq⟩ := List.mem_iff_getElem.mp hm
  obtain ⟨k,hk,view⟩ := Rim.choose fx
  let j := k%34+34*b+1156*(k/1156)
  change k<4624 at hk
  have i2 : index 2 j=b := by change j%1156/34=b; unfold j; omega
  refine ⟨j,by unfold j N; omega,?_,?_⟩
  · intro c lo hi ne
    have h : index c j=index c k := by
      have : c=1 ∨ c=3 ∨ c=4 := by omega
      rcases this with rfl|rfl|rfl
      · change j%34/1=k%34/1; unfold j; omega
      · change j%2312/1156=k%2312/1156; unfold j; omega
      · change j%4624/2312=k%4624/2312; unfold j; omega
    rw [h]; exact view c lo hi ne
  · simp only [i2,readKey,List.getElem?_eq_getElem hb,Option.getD_some,eq]
    exact sub

theorem actual {l keys t : List Nat} {j : Nat} (hj : j<N) (h : Known l keys j) (ht : t ⊆ l)
    (x : Nat) (bit : (value keys t x).testBit j = true) : x ∈ l := by
  unfold value at bit
  split at bit
  · rename_i ok
    have lim : (x-1)/5<30 := by omega
    have e : (panes keys)[(x-1)/5]?.getD 0 = pane keys ((x-1)/5) := by simp [panes,lim]
    rw [e] at bit
    obtain ⟨b,mem,covered⟩ := (anyOf_bit ..).mp bit
    obtain ⟨r,test⟩ := List.mem_filter.mp mem
    have idx : index 2 j=b := of_decide_eq_true ((stripe_bit (by decide) (List.mem_range.mp r)
        (Nat.lt_of_lt_of_le hj (by decide))).symm.trans covered)
    have sub := h.2
    rw [idx] at sub
    exact sub (List.mem_map.mpr ⟨(x-1)/5,List.mem_filter.mpr ⟨List.mem_range.mpr lim,test⟩,
      by unfold point; omega⟩)
  · exact at_fixed hj h.1 ht bit

#print axioms omissions
#print axioms select
#print axioms actual
end PairCut
