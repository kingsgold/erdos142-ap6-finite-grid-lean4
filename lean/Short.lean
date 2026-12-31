import StripBounds

/- Short V: column 4 has points 5+5*i only up through 145.
   In the common 30-row domain row 29 is a *known hole*. -/
namespace Short
open Columns Rim PairCut Packed Tiles Saturation
set_option maxHeartbeats 2100000
set_option maxRecDepth 4096

theorem account4 {l V : List Nat} (f : Free l) (sub : V ⊆ l) (nd : V.Nodup) (loc : Loc V 4) :
    hits (holes V 4) ∧ V.length+(holes V 4).length ≤ 30 := by
  have bound (x : Nat) (m : x ∈ V) : 1 ≤ x ∧ x ≤ 148 ∧ (x-1)%5=4 := by
    obtain ⟨h,b⟩ := loc x m
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    unfold point at *; omega
  have ok : Good V := by
    refine ⟨nd,fun x m => ⟨(bound x m).1,(bound x m).2.1⟩,?_⟩
    intro a d hd h0 h1 h2 h3 h4 h5
    exact f a d hd (sub h0) (sub h1) (sub h2) (sub h3) (sub h4) (sub h5)
  have eq : column V 4 = V.length := by
    unfold column
    rw [List.filter_eq_self.mpr (fun x hx => beq_iff_eq.mpr (bound x hx).2.2)]
  have len := Columns.count V ok 4
  exact ⟨hits_col V ok 4,by omega⟩

def test4 (p : List Nat) (a : Atom) :=
  if a.1.all (· < 29) then
    LinesAt (cell 4 (a.1.map (point 4) ++ p)) a.2
  else 0

structure Wide (l V : List Nat) : Prop where
  free : Free l
  fixed : Fixed l 4
  sub : V ⊆ l
  hit : hits (holes V 4)
  limit : (holes V 4).length≤8
  last : 29 ∈ holes V 4

theorem wide {l V : List Nat} (f : Free l) (fx : Fixed l 4) (sv : V ⊆ l)
    (dv : V.Nodup) (lv : Loc V 4) (size : 22≤V.length) : Wide l V := by
  obtain ⟨hit,n⟩ := account4 f sv dv lv
  refine ⟨f,fx,sv,hit,by omega,(hmem ..).mpr ⟨by decide,?_⟩⟩
  intro bad
  have out := (lv _ bad).2
  exact absurd out (by decide)

-- Copy of the private cell interpretation in r06; no use of Tiles.Case.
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

theorem obligation {j : Nat} {l V pins : List Nat} (hj : j<N) (view : View l 4 j)
    (h : Wide l V) (sub : pins ⊆ l) (a : Atom) (ok : (test4 pins a).testBit j=true) :
    ∃ i∈a.1, i∈holes V 4 := by
  unfold test4 at ok
  split at ok
  · rename_i lim
    apply Classical.byContradiction
    intro no
    have known : a.1.map (point 4) ++ pins ⊆ l := by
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
  if Near.close5 ([29] :: as.map Prod.fst) then both as (test4 p) (low N)
  else 0

theorem impossible {j : Nat} {l V pins : List Nat} (hj : j<N) (view : View l 4 j)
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

#print axioms account4
#print axioms wide
#print axioms obligation
#print axioms impossible
end Short
