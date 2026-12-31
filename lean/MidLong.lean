import ThirdMax

/- Ordered pair (1,0). The missing panel digit is 1, while the actual
   dense unsaturated column is 0, including the possible site 146. -/
namespace MidLong
open Columns Rim PairCut Packed Tiles Saturation
set_option maxHeartbeats 2100000
set_option maxRecDepth 4096

theorem account0 {l V : List Nat} (f : Free l) (sub : V ⊆ l) (nd : V.Nodup) (loc : Loc V 0) :
    hits (holes V 0) ∧ V.length+(holes V 0).length ≤ 30 := by
  have bound (x : Nat) (m : x ∈ V) : 1 ≤ x ∧ x ≤ 148 ∧ (x-1)%5=0 := by
    obtain ⟨h,b⟩ := loc x m
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    unfold point at *; omega
  have ok : Good V := by
    refine ⟨nd,fun x m => ⟨(bound x m).1,(bound x m).2.1⟩,?_⟩
    intro a d hd h0 h1 h2 h3 h4 h5
    exact f a d hd (sub h0) (sub h1) (sub h2) (sub h3) (sub h4) (sub h5)
  have eq : column V 0 = V.length := by
    unfold column
    rw [List.filter_eq_self.mpr (fun x hx => beq_iff_eq.mpr (bound x hx).2.2)]
  have len := Columns.count V ok 0
  exact ⟨hits_col V ok 0,by omega⟩

def test0 (p : List Nat) (a : Atom) :=
  if a.1.all (· < 30) then
    LinesAt (cell 1 (a.1.map (point 0) ++ p)) a.2
  else 0

structure Wide (l V : List Nat) : Prop where
  free : Free l
  fixed : Fixed l 1
  sub : V ⊆ l
  hit : hits (holes V 0)
  limit : (holes V 0).length≤8

theorem wide {l V : List Nat} (f : Free l) (fx : Fixed l 1) (sv : V ⊆ l)
    (dv : V.Nodup) (lv : Loc V 0) (size : 22≤V.length) : Wide l V := by
  obtain ⟨hit,n⟩ := account0 f sv dv lv
  exact ⟨f,fx,sv,hit,by omega⟩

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

theorem obligation {j : Nat} {l V pins : List Nat} (hj : j<N) (view : View l 1 j)
    (h : Wide l V) (sub : pins ⊆ l) (a : Atom) (ok : (test0 pins a).testBit j=true) :
    ∃ i∈a.1, i∈holes V 0 := by
  unfold test0 at ok
  split at ok
  · rename_i lim
    apply Classical.byContradiction
    intro no
    have known : a.1.map (point 0) ++ pins ⊆ l := by
      intro x hx
      rcases List.mem_append.mp hx with m|m
      · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp m
        apply h.sub
        exact Classical.byContradiction fun miss => no ⟨i,hi,(hmem ..).mpr
          ⟨of_decide_eq_true (List.all_eq_true.mp lim i hi),miss⟩⟩
      exact sub m
    exact falsify h.free (fun _ e => sound hj view known e) ok
  · simp at ok

def checkPack (p : List Nat) (atoms : List Atom) :=
  if (atoms.length == 9 && decide (atoms.map Prod.fst).flatten.Nodup) ||
      Near.close5 (atoms.map Prod.fst) then
    both atoms (test0 p) (low N)
  else 0

def passes (r : Rule) := (anyOf r.2.2 fun pick =>
    checkPack r.1 (pick.map (fetch r.2.1))) == low N

theorem forbid {r : Rule} {l V : List Nat} (h : Wide l V) (pass : passes r=true) : ¬ r.1 ⊆ l := by
  intro sub
  obtain ⟨j,hj,view⟩ := choose h.fixed
  have b := congrArg (fun n : Nat => n.testBit j) (beq_iff_eq.mp pass)
  rw [low_bit,decide_eq_true hj] at b
  obtain ⟨pick,_,ok⟩ := (anyOf_bit ..).mp b
  unfold checkPack at ok
  split at ok
  · rename_i shape
    simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at shape
    have meet : ∀ G∈(pick.map (fetch r.2.1)).map Prod.fst, ∃ i∈G, i∈holes V 0 := by
      intro G mem
      obtain ⟨a,ma,rfl⟩ := List.mem_map.mp mem
      exact obligation hj view h sub a (((both_bit ..).mp ok).2 _ ma)
    rcases shape with basic|overlap
    · obtain ⟨D,len,nd,take,_⟩ := Tiles.distinct basic.2 meet
      rw [List.length_map,basic.1] at len
      have cap := nd.length_le_of_subset take
      have sz := h.limit
      omega
    exact Near.close5_sound overlap meet h.hit h.limit (fun _ m => ((hmem ..).mp m).1)
  · simp at ok

theorem chapter {l V : List Nat} (h : Wide l V) {rs : List Rule} (check : rs.all passes=true) :
    Avoid l (rs.map Prod.fst) := by
  intro t ht
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ht
  exact forbid h (List.all_eq_true.mp check _ hr)

#print axioms account0
#print axioms wide
#print axioms obligation
#print axioms forbid
#print axioms chapter
end MidLong
