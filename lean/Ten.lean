import Overlap

/- The nine-hole case cannot reuse the eight-hole contradiction. Reuse
   only the point predicates and disjoint selection lemma, and raise the
   number of demanded holes to ten. -/
namespace Tens
open Columns Rim PairCut Packed Tiles
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

structure Wide (l V : List Nat) : Prop where
  free : Free l
  fixed : Fixed l 2
  sub : V ⊆ l
  hit : hits (holes V 2)
  limit : (holes V 2).length≤9

theorem wide {l V : List Nat} (f : Free l) (fx : Fixed l 2) (sv : V ⊆ l)
    (dv : V.Nodup) (lv : Loc V 2) (size : 21≤V.length) : Wide l V := by
  obtain ⟨hit,n⟩ := account f sv dv lv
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

theorem obligation {j : Nat} {l V pins : List Nat} (hj : j<N) (view : View l 2 j)
    (h : Wide l V) (sub : pins ⊆ l) (a : Atom) (ok : (Tiles.test pins a).testBit j=true) :
    ∃ i∈a.1, i∈holes V 2 := by
  unfold Tiles.test at ok
  split at ok
  · rename_i lim
    apply Classical.byContradiction
    intro no
    have known : a.1.map (point 2) ++ pins ⊆ l := by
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
  if (atoms.length == 10 && decide (atoms.map Prod.fst).flatten.Nodup) ||
      tight (atoms.map Prod.fst) then
    both atoms (Tiles.test p) (low N)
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
    have meet : ∀ G∈(pick.map (fetch r.2.1)).map Prod.fst, ∃ i∈G, i∈holes V 2 := by
      intro G mem
      obtain ⟨a,ma,rfl⟩ := List.mem_map.mp mem
      exact obligation hj view h sub a (((both_bit ..).mp ok).2 _ ma)
    rcases shape with basic|overlap
    · obtain ⟨D,len,nd,take,_⟩ := Tiles.distinct basic.2 meet
      rw [List.length_map,basic.1] at len
      have cap := nd.length_le_of_subset take
      have sz := h.limit
      omega
    exact tight_sound overlap meet h.hit h.limit (fun _ m => ((hmem ..).mp m).1)
  · simp at ok

theorem chapter {l V : List Nat} (h : Wide l V) {rs : List Rule} (check : rs.all passes=true) :
    Avoid l (rs.map Prod.fst) := by
  intro t ht
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ht
  exact forbid h (List.all_eq_true.mp check _ hr)

#print axioms wide
#print axioms obligation
#print axioms forbid
#print axioms chapter
end Tens
