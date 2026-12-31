import Decade

namespace Decade
open Columns Rim Packed Tiles Saturation PairCut
set_option maxHeartbeats 2300000
set_option maxRecDepth 4096

structure Wide (v : Nat) (l V : List Nat) : Prop where
  valid : Valid v
  free : Free l
  fixed : Frame v l
  sub : V ⊆ l
  hit : hits (holes V v)
  limit : (holes V v).length≤9
  last : 3≤v → 29 ∈ holes V v

theorem wide {v : Nat} {l V : List Nat} (hv : Valid v) (f : Free l) (fx : Frame v l) (sv : V ⊆ l)
    (dv : V.Nodup) (lv : Loc V v) (size : 21≤V.length) : Wide v l V := by
  have hi : v<5 := by unfold Valid at hv; omega
  obtain ⟨hit,n⟩ := Trays.account hi f sv dv lv
  refine ⟨hv,f,fx,sv,hit,by omega,?_⟩
  intro short
  refine (hmem ..).mpr ⟨by decide,?_⟩
  intro bad
  have lim := (lv _ bad).2
  unfold point at lim
  omega

def lines (v : Nat) (t : List Nat) (plans : Lines) := anyOf plans fun p =>
  if p.2=0 then 0 else both (List.range 6) (fun i => cellAt v t (p.1+i*p.2)) (low (span v))

theorem conflict {l t : List Nat} {v j : Nat} {plans : Lines} (hv : Valid v)
    (hj : j<span v) (view : Grid v j l) (f : Free l) (known : t ⊆ l)
    (bit : (lines v t plans).testBit j=true) : False := by
  obtain ⟨⟨a,d⟩,_,e⟩ := (anyOf_bit ..).mp bit
  dsimp only at e
  split at e
  · simp at e
  have each (i : Nat) (hi : i<6) : a+i*d ∈ l :=
    sound hv hj view known (((both_bit ..).mp e).2 i (List.mem_range.mpr hi))
  exact f a d (by omega) (by simpa using each 0 (by decide)) (by simpa using each 1 (by decide))
    (each 2 (by decide)) (each 3 (by decide)) (each 4 (by decide)) (each 5 (by decide))

/-- Only 3≤v can assert row 29 without an actual line. -/
def testAt (v : Nat) (p : List Nat) (a : Atom) :=
  if 3≤v ∧ a.1=[29] then low (span v) else
  if a.1.all (· < 30) then lines v (a.1.map (point v) ++ p) a.2 else 0

theorem obligation {v j : Nat} {l V pins : List Nat} (hj : j<span v) (view : Grid v j l)
    (h : Wide v l V) (sub : pins ⊆ l) (a : Atom) (ok : (testAt v pins a).testBit j=true) :
    ∃ i∈a.1, i∈holes V v := by
  unfold testAt at ok
  split at ok
  · rename_i last
    exact ⟨29,by simp [last.2],h.last last.1⟩
  split at ok
  · rename_i lim
    apply Classical.byContradiction
    intro no
    have known : a.1.map (point v) ++ pins ⊆ l := by
      intro x hx
      rcases List.mem_append.mp hx with m|m
      · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp m
        apply h.sub
        exact Classical.byContradiction fun miss => no ⟨i,hi,(hmem ..).mpr
          ⟨of_decide_eq_true (List.all_eq_true.mp lim i hi),miss⟩⟩
      exact sub m
    exact conflict h.valid hj view h.free known ok
  · simp at ok

def extra (v : Nat) (p : List Nat) (atoms : List Atom) :=
  if (atoms.length == 10 && decide (atoms.map Prod.fst).flatten.Nodup) ||
      Tens.tight (atoms.map Prod.fst) then
    both atoms (testAt v p) (low (span v))
  else 0

theorem impossible {v j : Nat} {l V pins : List Nat} (hj : j<span v) (view : Grid v j l)
    (h : Wide v l V) (sub : pins ⊆ l) (atoms : List Atom)
    (ok : (extra v pins atoms).testBit j=true) : False := by
  unfold extra at ok
  split at ok
  · rename_i shape
    simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at shape
    have meet : ∀ G∈atoms.map Prod.fst, ∃ i∈G, i∈holes V v := by
      intro G mem
      obtain ⟨a,ma,rfl⟩ := List.mem_map.mp mem
      exact obligation hj view h sub a (((both_bit ..).mp ok).2 _ ma)
    rcases shape with basic|overlap
    · obtain ⟨D,len,nd,take,_⟩ := Tiles.distinct basic.2 meet
      rw [List.length_map,basic.1] at len
      have cap := nd.length_le_of_subset take
      have sz := h.limit
      omega
    exact Tens.tight_sound overlap meet h.hit h.limit (fun _ m => ((hmem ..).mp m).1)
  · simp at ok

#print axioms wide
#print axioms conflict
#print axioms obligation
#print axioms impossible
end Decade
