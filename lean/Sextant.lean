import DecEnd

/- The dictionary key is the actual dense column. Reuse the r14 bit number
   for the *three fixed columns only*. In particular both (1,3) and (3,1)
   use columns 0,2,4. All variable sites use their actual coordinates. -/
namespace Sextant
open Columns Rim Packed Tiles Saturation PairCut
set_option maxHeartbeats 2300000
set_option maxRecDepth 4096

def sparse (v : Nat) := if v=3 then 1 else 3
def slot (v : Nat) := if v=3 then 1 else v
def span (v : Nat) := Trays.span (slot v)
abbrev Grid (v j : Nat) (l : List Nat) := Trays.Grid (slot v) j l

def Frame (v : Nat) (l : List Nat) := ∀ c, c<5 → c≠sparse v → c≠v →
    ∃ m∈allowed c, sites c m ⊆ l

theorem valid {v : Nat} (hv : v<5) : Trays.Valid (slot v) := by
  unfold Trays.Valid slot
  split <;> omega

theorem grid {l : List Nat} {v : Nat} (hv : v<5) (h : Frame v l) :
    ∃ j<span v, Grid v j l := by
  apply Trays.grid (valid hv)
  intro c hi ne nv
  by_cases e : v=3
  · subst v
    exact h c hi nv ne
  · simp [slot,e] at nv
    exact h c hi (by simpa [sparse,e] using ne) nv

structure Wide (v : Nat) (l V : List Nat) : Prop where
  valid : v<5
  free : Free l
  fixed : Frame v l
  sub : V ⊆ l
  hit : hits (holes V v)
  limit : (holes V v).length≤9
  last : 3≤v → 29 ∈ holes V v

theorem wide {v : Nat} {l V : List Nat} (hv : v<5) (f : Free l) (fx : Frame v l) (sv : V ⊆ l)
    (dv : V.Nodup) (lv : Loc V v) (size : 21≤V.length) : Wide v l V := by
  obtain ⟨hit,n⟩ := Trays.account hv f sv dv lv
  refine ⟨hv,f,fx,sv,hit,by omega,?_⟩
  intro short
  refine (hmem ..).mpr ⟨by decide,?_⟩
  intro bad
  have lim := (lv _ bad).2
  unfold point at lim
  omega

/-- Only 3≤v can assert row 29 without an actual line. -/
def testAt (v : Nat) (p : List Nat) (a : Atom) :=
  if 3≤v ∧ a.1=[29] then low (span v) else
  if a.1.all (· < 30) then Trays.lines (slot v) (a.1.map (point v) ++ p) a.2 else 0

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
    exact Trays.conflict (valid h.valid) hj view h.free known ok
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

#print axioms valid
#print axioms grid
#print axioms wide
#print axioms obligation
#print axioms impossible
end Sextant
