import LongRoute

/- Each code is 10*u+v. We reuse the actual fixed columns from the previous
   proofs. The color index chooses a long U coordinate, never a V-coordinate. -/
namespace Flank
open Columns Rim Packed Tiles Saturation PairCut
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

def Valid (q : Nat) := q=3 ∨ q=4 ∨ q=13
def shade (q : Nat) := if q=13 then 0 else 1
def sparse (q : Nat) := Eleven.sparse (shade q)
def dense (q : Nat) := q%10
def span := 2312

theorem coordinates {q : Nat} (h : Valid q) :
    q=10*sparse q+dense q ∧ sparse q<3 ∧ 3≤dense q ∧ dense q<5 := by
  rcases h with rfl|rfl|rfl <;> decide

def Frame (q : Nat) (l : List Nat) := ∀ c, c<5 → c≠sparse q → c≠dense q →
    ∃ m∈allowed c, sites c m ⊆ l

def Grid (q j : Nat) (l : List Nat) : Prop :=
  if q=13 then Sextant.Grid 3 j l else Decade.Grid q j l

theorem grid {l : List Nat} {q : Nat} (h : Valid q) (fixed : Frame q l) :
    ∃ j<span, Grid q j l := by
  rcases h with rfl|rfl|rfl
  · exact Decade.grid (v:=3) (by unfold Decade.Valid; decide) fixed
  · exact Decade.grid (v:=4) (by unfold Decade.Valid; decide) fixed
  · exact Sextant.grid (v:=3) (by decide) fixed

def lines (q : Nat) (points : List Nat) (plans : Lines) :=
  if q=13 then Trays.lines 1 points plans else Decade.lines q points plans

theorem conflict {l t : List Nat} {q j : Nat} {plans : Lines} (hq : Valid q)
    (hj : j<span) (view : Grid q j l) (f : Free l) (known : t ⊆ l)
    (bit : (lines q t plans).testBit j=true) : False := by
  rcases hq with rfl|rfl|rfl
  · exact Decade.conflict (v:=3) (plans:=plans) (by unfold Decade.Valid; decide) hj view f known bit
  · exact Decade.conflict (v:=4) (plans:=plans) (by unfold Decade.Valid; decide) hj view f known bit
  · exact Trays.conflict (v:=1) (plans:=plans) (Sextant.valid (v:=3) (by decide)) hj view f known bit

structure Wide (q : Nat) (l V : List Nat) : Prop where
  valid : Valid q
  free : Free l
  fixed : Frame q l
  sub : V ⊆ l
  hit : hits (holes V (dense q))
  limit : (holes V (dense q)).length≤10
  last : 29∈holes V (dense q)

theorem wide {q : Nat} {l V : List Nat} (hq : Valid q) (f : Free l) (fx : Frame q l) (sv : V ⊆ l)
    (dv : V.Nodup) (lv : Loc V (dense q)) (size : 20≤V.length) : Wide q l V := by
  obtain ⟨_,_,lo,hi⟩ := coordinates hq
  obtain ⟨hit,n⟩ := Trays.account hi f sv dv lv
  refine ⟨hq,f,fx,sv,hit,by omega,?_⟩
  refine (hmem ..).mpr ⟨by decide,?_⟩
  intro bad
  have lim := (lv _ bad).2
  unfold point at lim
  omega

def testAt (q : Nat) (p : List Nat) (a : Atom) :=
  if a.1=[29] then low span else
  if a.1.all (· < 30) then lines q (a.1.map (point (dense q)) ++ p) a.2 else 0

theorem obligation {q j : Nat} {l V pins : List Nat} (hj : j<span) (view : Grid q j l)
    (h : Wide q l V) (sub : pins ⊆ l) (a : Atom) (ok : (testAt q pins a).testBit j=true) :
    ∃ i∈a.1, i∈holes V (dense q) := by
  unfold testAt at ok
  split at ok
  · rename_i last
    exact ⟨29,by simp [last],h.last⟩
  split at ok
  · rename_i lim
    apply Classical.byContradiction
    intro no
    have known : a.1.map (point (dense q)) ++ pins ⊆ l := by
      intro x hx
      rcases List.mem_append.mp hx with m|m
      · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp m
        apply h.sub
        exact Classical.byContradiction fun miss => no ⟨i,hi,(hmem ..).mpr
          ⟨of_decide_eq_true (List.all_eq_true.mp lim i hi),miss⟩⟩
      exact sub m
    exact conflict h.valid hj view h.free known ok
  · simp at ok

def extra (q : Nat) (p : List Nat) (atoms : List Atom) :=
  if (atoms.length == 11 && decide (atoms.map Prod.fst).flatten.Nodup) ||
      Eleven.tight7 (atoms.map Prod.fst) then
    both atoms (testAt q p) (low span)
  else 0

theorem impossible {q j : Nat} {l V pins : List Nat} (hj : j<span) (view : Grid q j l)
    (h : Wide q l V) (sub : pins ⊆ l) (atoms : List Atom)
    (ok : (extra q pins atoms).testBit j=true) : False := by
  unfold extra at ok
  split at ok
  · rename_i shape
    simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at shape
    have meet : ∀ G∈atoms.map Prod.fst, ∃ i∈G, i∈holes V (dense q) := by
      intro G mem
      obtain ⟨a,ma,rfl⟩ := List.mem_map.mp mem
      exact obligation hj view h sub a (((both_bit ..).mp ok).2 _ ma)
    rcases shape with basic|overlap
    · obtain ⟨D,len,nd,take,_⟩ := Tiles.distinct basic.2 meet
      rw [List.length_map,basic.1] at len
      have cap := nd.length_le_of_subset take
      have sz := h.limit
      omega
    exact Eleven.tight7_sound overlap meet h.hit h.limit (fun _ m => ((hmem ..).mp m).1)
  · simp at ok

#print axioms coordinates
#print axioms grid
#print axioms conflict
#print axioms wide
#print axioms obligation
#print axioms impossible
end Flank
