import FourPick
namespace Zero
open Columns Saturation Rim PairCut Tiles Packed
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

def firstRows : List Atom :=
  [([0],[(1,2),(1,1)]),([1],[(4,1),(2,2)]),([2],[(5,2),(9,1)]),([3],[(10,2),(14,1)])]

theorem forced {l V : List Nat} (h : Tiles.Case l V) (sub : [1,6,11,16] ⊆ l) :
    [0,1,2,3] ⊆ holes V 2 := by
  obtain ⟨j,hj,view⟩ := choose h.fixed
  have checks : firstRows.all (fun a => Tiles.test [1,6,11,16] a == low N)=true := by decide +kernel
  have get (i : Nat) (m : i∈[0,1,2,3]) : ∃ a ∈ firstRows, a.1=[i] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl <;> simp [firstRows]
  intro i hi
  obtain ⟨a,ha,e⟩ := get i hi
  have bit : (Tiles.test [1,6,11,16] a).testBit j = true := by
    rw [beq_iff_eq.mp (List.all_eq_true.mp checks a ha),low_bit,decide_eq_true hj]
  have r := demands hj view h sub a bit
  simpa only [e,List.mem_singleton,exists_eq_left] using r

/-- In adjacent blocks of six with only one hole each, the distance
    between the holes is at most five: stride two rules out distance six. -/
private theorem gap {H : List Nat} (g : hits H) (t x y : Nat) (room : t+11<30)
    (a : t ≤ x ∧ x<t+6) (b : t+6 ≤ y ∧ y<t+12)
    (only : ∀ z ∈ H, t ≤ z → z<t+12 → z=x ∨ z=y) : y ≤ x+5 := by
  obtain ⟨u,h,lo,hi⟩ := blockHole g (x+1) (by omega)
  have d := only u h (by omega) (by omega)
  have k : y ≤ x+6 := by omega
  by_cases e : y=x+6
  · let z := t+1-((x-t)%2)
    have a0 : t ≤ z ∧ z ≤ t+1 := by unfold z; omega
    have ne : z%2 ≠ x%2 := by unfold z; omega
    have miss {w : Nat} (hw : w ∈ H) (lo : t ≤ w) (hi : w<t+12) (step : w%2=z%2) : False := by
      have := only w hw lo hi
      omega
    rcases g 2 (by decide) (by decide) z (by omega) with m|m|m|m|m|m <;>
      exact False.elim (miss m (by omega) (by omega) (by omega))
  · omega


def gaps := [0,1,2,3,9,14,19,24]

theorem lock {H : List Nat} (g : hits H) (sz : H.length≤8) (sub : [0,1,2,3] ⊆ H) :
    ∀ i, i∈H ↔ i∈gaps := by
  obtain ⟨a,ma,ha⟩ := blockHole g 6 (by decide)
  obtain ⟨b,mb,hb⟩ := blockHole g 12 (by decide)
  obtain ⟨c,mc,hc⟩ := blockHole g 18 (by decide)
  obtain ⟨d,md,hd⟩ := blockHole g 24 (by decide)
  have take : [a,b,c,d,0,1,2,3] ⊆ H := by
    intro i hi
    simp only [List.mem_cons] at hi
    rcases hi with rfl|rfl|rfl|rfl|m <;> first | assumption | exact sub (by simpa only [List.mem_cons] using m)
  have cover := exact_holes (by simp; omega) take sz
  have pos {z : Nat} (hz : z∈H) :
      z=a ∨ z=b ∨ z=c ∨ z=d ∨ z=0 ∨ z=1 ∨ z=2 ∨ z=3 := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using cover hz
  have ab := gap g 6 a b (by decide) ha hb (by intro z hz lo hi; have := pos hz; omega)
  have bc := gap g 12 b c (by decide) hb hc (by intro z hz lo hi; have := pos hz; omega)
  have cd := gap g 18 c d (by decide) hc hd (by intro z hz lo hi; have := pos hz; omega)
  obtain ⟨u,mu,hu⟩ := blockHole g 4 (by decide)
  have p := pos mu
  have ea : a=9 := by omega
  have eb : b=14 := by omega
  have ec : c=19 := by omega
  have ed : d=24 := by omega
  subst a b c d
  intro i
  have iff : i∈H ↔ i∈[9,14,19,24,0,1,2,3] := ⟨fun h => cover h,fun h => take h⟩
  rw [iff]
  simp only [gaps,List.mem_cons,List.not_mem_nil,or_false]
  omega

def Unmarked (s : List Nat) := Wins22 s ∧ ¬ Tens.Anchored s

theorem shape (cut : NoPinShape) {s : List Nat} (h : Unmarked s) :
    (∀ x, x∈openCol s 0 ↔ x∈[1,6,11,16]) ∧ (∀ i, i∈holes s 2 ↔ i∈gaps) := by
  have left := cut h.1 h.2
  have sub : [1,6,11,16] ⊆ s := fun x hx => subCol s 0 ((left x).mpr hx)
  have q := (dense_info h.1).1
  have rows := lock q.hit q.limit (forced q sub)
  refine ⟨left,fun i => ?_⟩
  rw [←rows,hmem,hmem]
  have m : point 2 i ∈ openCol s 2 ↔ point 2 i ∈ s := by
    rw [openCol,List.mem_filter]
    have e : (point 2 i - 1)%5=2 := by unfold point; omega
    simp [e]
  rw [m]

private theorem forward (cut : NoPinShape) {s t : List Nat} {q : Triple} (hs : Unmarked s) (ht : Unmarked t)
    (a : Trace s q) (b : Trace t q) : s ⊆ t := by
  intro x hx
  have lim := hs.1.1.1.2.1 _ hx
  let i := (x-1)/5
  have hi : i<30 := by unfold i; omega
  have atx (c : Nat) (eq : (x-1)%5=c) : point c i=x := by unfold point i; omega
  have use (c m : Nat) (eq : (x-1)%5=c) (u : Represents s c m) (v : Represents t c m) : x∈t := by
    have iff := (u i hi).symm.trans (v i hi)
    rw [atx c eq] at iff
    exact iff.mp hx
  have cases : (x-1)%5=0 ∨ (x-1)%5=1 ∨ (x-1)%5=2 ∨ (x-1)%5=3 ∨ (x-1)%5=4 := by omega
  rcases cases with e|e|e|e|e
  · have mem : x ∈ openCol s 0 := List.mem_filter.mpr ⟨hx,beq_iff_eq.mpr e⟩
    exact (List.mem_filter.mp (((shape cut ht).1 x).mpr (((shape cut hs).1 x).mp mem))).1
  · exact use 1 _ e a.1 b.1
  · have iff := ((shape cut hs).2 i).trans ((shape cut ht).2 i).symm
    rw [hmem,hmem,atx 2 e] at iff
    exact Classical.byContradiction fun h => (iff.mpr ⟨hi,h⟩).2 hx
  · exact use 3 _ e a.2.1 b.2.1
  · exact use 4 _ e a.2.2 b.2.2

theorem unique (cut : NoPinShape) {s t : List Nat} {q : Triple} (hs : Unmarked s) (ht : Unmarked t)
    (a : Trace s q) (b : Trace t q) : Same s t :=
  fun _ => ⟨fun m => forward cut hs ht a b m,fun m => forward cut ht hs b a m⟩

#print axioms forced
#print axioms lock
#print axioms shape
#print axioms unique
end Zero
