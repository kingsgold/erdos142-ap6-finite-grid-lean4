import Lock

namespace PairCut
open Saturation Columns
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

/-- No prescribed U size. Columns 1,3,4 are saturated, column 2 has at
    least 21 sites, and the whole set contains at least two anchors. -/
def Class (s : List Nat) : Prop := Good s ∧ column s 1=23 ∧ column s 3=23 ∧
    column s 4=23 ∧ 21≤column s 2 ∧ Two s

def Wins (s : List Nat) := Class s ∧ s.length=95

private theorem mass (s : List Nat) :
    column s 0 + (column s 1 + (column s 2 + (column s 3 + column s 4))) = s.length := by
  induction s with
  | nil => rfl
  | cons x l ih =>
    have possible : (x-1)%5=0 ∨ (x-1)%5=1 ∨ (x-1)%5=2 ∨ (x-1)%5=3 ∨ (x-1)%5=4 := by omega
    unfold column at *
    rcases possible with h|h|h|h|h <;>
      simp only [List.length_cons,List.filter_cons,h] <;> simp <;> omega

theorem situation {s : List Nat} (h : Class s) : Rim.Fixed s 2 ∧
    ((131 ∈ s ∧ 141 ∈ s ∧ openCol s 0 ⊆ [1,131,141,146]) ∨
     (136 ∈ s ∧ 141 ∈ s ∧ openCol s 0 ⊆ [1,136,141,146])) ∧ column s 0 ≤ 4 := by
  obtain ⟨g,h1,h3,h4,large,pin⟩ := h
  have fx : Rim.Fixed s 2 := by
    intro z i j ne
    have h : column s z=23 := by
      have : z=1 ∨ z=3 ∨ z=4 := by omega
      rcases this with rfl|rfl|rfl <;> assumption
    obtain ⟨m,mem,rep⟩ := hot_columns s g z h
    refine ⟨m,mem,?_⟩
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    have b := List.mem_filter.mp hy
    exact (rep y (List.mem_range.mp b.1)).mp b.2
  have sub (z) : openCol s z ⊆ s := fun _ m => (List.mem_filter.mp m).1
  have loc (z) : Loc (openCol s z) z := by
    intro x hx
    have b := g.2.1 _ (sub z hx)
    have e := beq_iff_eq.mp (List.mem_filter.mp hx).2
    exact ⟨List.mem_map.mpr ⟨(x-1)/5,List.mem_range.mpr (by omega),by unfold point; omega⟩,b.2⟩
  have nd (z) : (openCol s z).Nodup := List.filter_sublist.nodup g.1
  exact ⟨fx,(narrow g.2.2 fx pin (sub 0) (sub 2) (nd 2) (loc 0) (loc 2) large).2,
    at_most_four g.2.2 fx pin (sub 0) (sub 2) (nd 0) (nd 2) (loc 0) (loc 2) large⟩

private theorem large_bound {s : List Nat} (h : Class s) (big : 95 ≤ s.length) :
    s.length=95 ∧ column s 0=4 ∧ column s 2=22 := by
  have c0 := (situation h).2.2
  obtain ⟨g,h1,h3,h4,_,_⟩ := h
  have n := mass s
  have c2 := cap allSlices _ g 2
  by_cases e : column s 2=23
  · have high : Four.full s 0 := by
      intro z hi ne
      have : z=1 ∨ z=2 ∨ z=3 ∨ z=4 := by omega
      rcases this with rfl|rfl|rfl|rfl <;> assumption
    have := Four.upper g (by decide) high
    change s.length ≤ 94 at this
    omega
  · omega

theorem upper {s : List Nat} (h : Class s) : s.length ≤ 95 := by
  by_cases big : 95 ≤ s.length
  · exact Nat.le_of_eq (large_bound h big).1
  · omega

theorem shape {s : List Nat} (h : Wins s) :
    profile s = [4,23,22,23,23] ∧ (∀ x, x ∈ openCol s 0 ↔ x ∈ [1,131,141,146]) ∧
    (∀ i, i ∈ holes s 2 ↔ i ∈ missingRows) := by
  obtain ⟨_,n0,n2⟩ := large_bound h.1 (Nat.le_of_eq h.2.symm)
  obtain ⟨fx,disj,_⟩ := situation h.1
  obtain ⟨g,h1,h3,h4,_,pins⟩ := h.1
  obtain ⟨p,_,lock⟩ := lock_pair g fx pins (Nat.le_of_eq n2.symm)
  refine ⟨by simp only [profile,n0,n2,h1,h3,h4],?_,lock⟩
  rcases disj with yes|no
  · have nd : (openCol s 0).Nodup := List.filter_sublist.nodup g.1
    have back := Rim.exact_holes nd yes.2.2 (show [1,131,141,146].length ≤ (openCol s 0).length from
      Nat.le_of_eq n0.symm)
    exact fun _ => ⟨fun m => yes.2.2 m,fun m => back m⟩
  · have mem : 131 ∈ openCol s 0 := List.mem_filter.mpr ⟨p,by decide⟩
    exact False.elim ((by decide : 131 ∉ [1,136,141,146]) (no.2.2 mem))

abbrev Triple := Nat × Nat × Nat

def Trace (s : List Nat) (q : Triple) :=
  Represents s 1 q.1 ∧ Represents s 3 q.2.1 ∧ Represents s 4 q.2.2

def Same (s t : List Nat) := ∀ x, x ∈ s ↔ x ∈ t

private theorem forward {s t : List Nat} {q : Triple} (hs : Wins s) (ht : Wins t)
    (a : Trace s q) (b : Trace t q) : s ⊆ t := by
  intro x hx
  have lim := hs.1.1.2.1 _ hx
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
    exact (List.mem_filter.mp (((shape ht).2.1 x).mpr (((shape hs).2.1 x).mp mem))).1
  · exact use 1 _ e a.1 b.1
  · have iff := ((shape hs).2.2 i).trans ((shape ht).2.2 i).symm
    rw [hmem,hmem,atx 2 e] at iff
    exact Classical.byContradiction fun h => (iff.mpr ⟨hi,h⟩).2 hx
  · exact use 3 _ e a.2.1 b.2.1
  · exact use 4 _ e a.2.2 b.2.2

theorem unique {s t : List Nat} {q : Triple} (hs : Wins s) (ht : Wins t)
    (a : Trace s q) (b : Trace t q) : Same s t :=
  fun _ => ⟨fun m => forward hs ht a b m,fun m => forward ht hs b a m⟩

#print axioms upper
#print axioms shape
#print axioms unique
end PairCut
