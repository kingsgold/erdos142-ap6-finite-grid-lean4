import AfterLong

namespace Eleven
open Columns Saturation PairCut
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

def Dense (u v : Nat) (s : List Nat) := Good s ∧ 20≤column s v ∧
  ∀ z, z<5 → z≠u → z≠v → column s z=23

def At (u v : Nat) := ∀ s, Dense u v s → column s u≤6

theorem project (done : Finish) {v : Nat} (hv : v<3) : At (sparse v) v := by
  intro s d
  have fx : Frame v s := by
    intro c hi ne nv
    obtain ⟨m,mem,rep⟩ := hot_columns s d.1 c (d.2.2 c hi ne nv)
    refine ⟨m,mem,?_⟩
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    have b := List.mem_filter.mp hy
    exact (rep y (List.mem_range.mp b.1)).mp b.2
  have nd (z) : (openCol s z).Nodup := List.filter_sublist.nodup d.1.1
  exact done v hv d.1.2.2 fx (Zero.subCol s (sparse v)) (Zero.subCol s v)
    (nd (sparse v)) (nd v) (Zero.localCol d.1 _) (Zero.localCol d.1 v) d.2.1

private theorem reverse {c : Nat} (h : c<5) : mc (mc c)=c := by
  have : c=0 ∨ c=1 ∨ c=2 ∨ c=3 ∨ c=4 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl <;> decide

theorem reflected {u v : Nat} (hu : u<5) (hv : v<5) (cut : At (mc u) (mc v)) : At u v := by
  intro s d
  have other : Dense (mc u) (mc v) (s.map mirror) := by
    refine ⟨reflect_good d.1,?_,?_⟩
    · rw [reflect_col d.1.2.1 v hv]; exact d.2.1
    intro z hz ne nv
    have q := reflect_col d.1.2.1 (mc z) (Nat.mod_lt _ (by decide))
    rw [reverse hz] at q
    rw [q]
    apply d.2.2 _ (Nat.mod_lt _ (by decide))
    · exact fun eq => ne ((reverse hz).symm.trans (congrArg mc eq))
    · exact fun eq => nv ((reverse hz).symm.trans (congrArg mc eq))
  have h := cut _ other
  rw [reflect_col d.1.2.1 u hu] at h
  exact h

theorem pairs_if (done : Finish) {u v : Nat} (hu : u<3) (hv : v<3) (ne : u≠v) : At u v := by
  have right : At 0 1 := project (v:=1) done (by decide)
  have outer : At 0 2 := project (v:=2) done (by decide)
  have middle : At 1 0 := project (v:=0) done (by decide)
  have hi : u<5 := by omega
  have hj : v<5 := by omega
  have cases : u=0 ∨ u=1 ∨ u=2 := by omega
  rcases cases with rfl|rfl|rfl
  · have : v=1 ∨ v=2 := by omega
    rcases this with rfl|rfl
    · exact right
    · exact outer
  · have : v=0 ∨ v=2 := by omega
    rcases this with rfl|rfl
    · exact middle
    · exact reflected hi hj middle
  · have : v=0 ∨ v=1 := by omega
    rcases this with rfl|rfl
    · exact reflected hi hj outer
    · exact reflected hi hj right

theorem upper_if (done : Finish) {u v : Nat} (hu : u<3) (hv : v<3) (ne : u≠v)
    {s : List Nat} (d : Dense u v s) : s.length≤95 := by
  have n := pairs_if done hu hv ne s d
  have hi : u<5 := by omega
  have hj : v<5 := by omega
  by_cases big : 21≤column s v
  · exact Sextant.upper hi hj ne ⟨d.1,big,d.2.2⟩
  have mass := Third.mass s
  have cap0 := cap allSlices s d.1 0
  have cap1 := cap allSlices s d.1 1
  have cap2 := cap allSlices s d.1 2
  have cap3 := cap allSlices s d.1 3
  have cap4 := cap allSlices s d.1 4
  have x : u=0 ∨ u=1 ∨ u=2 := by omega
  have y : v=0 ∨ v=1 ∨ v=2 := by omega
  rcases x with rfl|rfl|rfl <;> rcases y with rfl|rfl|rfl <;> omega

theorem two_if (done : Finish) {u v : Nat} (hu : u<3) (hv : v<3) (ne : u≠v)
    {s : List Nat} (g : Good s) (n : 96≤s.length)
    (fixed : ∀ z, z<5 → z≠u → z≠v → column s z=23) : column s u≤19 ∧ column s v≤19 := by
  constructor
  · by_cases h : 20≤column s u
    · have := upper_if done hv hu (Ne.symm ne) (s:=s) ⟨g,h,fun z hi a b => fixed z hi b a⟩
      omega
    omega
  · by_cases h : 20≤column s v
    · have := upper_if done hu hv ne (s:=s) ⟨g,h,fixed⟩
      omega
    omega

#print axioms project
#print axioms reflected
#print axioms pairs_if
#print axioms upper_if
#print axioms two_if
end Eleven
