import AfterFlank
import LongEnd

namespace Flank
open Columns Saturation
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

theorem project (done : Finish) {q : Nat} (hq : Valid q) : Eleven.At (sparse q) (dense q) := by
  intro s d
  have fx : Frame q s := by
    intro c hi ne nv
    obtain ⟨m,mem,rep⟩ := hot_columns s d.1 c (d.2.2 c hi ne nv)
    refine ⟨m,mem,?_⟩
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    have b := List.mem_filter.mp hy
    exact (rep y (List.mem_range.mp b.1)).mp b.2
  have nd (z) : (openCol s z).Nodup := List.filter_sublist.nodup d.1.1
  exact done q hq d.1.2.2 fx (Zero.subCol s (sparse q)) (Zero.subCol s (dense q))
    (nd (sparse q)) (nd (dense q)) (Zero.localCol d.1 _) (Zero.localCol d.1 _) d.2.1

theorem pairs_if (done : Finish) {u v : Nat} (hu : u<3) (hv : v<5) (ne : u≠v) : Eleven.At u v := by
  by_cases long : v<3
  · exact Eleven.long_pairs hu long ne
  have a : Eleven.At 0 3 := project (q:=3) done (by unfold Valid; decide)
  have b : Eleven.At 0 4 := project (q:=4) done (by unfold Valid; decide)
  have c : Eleven.At 1 3 := project (q:=13) done (by unfold Valid; decide)
  have h : u<5 := by omega
  have x : u=0 ∨ u=1 ∨ u=2 := by omega
  have y : v=3 ∨ v=4 := by omega
  rcases x with rfl|rfl|rfl <;> rcases y with rfl|rfl
  · exact a
  · exact b
  · exact c
  · exact Eleven.reflected h hv c
  · exact Eleven.reflected h hv b
  · exact Eleven.reflected h hv a

theorem upper_if (done : Finish) {u v : Nat} (hu : u<3) (hv : v<5) (ne : u≠v)
    {s : List Nat} (d : Eleven.Dense u v s) : s.length≤95 := by
  by_cases long : v<3
  · exact (Eleven.sharp hu long ne).1 _ d
  by_cases big : 21≤column s v
  · exact Sextant.upper (by omega) hv ne ⟨d.1,big,d.2.2⟩
  have thin := pairs_if done hu hv ne s d
  have mass := Third.mass s
  have cap0 := cap allSlices s d.1 0
  have cap1 := cap allSlices s d.1 1
  have cap2 := cap allSlices s d.1 2
  have cap3 := cap allSlices s d.1 3
  have cap4 := cap allSlices s d.1 4
  have x : u=0 ∨ u=1 ∨ u=2 := by omega
  have y : v=3 ∨ v=4 := by omega
  rcases x with rfl|rfl|rfl <;> rcases y with rfl|rfl <;> omega

/-- In any challenger with three full columns, a long U forces its partner
    below 20. A short partner need not force U below 20. -/
theorem floor_if (done : Finish) {u v : Nat} (hu : u<3) (hv : v<5) (ne : u≠v)
    {s : List Nat} (g : Good s) (n : 96≤s.length)
    (fixed : ∀ z, z<5 → z≠u → z≠v → column s z=23) :
    s.length ≤ column s u+88 ∧ column s u ≤ 20 ∧
    s.length ≤ column s v+89 ∧ column s v ≤ 19 := by
  by_cases long : v<3
  · obtain ⟨a,b,c,d⟩ := Eleven.interval g n hu long ne fixed
    exact ⟨a,by omega,by omega,d⟩
  have a := (Sextant.both_small g n (by omega) hv ne fixed).1
  have b : column s v ≤ 19 := by
    by_cases big : 20≤column s v
    · have := upper_if done hu hv ne (s:=s) ⟨g,big,fixed⟩
      omega
    omega
  have room : s.length ≤ column s u + column s v + 69 := by
    have mass := Third.mass s
    have cap0 := cap allSlices s g 0
    have cap1 := cap allSlices s g 1
    have cap2 := cap allSlices s g 2
    have cap3 := cap allSlices s g 3
    have cap4 := cap allSlices s g 4
    have x : u=0 ∨ u=1 ∨ u=2 := by omega
    have y : v=3 ∨ v=4 := by omega
    rcases x with rfl|rfl|rfl <;> rcases y with rfl|rfl <;> omega
  exact ⟨by omega,a,by omega,b⟩

#print axioms project
#print axioms pairs_if
#print axioms upper_if
#print axioms floor_if
end Flank
