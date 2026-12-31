import TenMargin

namespace Decade
open Columns Saturation PairCut
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

/-- The sum and the two possible values force exactly two of each. -/
def Split (a b c d : Nat) := a+b+c+d=90 ∧
  (a=22 ∨ a=23) ∧ (b=22 ∨ b=23) ∧ (c=22 ∨ c=23) ∧ (d=22 ∨ d=23)

theorem two_each {a b c d : Nat} (h : Split a b c d) :
    [a,b,c,d].count 22=2 ∧ [a,b,c,d].count 23=2 := by
  obtain ⟨total,ha,hb,hc,hd⟩ := h
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
    rcases hc with rfl|rfl <;> rcases hd with rfl|rfl <;> first | decide | omega

private theorem other (done : Finish) {s : List Nat} (g : Good s) (n : 96≤s.length)
    {v : Nat} (lo : 1≤v) (hi : v<5) (sz : column s v=21)
    (full : ∀ c, 1≤c → c<5 → c≠v → column s c=23) : False := by
  have fx : Rim.Fixed s v := by
    intro z l h ne
    obtain ⟨m,mem,rep⟩ := hot_columns s g z (full z l h ne)
    refine ⟨m,mem,?_⟩
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    have b := List.mem_filter.mp hy
    exact (rep y (List.mem_range.mp b.1)).mp b.2
  have nd (z) : (openCol s z).Nodup := List.filter_sublist.nodup g.1
  have u : column s 0≤5 := zero_if done lo hi g.2.2 fx (Zero.subCol s 0) (Zero.subCol s v)
    (nd 0) (nd v) (Zero.localCol g 0) (Zero.localCol g v) (Nat.le_of_eq sz.symm)
  have := Trays.six_each g n 0 (by decide)
  omega

theorem left_if (done : Finish) {s : List Nat} (g : Good s) (n : 96≤s.length)
    (thin : column s 0+90=s.length) : Split (column s 1) (column s 2) (column s 3) (column s 4) := by
  have total := Third.mass s
  have a := cap allSlices s g 1
  have b := cap allSlices s g 2
  have c := cap allSlices s g 3
  have d := cap allSlices s g 4
  have tail : column s 1 + column s 2 + column s 3 + column s 4=90 := by omega
  clear total thin
  by_cases e : column s 1=21
  · refine False.elim (other (v:=1) done g n (by decide) (by decide) e ?_)
    intro z lo hi ne
    have : z=2 ∨ z=3 ∨ z=4 := by omega
    rcases this with rfl|rfl|rfl <;> omega
  by_cases f : column s 2=21
  · refine False.elim (other (v:=2) done g n (by decide) (by decide) f ?_)
    intro z lo hi ne
    have : z=1 ∨ z=3 ∨ z=4 := by omega
    rcases this with rfl|rfl|rfl <;> omega
  by_cases h : column s 3=21
  · refine False.elim (other (v:=3) done g n (by decide) (by decide) h ?_)
    intro z lo hi ne
    have : z=1 ∨ z=2 ∨ z=4 := by omega
    rcases this with rfl|rfl|rfl <;> omega
  by_cases j : column s 4=21
  · refine False.elim (other (v:=4) done g n (by decide) (by decide) j ?_)
    intro z lo hi ne
    have : z=1 ∨ z=2 ∨ z=3 := by omega
    rcases this with rfl|rfl|rfl <;> omega
  exact ⟨tail,by omega,by omega,by omega,by omega⟩

theorem right_if (done : Finish) {s : List Nat} (g : Good s) (n : 96≤s.length)
    (thin : column s 2+90=s.length) : Split (column s 0) (column s 1) (column s 3) (column s 4) := by
  have a : column (s.map mirror) 0=column s 2 := reflect_col g.2.1 2 (by decide)
  have b : column (s.map mirror) 1=column s 1 := reflect_col g.2.1 1 (by decide)
  have c : column (s.map mirror) 2=column s 0 := reflect_col g.2.1 0 (by decide)
  have d : column (s.map mirror) 3=column s 4 := reflect_col g.2.1 4 (by decide)
  have e : column (s.map mirror) 4=column s 3 := reflect_col g.2.1 3 (by decide)
  have h := left_if done (reflect_good g) (by simpa using n) (by simpa [a] using thin)
  rw [b,c,d,e] at h
  exact ⟨by have := h.1; omega,h.2.2.1,h.2.1,h.2.2.2.2,h.2.2.2.1⟩

#print axioms two_each
#print axioms left_if
#print axioms right_if
end Decade
