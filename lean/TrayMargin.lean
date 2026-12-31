import TrayRoute

namespace Trays
open Columns Saturation PairCut
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

/-- An actual set, with partner v and all columns outside {3,v} full. -/
def Dense (v : Nat) (s : List Nat) := Good s ∧ 22≤column s v ∧
  ∀ z, z<5 → z≠3 → z≠v → column s z=23

def Outside (s : List Nat) := column s 0 + column s 1 + column s 2 + column s 4

def At (v : Nat) := ∀ s, Dense v s → column s 3 ≤ 4 ∧ s.length ≤ 95

theorem frame {v : Nat} {s : List Nat} (d : Dense v s) : Frame v s := by
  intro c hi ne nv
  obtain ⟨m,mem,rep⟩ := hot_columns s d.1 c (d.2.2 c hi ne nv)
  refine ⟨m,mem,?_⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  have b := List.mem_filter.mp hy
  exact (rep y (List.mem_range.mp b.1)).mp b.2

/-- At 92 outside points the separate four-saturated-column bound is essential. -/
theorem outer {s : List Nat} (g : Good s) (u : column s 3 ≤ 4) : s.length ≤ 95 := by
  have h0 := cap allSlices s g 0
  have h2 := cap allSlices s g 2
  have h1 := cap allSlices s g 1
  have h4 := cap allSlices s g 4
  have eq := Third.mass s
  by_cases ample : 92≤Outside s
  · unfold Outside at ample
    have high : Four.full s 3 := by
      intro z hi ne
      have : z=0 ∨ z=1 ∨ z=2 ∨ z=4 := by omega
      rcases this with rfl|rfl|rfl|rfl <;> omega
    exact Nat.le_trans (Four.upper g (by decide) high) (by decide)
  · unfold Outside at ample
    omega

theorem project {v : Nat} (cut : Limit v) : At v := by
  intro s d
  have g := d.1
  have nd (z) : (openCol s z).Nodup := List.filter_sublist.nodup g.1
  have u : column s 3 ≤ 4 := cut g.2.2 (frame d) (Zero.subCol s 3) (Zero.subCol s v)
    (nd 3) (nd v) (Zero.localCol g 3) (Zero.localCol g v) d.2.1
  exact ⟨u,outer g u⟩

theorem partition {s : List Nat} (g : Good s) (n : 91≤Outside s) :
    Dense 0 s ∨ Dense 2 s ∨ Dense 1 s ∨ Dense 4 s := by
  have h0 := cap allSlices s g 0
  have h2 := cap allSlices s g 2
  have h1 := cap allSlices s g 1
  have h4 := cap allSlices s g 4
  unfold Outside at n
  by_cases a : column s 0=23
  · by_cases b : column s 2=23
    · by_cases c : column s 1=23
      · refine .inr (.inr (.inr ⟨g,by omega,?_⟩))
        intro z hi ne nv
        have : z=0 ∨ z=2 ∨ z=1 := by omega
        rcases this with rfl|rfl|rfl <;> assumption
      · refine .inr (.inr (.inl ⟨g,by omega,?_⟩))
        intro z hi ne nv
        have : z=0 ∨ z=2 ∨ z=4 := by omega
        rcases this with rfl|rfl|rfl <;> omega
    · refine .inr (.inl ⟨g,by omega,?_⟩)
      intro z hi ne nv
      have : z=0 ∨ z=1 ∨ z=4 := by omega
      rcases this with rfl|rfl|rfl <;> omega
  · refine .inl ⟨g,by omega,?_⟩
    intro z hi ne nv
    have : z=2 ∨ z=1 ∨ z=4 := by omega
    rcases this with rfl|rfl|rfl <;> omega

theorem floor_if (done : Finish) {s : List Nat} (g : Good s)
    (n : 96≤s.length) : s.length ≤ column s 3 + 90 := by
  by_cases big : 91≤Outside s
  · have small : s.length≤95 := by
      rcases partition g big with d|d|d|d <;>
        exact (project (done _ (by unfold Valid; decide)) s d).2
    omega
  · unfold Outside at big
    have := Third.mass s
    omega

theorem all_if (done : Finish) {s : List Nat} (g : Good s) (n : 96≤s.length) :
    ∀ c, c<5 → s.length ≤ column s c + 90 := by
  intro c hi
  by_cases long : c<3
  · exact Middle.long_floors g n c long
  have : c=3 ∨ c=4 := by omega
  rcases this with rfl|rfl
  · exact floor_if done g n
  have h := floor_if done (reflect_good g) (by simpa using n)
  have col : column (s.map mirror) 3=column s 4 := reflect_col g.2.1 4 (by decide)
  rw [List.length_map,col] at h
  exact h

def Thin (s : List Nat) := Good s ∧ ∃ c, c<5 ∧ column s c≤5

theorem sharp_if (done : Finish) :
    (∀ s, Thin s → s.length≤95) ∧ (∃ s, Thin s ∧ s.length=95) := by
  constructor
  · rintro s ⟨g,c,hi,t⟩
    by_cases n : 96≤s.length
    · have := all_if done g n c hi
      omega
    omega
  · exact ⟨historical,⟨historical_lower.1,0,by decide,by decide⟩,historical_lower.2.1⟩

#print axioms frame
#print axioms outer
#print axioms project
#print axioms partition
#print axioms floor_if
#print axioms all_if
#print axioms sharp_if
end Trays
