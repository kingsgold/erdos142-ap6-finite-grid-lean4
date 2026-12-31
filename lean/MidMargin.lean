import MidRoute

namespace Middle
open Columns Saturation PairCut
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

/-- An actual set, with partner v and all columns outside {1,v} full. -/
def Dense (v : Nat) (s : List Nat) := Good s ∧ 22≤column s v ∧
  ∀ z, z<5 → z≠1 → z≠v → column s z=23

def Outside (s : List Nat) := column s 0 + column s 2 + column s 3 + column s 4

def At (v : Nat) := ∀ s, Dense v s → column s 1 ≤ 3 ∧ s.length ≤ 94

theorem frame {v : Nat} {s : List Nat} (d : Dense v s) : Frame v s := by
  intro c hi ne nv
  obtain ⟨m,mem,rep⟩ := hot_columns s d.1 c (d.2.2 c hi ne nv)
  refine ⟨m,mem,?_⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  have b := List.mem_filter.mp hy
  exact (rep y (List.mem_range.mp b.1)).mp b.2

/-- At 92 outside points the separate four-saturated-column bound is essential. -/
theorem outer {s : List Nat} (g : Good s) (u : column s 1 ≤ 3) : s.length ≤ 94 := by
  have h0 := cap allSlices s g 0
  have h2 := cap allSlices s g 2
  have h3 := cap allSlices s g 3
  have h4 := cap allSlices s g 4
  have eq := Third.mass s
  by_cases ample : 92≤Outside s
  · unfold Outside at ample
    have high : Four.full s 1 := by
      intro z hi ne
      have : z=0 ∨ z=2 ∨ z=3 ∨ z=4 := by omega
      rcases this with rfl|rfl|rfl|rfl <;> omega
    exact Four.upper g (by decide) high
  · unfold Outside at ample
    omega

theorem project {v : Nat} (cut : Limit v 3) : At v := by
  intro s d
  have g := d.1
  have nd (z) : (openCol s z).Nodup := List.filter_sublist.nodup g.1
  have u : column s 1 ≤ 3 := cut g.2.2 (frame d) (Zero.subCol s 1) (Zero.subCol s v)
    (nd 1) (nd v) (Zero.localCol g 1) (Zero.localCol g v) d.2.1
  exact ⟨u,outer g u⟩

private theorem reverse {v : Nat} (hv : v<5) : mc (mc v)=v := by
  have : v=0 ∨ v=1 ∨ v=2 ∨ v=3 ∨ v=4 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl <;> decide

theorem reflected {v : Nat} (hv : v<5) (cut : At v) : At (mc v) := by
  intro s d
  have g := d.1
  have flip (z : Nat) (hz : z<5) : column (s.map mirror) z = column s (mc z) := by
    have h := reflect_col g.2.1 (mc z) (Nat.mod_lt _ (by decide))
    rw [reverse hz] at h
    exact h
  have alt : Dense v (s.map mirror) := by
    refine ⟨reflect_good g,?_,?_⟩
    · rw [flip v hv]; exact d.2.1
    intro z hz ne nv
    rw [flip z hz]
    apply d.2.2 _ (Nat.mod_lt _ (by decide))
    · intro eq
      exact ne ((reverse hz).symm.trans (congrArg mc eq))
    · intro eq
      exact nv ((reverse hz).symm.trans ((congrArg mc eq).trans (reverse hv)))
  obtain ⟨u,n⟩ := cut _ alt
  rw [flip 1 (by decide)] at u
  rw [List.length_map] at n
  exact ⟨u,n⟩

theorem partners_if (left : Limit 0 3) (right : Limit 3 3) {v : Nat} (hv : v<5) (ne : v≠1) : At v := by
  have : v=0 ∨ v=2 ∨ v=3 ∨ v=4 := by omega
  rcases this with rfl|rfl|rfl|rfl
  · exact project left
  · exact reflected (by decide) (project left)
  · exact project right
  · exact reflected (by decide) (project right)

theorem partition {s : List Nat} (g : Good s) (n : 91≤Outside s) :
    Dense 0 s ∨ Dense 2 s ∨ Dense 3 s ∨ Dense 4 s := by
  have h0 := cap allSlices s g 0
  have h2 := cap allSlices s g 2
  have h3 := cap allSlices s g 3
  have h4 := cap allSlices s g 4
  unfold Outside at n
  by_cases a : column s 0=23
  · by_cases b : column s 2=23
    · by_cases c : column s 3=23
      · refine .inr (.inr (.inr ⟨g,by omega,?_⟩))
        intro z hi ne nv
        have : z=0 ∨ z=2 ∨ z=3 := by omega
        rcases this with rfl|rfl|rfl <;> assumption
      · refine .inr (.inr (.inl ⟨g,by omega,?_⟩))
        intro z hi ne nv
        have : z=0 ∨ z=2 ∨ z=4 := by omega
        rcases this with rfl|rfl|rfl <;> omega
    · refine .inr (.inl ⟨g,by omega,?_⟩)
      intro z hi ne nv
      have : z=0 ∨ z=3 ∨ z=4 := by omega
      rcases this with rfl|rfl|rfl <;> omega
  · refine .inl ⟨g,by omega,?_⟩
    intro z hi ne nv
    have : z=2 ∨ z=3 ∨ z=4 := by omega
    rcases this with rfl|rfl|rfl <;> omega

theorem floor_if (left : Limit 0 3) (right : Limit 3 3) {s : List Nat} (g : Good s)
    (n : 95≤s.length) : s.length ≤ column s 1 + 90 := by
  by_cases big : 91≤Outside s
  · have small : s.length≤94 := by
      rcases partition g big with d|d|d|d <;>
        exact (partners_if left right (by decide) (by decide) s d).2
    omega
  · unfold Outside at big
    have := Third.mass s
    omega

#print axioms frame
#print axioms outer
#print axioms project
#print axioms reflected
#print axioms partners_if
#print axioms partition
#print axioms floor_if
end Middle
