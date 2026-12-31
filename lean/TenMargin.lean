import TenRoute

namespace Decade
open Columns Saturation PairCut
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096

def Dense (v : Nat) (s : List Nat) := Good s ∧ 21≤column s v ∧
  ∀ z, z<5 → z≠sparse v → z≠v → column s z=23

theorem frame {v : Nat} {s : List Nat} (d : Dense v s) : Frame v s := by
  intro c hi ne nv
  obtain ⟨m,mem,rep⟩ := hot_columns s d.1 c (d.2.2 c hi ne nv)
  refine ⟨m,mem,?_⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  have b := List.mem_filter.mp hy
  exact (rep y (List.mem_range.mp b.1)).mp b.2

theorem project {v : Nat} (cut : Limit v) {s : List Nat} (d : Dense v s) : column s (sparse v) ≤ 5 := by
  have g := d.1
  have nd (z) : (openCol s z).Nodup := List.filter_sublist.nodup g.1
  exact cut g.2.2 (frame d) (Zero.subCol s (sparse v)) (Zero.subCol s v)
    (nd (sparse v)) (nd v) (Zero.localCol g (sparse v)) (Zero.localCol g v) d.2.1

/-- Above the 21 layer use the original three-site and four-column estimates. -/
theorem higher {v : Nat} (hv : Valid v) {s : List Nat} (d : Dense v s)
    (hi : 22≤column s v) : s.length≤94 := by
  rcases hv with rfl|rfl|rfl
  · exact (Middle.partners (v:=0) (by decide) (by decide) s ⟨d.1,hi,d.2.2⟩).2
  · exact Third.sharp.1 s ⟨d.1,d.2.2 1 (by decide) (by decide) (by decide),
      d.2.2 2 (by decide) (by decide) (by decide),d.2.2 4 (by decide) (by decide) (by decide),hi⟩
  · exact Short.sharp.1 s ⟨d.1,d.2.2 1 (by decide) (by decide) (by decide),
      d.2.2 2 (by decide) (by decide) (by decide),d.2.2 3 (by decide) (by decide) (by decide),hi⟩

theorem upper {v : Nat} (cut : Limit v) {s : List Nat} (d : Dense v s) : s.length≤95 := by
  have u := project cut d
  by_cases n : 96≤s.length
  · have := Trays.six_each d.1 n (sparse v) (by unfold sparse; split <;> decide)
    omega
  omega

theorem equality {v : Nat} (hv : Valid v) {s : List Nat} (d : Dense v s) (n : s.length=95) :
    column s v=21 ∧ column s (sparse v)=5 := by
  have a := d.2.1
  have b : ¬22≤column s v := fun h => by have := higher hv d h; omega
  have y : column s v=21 := by omega
  have mass := Third.mass s
  refine ⟨y,?_⟩
  rcases hv with rfl|rfl|rfl
  · have t := d.2.2 2 (by decide) (by decide) (by decide)
    have x := d.2.2 3 (by decide) (by decide) (by decide)
    have z := d.2.2 4 (by decide) (by decide) (by decide)
    change column s 1=5
    omega
  · have t := d.2.2 1 (by decide) (by decide) (by decide)
    have x := d.2.2 2 (by decide) (by decide) (by decide)
    have z := d.2.2 4 (by decide) (by decide) (by decide)
    change column s 0=5
    omega
  · have t := d.2.2 1 (by decide) (by decide) (by decide)
    have x := d.2.2 2 (by decide) (by decide) (by decide)
    have z := d.2.2 3 (by decide) (by decide) (by decide)
    change column s 0=5
    omega

theorem zero_if (done : Finish) {l U V : List Nat} {v : Nat} (lo : 1≤v) (hi : v<5)
    (f : Free l) (fx : Rim.Fixed l v) (su : U ⊆ l) (sv : V ⊆ l)
    (du : U.Nodup) (dv : V.Nodup) (lu : Loc U 0) (lv : Loc V v) (n : 21≤V.length) :
    U.length≤5 := by
  have : v=1 ∨ v=2 ∨ v=3 ∨ v=4 := by omega
  rcases this with rfl|rfl|rfl|rfl
  · exact Strip.five_sites f fx su sv du dv lu lv n
  · exact Zero.five_sites f fx su sv du dv lu lv n
  · exact done 3 (by unfold Valid; decide) f (fun z zh ne nv => fx z (by change z≠0 at ne; omega) zh nv) su sv du dv lu lv n
  · exact done 4 (by unfold Valid; decide) f (fun z zh ne nv => fx z (by change z≠0 at ne; omega) zh nv) su sv du dv lu lv n

#print axioms frame
#print axioms project
#print axioms higher
#print axioms upper
#print axioms equality
#print axioms zero_if
end Decade
