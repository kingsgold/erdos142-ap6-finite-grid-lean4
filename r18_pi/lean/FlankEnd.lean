import FlankLayer
import Flank3End
import Flank4End
import Flank13End
import Flank3Examples
import Flank4Examples
import Flank13Examples

namespace Flank
open Columns Saturation
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

theorem complete : Finish := by
  intro q hq l U V f fx su sv du dv lu lv n
  rcases hq with rfl|rfl|rfl
  · exact V3.bound f fx su sv du dv lu lv n
  · exact V4.bound f fx su sv du dv lu lv n
  · exact V13.bound f fx su sv du dv lu lv n

theorem reduce (rem : Rest) : Eleven.Rest := back complete rem

theorem remaining (rem : Rest) : ResidualCheck := Eleven.remaining (reduce rem)

theorem long_first : LongFirst := exclude_if complete

theorem pairs {u v : Nat} (hu : u<3) (hv : v<5) (ne : u≠v) : Eleven.At u v :=
  pairs_if complete hu hv ne

theorem upper {u v : Nat} (hu : u<3) (hv : v<5) (ne : u≠v)
    {s : List Nat} (d : Eleven.Dense u v s) : s.length≤95 := upper_if complete hu hv ne d

theorem interval {u v : Nat} (hu : u<3) (hv : v<5) (ne : u≠v)
    {s : List Nat} (g : Good s) (n : 96≤s.length)
    (fixed : ∀ z, z<5 → z≠u → z≠v → column s z=23) :
    s.length ≤ column s u+88 ∧ column s u ≤ 20 ∧
    s.length ≤ column s v+89 ∧ column s v ≤ 19 := floor_if complete hu hv ne g n fixed

theorem all_long {s : List Nat} (g : Good s) (n : 96≤s.length) (t : Three s)
    (r : Nat) (hr : r<3) : s.length ≤ column s r+88 := all_long_if complete g n t r hr

theorem attains {u : Nat} (hu : u=0 ∨ u=1) : Eleven.Attained u 3 := by
  rcases hu with rfl|rfl
  · obtain ⟨s,⟨g,h,fix⟩,n⟩ := (Decade.sharp (v:=3) (by decide)).2
    exact ⟨s,⟨g,by omega,fix⟩,n⟩
  · exact ⟨V13.sample0,V13.good0.1,V13.good0.2.1⟩

theorem lower4 : ∃ s, Eleven.Dense 0 4 s ∧ s.length=94 ∧ column s 4=20 :=
  ⟨V4.sample0,V4.good0.1,V4.good0.2.1,V4.good0.2.2.1⟩

theorem sharp3 {u : Nat} (hu : u=0 ∨ u=1) :
    (∀ s, Eleven.Dense u 3 s → s.length≤95) ∧ Eleven.Attained u 3 :=
  ⟨fun _ d => upper (by omega) (by decide) (by omega) d,attains hu⟩

#print axioms complete
#print axioms reduce
#print axioms remaining
#print axioms long_first
#print axioms pairs
#print axioms upper
#print axioms interval
#print axioms all_long
#print axioms attains
#print axioms lower4
#print axioms sharp3
end Flank
