import TwoShortfalls
import Sxt3End
import Sxt0End
import Sxt1End
import Sxt2End
import Sxt4End
import Sxt3Examples
import Sxt0Examples
import Sxt1Examples
import Sxt2Examples
import Sxt4Examples

namespace Sextant
open Columns Saturation
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

theorem complete : Finish := by
  intro v hv l U V f fx su sv du dv lu lv n
  have : v=0 ∨ v=1 ∨ v=2 ∨ v=3 ∨ v=4 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl
  · exact V0.bound f fx su sv du dv lu lv n
  · exact V1.bound f fx su sv du dv lu lv n
  · exact V2.bound f fx su sv du dv lu lv n
  · exact V3.bound f fx su sv du dv lu lv n
  · exact V4.bound f fx su sv du dv lu lv n

theorem reduce (rem : Rest) : Decade.Rest := back complete rem

theorem remaining (rem : Rest) : ResidualCheck := Decade.remaining (reduce rem)

theorem pairs {u v : Nat} (hu : u<5) (hv : v<5) (ne : u≠v) : At u v :=
  pairs_if complete hu hv ne

theorem upper {u v : Nat} (hu : u<5) (hv : v<5) (ne : u≠v)
    {s : List Nat} (d : Dense u v s) : s.length≤95 := upper_if complete hu hv ne d

theorem sharp13 : (∀ s, Dense 1 3 s → s.length≤95) ∧ (∃ s, Dense 1 3 s ∧ s.length=95) :=
  ⟨fun _ d => upper (by decide) (by decide) (by decide) d, V3.sample0,V3.good0.1,V3.good0.2.1⟩

theorem short94 {v : Nat} (hv : v<5) (ne : v≠3) : ∃ s, Dense 3 v s ∧ s.length=94 := by
  have : v=0 ∨ v=1 ∨ v=2 ∨ v=4 := by omega
  rcases this with rfl|rfl|rfl|rfl
  · exact ⟨V0.sample0,V0.good0.1,V0.good0.2.1⟩
  · exact ⟨V1.sample0,V1.good0.1,V1.good0.2.1⟩
  · exact ⟨V2.sample0,V2.good0.1,V2.good0.2.1⟩
  · exact ⟨V4.sample0,V4.good0.1,V4.good0.2.1⟩

theorem six : SixFree := exclude_if complete

theorem shortfalls {s : List Nat} (g : Good s) (n : 96≤s.length)
    {a b c d u : Nat} (perm : [a,b,c,d,u].Perm [0,1,2,3,4]) (thin : column s u+90=s.length) :
    Decade.Split (column s a) (column s b) (column s c) (column s d) :=
  split_if complete g n perm thin

theorem both_small {s : List Nat} (g : Good s) (n : 96≤s.length)
    {u v : Nat} (hu : u<5) (hv : v<5) (ne : u≠v)
    (fixed : ∀ z, z<5 → z≠u → z≠v → column s z=23) : column s u≤20 ∧ column s v≤20 := by
  constructor
  · by_cases h : 21≤column s u
    · have := upper hv hu (Ne.symm ne) (s:=s) ⟨g,h,fun z hi a b => fixed z hi b a⟩
      omega
    omega
  · by_cases h : 21≤column s v
    · have := upper hu hv ne (s:=s) ⟨g,h,fixed⟩
      omega
    omega

#print axioms complete
#print axioms reduce
#print axioms remaining
#print axioms pairs
#print axioms upper
#print axioms sharp13
#print axioms short94
#print axioms six
#print axioms shortfalls
#print axioms both_small
end Sextant
