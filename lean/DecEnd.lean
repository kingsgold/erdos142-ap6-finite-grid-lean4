import TwoGaps
import Dec0End
import Dec3End
import Dec4End
import Dec0Examples
import Dec3Examples
import Dec4Examples

namespace Decade
open Columns Saturation PairCut

theorem complete : Finish := by
  intro v hv
  rcases hv with rfl|rfl|rfl
  · exact V0.bound
  · exact V3.bound
  · exact V4.bound

theorem reduce (rem : Rest) : Trays.Rest := back complete rem

theorem remaining (rem : Rest) : ResidualCheck := Trays.remaining (reduce rem)

theorem partners {v : Nat} (hv : Valid v) {s : List Nat} (d : Dense v s) :
    column s (sparse v)≤5 ∧ s.length≤95 := ⟨project (complete v hv) d,upper (complete v hv) d⟩

theorem sharp {v : Nat} (hv : v=0 ∨ v=3) :
    (∀ s, Dense v s → s.length≤95) ∧ (∃ s, Dense v s ∧ s.length=95) := by
  have ok : Valid v := hv.elim Or.inl (fun h => Or.inr (Or.inl h))
  refine ⟨fun _ h => (partners ok h).2,?_⟩
  rcases hv with rfl|rfl
  · exact ⟨V0.sample0,V0.good0.1,V0.good0.2.1⟩
  · exact ⟨V3.sample0,V3.good0.1,V3.good0.2.1⟩

theorem lower4 : ∃ s, Dense 4 s ∧ s.length=94 := ⟨V4.sample0,V4.good0.1,V4.good0.2.1⟩

theorem zero {l U V : List Nat} {v : Nat} (lo : 1≤v) (hi : v<5)
    (f : Free l) (fx : Rim.Fixed l v) (su : U ⊆ l) (sv : V ⊆ l)
    (du : U.Nodup) (dv : V.Nodup) (lu : Loc U 0) (lv : Loc V v) (n : 21≤V.length) :
    U.length≤5 := zero_if complete lo hi f fx su sv du dv lu lv n

theorem left {s : List Nat} (g : Good s) (n : 96≤s.length) (thin : column s 0+90=s.length) :
    Split (column s 1) (column s 2) (column s 3) (column s 4) := left_if complete g n thin

theorem right {s : List Nat} (g : Good s) (n : 96≤s.length) (thin : column s 2+90=s.length) :
    Split (column s 0) (column s 1) (column s 3) (column s 4) := right_if complete g n thin

#print axioms complete
#print axioms reduce
#print axioms remaining
#print axioms partners
#print axioms sharp
#print axioms lower4
#print axioms zero
#print axioms left
#print axioms right
end Decade
