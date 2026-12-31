import LongLayer
import Long1End
import Long2End
import Long0End
import Long1Examples
import Long2Examples
import Long0Examples

namespace Eleven
open Columns Saturation
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096

theorem complete : Finish := by
  intro v hv l U V f fx su sv du dv lu lv n
  have : v=0 ∨ v=1 ∨ v=2 := by omega
  rcases this with rfl|rfl|rfl
  · exact V0.bound f fx su sv du dv lu lv n
  · exact V1.bound f fx su sv du dv lu lv n
  · exact V2.bound f fx su sv du dv lu lv n

theorem reduce (rem : Rest) : Sextant.Rest := back complete rem

theorem remaining (rem : Rest) : ResidualCheck := Sextant.remaining (reduce rem)

theorem long_pairs {u v : Nat} (hu : u<3) (hv : v<3) (ne : u≠v) : At u v :=
  pairs_if complete hu hv ne

theorem long_layer : LongFree := exclude_if complete

theorem interval {s : List Nat} (g : Good s) (n : 96≤s.length)
    {u v : Nat} (hu : u<3) (hv : v<3) (ne : u≠v)
    (fixed : ∀ z, z<5 → z≠u → z≠v → column s z=23) :
    s.length ≤ column s u+88 ∧ column s u ≤ 19 ∧
    s.length ≤ column s v+88 ∧ column s v ≤ 19 := interval_if complete g n hu hv ne fixed

def Attained (u v : Nat) := ∃ s, Dense u v s ∧ s.length=95

private theorem opposite {u v : Nat} (hv : v<5) (h : Attained u v) : Attained (mc u) (mc v) := by
  obtain ⟨s,⟨g,sz,cols⟩,n⟩ := h
  refine ⟨s.map mirror,⟨reflect_good g,?_,?_⟩,by simpa using n⟩
  · rw [reflect_col g.2.1 v hv]; exact sz
  intro z hz nu nv
  have rev : mc (mc z)=z := by
    have e : z=0 ∨ z=1 ∨ z=2 ∨ z=3 ∨ z=4 := by omega
    rcases e with rfl|rfl|rfl|rfl|rfl <;> decide
  have eq := reflect_col g.2.1 (mc z) (Nat.mod_lt _ (by decide))
  rw [rev] at eq
  rw [eq]
  exact cols _ (Nat.mod_lt _ (by decide)) (fun e => nu (rev.symm.trans (congrArg mc e)))
    (fun e => nv (rev.symm.trans (congrArg mc e)))

theorem attains {u v : Nat} (hu : u<3) (hv : v<3) (ne : u≠v) : Attained u v := by
  have a : Attained 0 1 := by
    obtain ⟨s,⟨g,x,y,z,h⟩,n⟩ := Strip.sharp95.2
    refine ⟨s,⟨g,by omega,?_⟩,n⟩
    intro w hw e f
    have : w=2 ∨ w=3 ∨ w=4 := by omega
    rcases this with rfl|rfl|rfl <;> assumption
  have b : Attained 0 2 := ⟨V2.sample0,V2.good0.1,V2.good0.2.1⟩
  have c : Attained 1 0 := ⟨V0.sample0,V0.good0.1,V0.good0.2.1⟩
  have h : u=0 ∨ u=1 ∨ u=2 := by omega
  rcases h with rfl|rfl|rfl
  · have : v=1 ∨ v=2 := by omega
    rcases this with rfl|rfl
    · exact a
    · exact b
  · have : v=0 ∨ v=2 := by omega
    rcases this with rfl|rfl
    · exact c
    · exact opposite (u:=1) (v:=0) (by decide) c
  · have : v=0 ∨ v=1 := by omega
    rcases this with rfl|rfl
    · exact opposite (u:=0) (v:=2) (by decide) b
    · exact opposite (u:=0) (v:=1) (by decide) a

theorem sharp {u v : Nat} (hu : u<3) (hv : v<3) (ne : u≠v) :
    (∀ s, Dense u v s → s.length≤95) ∧ Attained u v :=
  ⟨fun _ d => upper_if complete hu hv ne d,attains hu hv ne⟩

#print axioms complete
#print axioms reduce
#print axioms remaining
#print axioms long_pairs
#print axioms long_layer
#print axioms interval
#print axioms attains
#print axioms sharp
end Eleven
