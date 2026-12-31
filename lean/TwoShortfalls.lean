import WholeSix

namespace Sextant
open Columns Saturation
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096

/-- Equality in the r14 floor forces two shortfalls of one, never one of two. -/
theorem split_if (done : Finish) {s : List Nat} (g : Good s) (n : 96≤s.length)
    {a b c d u : Nat} (perm : [a,b,c,d,u].Perm [0,1,2,3,4]) (thin : column s u+90=s.length) :
    Decade.Split (column s a) (column s b) (column s c) (column s d) := by
  have eq := Trays.permuted perm s
  have total : column s a + column s b + column s c + column s d = 90 := by omega
  have ca := cap allSlices s g a
  have cb := cap allSlices s g b
  have cc := cap allSlices s g c
  have cd := cap allSlices s g d
  have range (z) (m : z ∈ [a,b,c,d,u]) : z<5 := by
    have := perm.mem_iff.mp m
    simp at this
    omega
  have hu := range u (by simp)
  have deny (v) (m : v ∈ [a,b,c,d]) (short : column s v=21) : False := by
    have hv := range v (by simp at m; simp; omega)
    have ne : u≠v := by
      intro e
      subst v
      have nd : [a,b,c,d,u].Nodup := perm.nodup_iff.mpr (by decide)
      simp at nd m
      omega
    have h : Dense u v s := by
      refine ⟨g,Nat.le_of_eq short.symm,?_⟩
      intro z hz nu nv
      have pos := perm.mem_iff.mpr (show z∈[0,1,2,3,4] by simp; omega)
      simp [nu] at pos
      simp at m
      rcases m with rfl|rfl|rfl|rfl <;> rcases pos with rfl|rfl|rfl|rfl <;> omega
    have := upper_if done hu hv ne h
    omega
  have ha : column s a ≠ 21 := deny a (by simp)
  have hb : column s b ≠ 21 := deny b (by simp)
  have hc : column s c ≠ 21 := deny c (by simp)
  have hd : column s d ≠ 21 := deny d (by simp)
  exact ⟨total,by omega,by omega,by omega,by omega⟩

#print axioms split_if
end Sextant
