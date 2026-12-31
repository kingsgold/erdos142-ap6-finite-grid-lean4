import LongMargin
import LongReal
namespace Eleven
open Columns Saturation PairCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

/-- Long pairs at the 7/20 threshold, even before reducing by orientation or order. -/
def LongFree : Prop := ∀ a b c u v, [a,b,c,u,v].Perm [0,1,2,3,4] →
  u<3 → v<3 → ∀ A∈allowed a, ∀ B∈allowed b, ∀ C∈allowed c,
  ∀ U V : List Nat, U.Nodup → V.Nodup → 7≤U.length → 20≤V.length →
  Loc U u → Loc V v → ¬ Free (sites a A ++ sites b B ++ sites c C ++ U ++ V)

theorem exclude_if (done : Finish) : LongFree := by
  intro a b c u v perm smallU smallV ma ha mb hb mc hc U V du dv su sv lu lv f
  let l := sites a ma ++ sites b mb ++ sites c mc ++ U ++ V
  have hi (z) (m : z ∈ [a,b,c,u,v]) : z<5 := by
    have := perm.mem_iff.mp m
    simp at this
    omega
  obtain ⟨s,g,fixed,lower⟩ := realize (l:=l) f
  have x := fixed a (hi a (by simp)) ma ha (by intro i h; simp [l,h])
  have y := fixed b (hi b (by simp)) mb hb (by intro i h; simp [l,h])
  have z := fixed c (hi c (by simp)) mc hc (by intro i h; simp [l,h])
  have hu' := lower u (hi u (by simp)) U du lu (by intro i h; simp [l,h])
  have hv' := lower v (hi v (by simp)) V dv lv (by intro i h; simp [l,h])
  have nd : [a,b,c,u,v].Nodup := perm.nodup_iff.mpr (by decide)
  have ne : u≠v := fun e => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp
    (List.nodup_cons.mp nd).2).2).2).1 (by simp [e])
  have d : Dense u v s := by
    refine ⟨g, Nat.le_trans sv hv',?_⟩
    intro r hr nu nv
    have pos := perm.mem_iff.mpr (show r∈[0,1,2,3,4] by simp; omega)
    refine Nat.le_antisymm (cap allSlices _ g r) ?_
    simp [nu,nv] at pos
    rcases pos with rfl|rfl|rfl <;> assumption
  have len := pairs_if done smallU smallV ne _ d
  exact Nat.not_succ_le_self 6 (Nat.le_trans su (Nat.le_trans hu' len))

/-- In a challenger with both short columns and one long column full,
    both other long columns have at least N-88 sites and at most 19. -/
theorem interval_if (done : Finish) {s : List Nat} (g : Good s) (n : 96≤s.length)
    {u v : Nat} (hu : u<3) (hv : v<3) (ne : u≠v)
    (fixed : ∀ z, z<5 → z≠u → z≠v → column s z=23) :
    s.length ≤ column s u+88 ∧ column s u ≤ 19 ∧
    s.length ≤ column s v+88 ∧ column s v ≤ 19 := by
  obtain ⟨a,b⟩ := two_if done hu hv ne g n fixed
  have room : s.length ≤ column s u + column s v + 69 := by
    have mass := Third.mass s
    have cap0 := cap allSlices s g 0
    have cap1 := cap allSlices s g 1
    have cap2 := cap allSlices s g 2
    have cap3 := cap allSlices s g 3
    have cap4 := cap allSlices s g 4
    have x : u=0 ∨ u=1 ∨ u=2 := by omega
    have y : v=0 ∨ v=1 ∨ v=2 := by omega
    rcases x with rfl|rfl|rfl <;> rcases y with rfl|rfl|rfl <;> omega
  exact ⟨by omega,a,by omega,b⟩

#print axioms exclude_if
#print axioms interval_if
end Eleven
