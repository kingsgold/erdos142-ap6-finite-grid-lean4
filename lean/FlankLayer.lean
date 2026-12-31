import FlankMargin
namespace Flank
open Columns Saturation PairCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

/-- Long U, arbitrary V at the 7/20 threshold, even before reducing by orientation or order. -/
def LongFirst : Prop := ∀ a b c u v, [a,b,c,u,v].Perm [0,1,2,3,4] →
  u<3 → v<5 → ∀ A∈allowed a, ∀ B∈allowed b, ∀ C∈allowed c,
  ∀ U V : List Nat, U.Nodup → V.Nodup → 7≤U.length → 20≤V.length →
  Loc U u → Loc V v → ¬ Free (sites a A ++ sites b B ++ sites c C ++ U ++ V)

theorem exclude_if (done : Finish) : LongFirst := by
  intro a b c u v perm smallU smallV ma ha mb hb mc hc U V du dv su sv lu lv f
  let l := sites a ma ++ sites b mb ++ sites c mc ++ U ++ V
  have hi (z) (m : z ∈ [a,b,c,u,v]) : z<5 := by
    have := perm.mem_iff.mp m
    simp at this
    omega
  obtain ⟨s,g,fixed,lower⟩ := Eleven.realize (l:=l) f
  have x := fixed a (hi a (by simp)) ma ha (by intro i h; simp [l,h])
  have y := fixed b (hi b (by simp)) mb hb (by intro i h; simp [l,h])
  have z := fixed c (hi c (by simp)) mc hc (by intro i h; simp [l,h])
  have hu' := lower u (hi u (by simp)) U du lu (by intro i h; simp [l,h])
  have hv' := lower v (hi v (by simp)) V dv lv (by intro i h; simp [l,h])
  have nd : [a,b,c,u,v].Nodup := perm.nodup_iff.mpr (by decide)
  have ne : u≠v := fun e => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp
    (List.nodup_cons.mp nd).2).2).2).1 (by simp [e])
  have d : Eleven.Dense u v s := by
    refine ⟨g, Nat.le_trans sv hv',?_⟩
    intro r hr nu nv
    have pos := perm.mem_iff.mpr (show r∈[0,1,2,3,4] by simp; omega)
    refine Nat.le_antisymm (cap allSlices _ g r) ?_
    simp [nu,nv] at pos
    rcases pos with rfl|rfl|rfl <;> assumption
  have len := pairs_if done smallU smallV ne _ d
  exact Nat.not_succ_le_self 6 (Nat.le_trans su (Nat.le_trans hu' len))

/-- Three saturated columns, with their order and the remaining pair arbitrary. -/
def Three (s : List Nat) : Prop := ∃ a b c u v, [a,b,c,u,v].Perm [0,1,2,3,4] ∧
    column s a=23 ∧ column s b=23 ∧ column s c=23

theorem all_long_if (done : Finish) {s : List Nat} (g : Good s) (n : 96≤s.length) (t : Three s)
    (r : Nat) (hr : r<3) : s.length ≤ column s r+88 := by
  obtain ⟨a,b,c,u,v,p,ha,hb,hc⟩ := t
  have hi (i) (m : i∈[a,b,c,u,v]) : i<5 := by
    have := p.mem_iff.mp m
    simp at this
    omega
  have hu := hi u (by simp)
  have hv := hi v (by simp)
  have nd : [a,b,c,u,v].Nodup := p.nodup_iff.mpr (by decide)
  have ne : u≠v := by
    simp only [List.nodup_cons] at nd
    exact fun e => nd.2.2.2.1 (by simp [e])
  have fixed : ∀ z, z<5 → z≠u → z≠v → column s z=23 := by
    intro z hz nu nv
    have pos := p.mem_iff.mpr (show z ∈ [0,1,2,3,4] by simp; omega)
    simp [nu,nv] at pos
    rcases pos with rfl|rfl|rfl <;> assumption
  by_cases x : r=u
  · subst r
    exact (floor_if done hr hv ne g n fixed).1
  by_cases y : r=v
  · subst r
    exact (floor_if done hr hu (Ne.symm ne) g n (fun z hz m k => fixed z hz k m)).1
  obtain ⟨lu,lv⟩ := Sextant.both_small g n hu hv ne fixed
  have total := Trays.permuted p s
  rw [fixed r (by omega) x y]
  omega

#print axioms exclude_if
#print axioms all_long_if
end Flank
