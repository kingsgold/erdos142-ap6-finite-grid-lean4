import AllPairs
namespace Sextant
open Columns Saturation PairCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

/- A residual list need not itself be good. Clip it to the interval and
   forget repetitions, preserving the flexible lists and every fixed mask. -/
private def actual (l : List Nat) := (List.range 149).filter (fun x => decide (0 < x ∧ x ∈ l))

private theorem mem {x : Nat} {l : List Nat} : x ∈ actual l ↔ x<149 ∧ 0<x ∧ x∈l := by
  simp [actual]

private theorem good {l : List Nat} (f : Free l) : Good (actual l) := by
  have sub : actual l ⊆ l := fun _ h => (mem.mp h).2.2
  refine ⟨List.filter_sublist.nodup List.nodup_range,?_,?_⟩
  · intro x hx
    have := mem.mp hx
    omega
  intro a d hd h0 h1 h2 h3 h4 h5
  exact f a d hd (sub h0) (sub h1) (sub h2) (sub h3) (sub h4) (sub h5)

private theorem lower {r : Nat} {l w : List Nat} (hr : r<5) (nd : w.Nodup)
    (loc : Loc w r) (sub : w ⊆ l) : w.length ≤ column (actual l) r := by
  apply nd.length_le_of_subset (l₂ := openCol (actual l) r)
  intro x hx
  have ml := sub hx
  obtain ⟨m,lim⟩ := loc x hx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
  rw [openCol,List.mem_filter,mem,beq_iff_eq]
  unfold point at *
  exact ⟨⟨by omega,by omega,ml⟩,by omega⟩

private theorem mask {c m : Nat} (hi : c<5) (ma : m∈allowed c) :
    (sites c m).length=23 ∧ (sites c m).Nodup ∧ Loc (sites c m) c := by
  have check : (List.range 5).all (fun z => (allowed z).all (fun b =>
      (sites z b).length == 23 && decide (sites z b).Nodup && (sites z b).all (· ≤ 148))) = true := by
    decide +kernel
  have cert := List.all_eq_true.mp (List.all_eq_true.mp check c (List.mem_range.mpr hi)) m ma
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true] at cert
  refine ⟨cert.1.1,cert.1.2,?_⟩
  intro x hx
  refine ⟨?_,cert.2 x hx⟩
  obtain ⟨i,h,rfl⟩ := List.mem_map.mp hx
  exact List.mem_map.mpr ⟨i,(List.mem_filter.mp h).1,rfl⟩

/-- The entire six-point layer, even before reducing by orientation or order. -/
def SixFree : Prop := ∀ a b c u v, [a,b,c,u,v].Perm [0,1,2,3,4] →
  ∀ A∈allowed a, ∀ B∈allowed b, ∀ C∈allowed c,
  ∀ U V : List Nat, U.Nodup → V.Nodup → U.length=6 → V.length=21 →
  Loc U u → Loc V v → ¬ Free (sites a A ++ sites b B ++ sites c C ++ U ++ V)

theorem exclude_if (done : Finish) : SixFree := by
  intro a b c u v perm ma ha mb hb mc hc U V du dv su sv lu lv f
  let l := sites a ma ++ sites b mb ++ sites c mc ++ U ++ V
  have hi (z) (m : z ∈ [a,b,c,u,v]) : z<5 := by
    have := perm.mem_iff.mp m
    simp at this
    omega
  have fixed (z m : Nat) (mem : z ∈ [a,b,c,u,v]) (hm : m ∈ allowed z)
      (sub : sites z m ⊆ l) : 23≤column (actual l) z := by
    obtain ⟨len,nd,loc⟩ := mask (hi _ mem) hm
    have := lower (hi _ mem) nd loc sub
    rw [len] at this
    exact this
  have x := fixed a ma (by simp) ha (by intro i h; simp [l,h])
  have y := fixed b mb (by simp) hb (by intro i h; simp [l,h])
  have z := fixed c mc (by simp) hc (by intro i h; simp [l,h])
  have hu := hi u (by simp)
  have hu' := lower (l:=l) hu du lu (by intro i h; simp [l,h])
  have hv' := lower (l:=l) (hi v (by simp)) dv lv (by intro i h; simp [l,h])
  have g : Good (actual l) := good f
  have hv := hi v (by simp)
  have nd : [a,b,c,u,v].Nodup := perm.nodup_iff.mpr (by decide)
  have ne : u≠v := fun e => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp
    (List.nodup_cons.mp nd).2).2).2).1 (by simp [e])
  have d : Dense u v (actual l) := by
    refine ⟨g, Nat.le_trans (Nat.le_of_eq sv.symm) hv',?_⟩
    intro r hr nu nv
    have pos := perm.mem_iff.mpr (show r∈[0,1,2,3,4] by simp; omega)
    refine Nat.le_antisymm (cap allSlices _ g r) ?_
    simp [nu,nv] at pos
    rcases pos with rfl|rfl|rfl <;> assumption
  have := pairs_if done hu hv ne _ d
  omega

#print axioms exclude_if
end Sextant
