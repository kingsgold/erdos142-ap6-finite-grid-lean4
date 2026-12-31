import LongRoute

namespace Eleven
open Columns Saturation PairCut
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

def Rest : Prop := ∀ a b c u v, [a,b,c,u,v].Perm [0,1,2,3,4] → a<b → b<c →
  oriented u v → ∀ A ∈ allowed a, ∀ B ∈ allowed b, ∀ C ∈ allowed c,
  ∀ k, 7 ≤ k → k ≤ 13 →
  ∀ U V : List Nat, U.Nodup → V.Nodup → U.length = k → V.length = 27-k →
  Loc U u → Loc V v →
  (u=0 → (k=5 → ¬ Rim.rim v ⊆ U) ∧ (k=6 → ¬ Rim.rim6 v ⊆ U)) →
  (u=0 → v=2 → k≤6 → ¬ Two U) →
  (u=0 → v=2 → k≠5) →
  (u=0 → v=2 → k=6 → ¬ Tens.Anchored U) →
  (u=0 → v=2 → k≠6) →
  (u=0 → v=1 → k≠5) →
  (u=0 → v=1 → k≠6) →
  (u=0 → v=4 → k≠5) →
  (u=0 → v=3 → k≠5) →
  (u=1 → v=0 → k≠5) →
  (u=1 → v=3 → k≠5) →
  (u=1 → v=0 → k≠6) →
  (u=0 → v=3 → k≠6) →
  (u=0 → v=4 → k≠6) →
  (u<3 → v<3 → k≠7) →
  ¬ Free (sites a A ++ sites b B ++ sites c C ++ U ++ V)

private theorem representative {u v : Nat} (hu : u<3) (hv : v<3)
    (ne : u≠v) (side : oriented u v) : u=sparse v := by
  have a : u=0 ∨ u=1 ∨ u=2 := by omega
  have b : v=0 ∨ v=1 ∨ v=2 := by omega
  rcases a with rfl|rfl|rfl <;> rcases b with rfl|rfl|rfl <;>
    first | rfl | exact False.elim (ne rfl) | simp [oriented,mc] at side

theorem back (done : Finish) (rem : Rest) : Sextant.Rest := by
  intro a b c u v p ab bc side A ma B mb C mc k lo hi U V du dv su sv lu lv old prev last old6 last6 prev5 prev6 short4 short3 left right l6 s3 s4 f
  refine rem a b c u v p ab bc side A ma B mb C mc k lo hi U V du dv su sv lu lv old prev last old6 last6 prev5 prev6 short4 short3 left right l6 s3 s4 ?_ f
  intro hu hv small
  have nd : [a,b,c,u,v].Nodup := p.nodup_iff.mpr (by decide)
  have ne : u≠v := by
    simp only [List.nodup_cons] at nd
    exact fun e => nd.2.2.2.1 (by simp [e])
  have eu := representative hu hv ne side
  subst u
  let l := sites a A ++ sites b B ++ sites c C ++ U ++ V
  have subU : U ⊆ l := by intro x hx; simp [l,hx]
  have subV : V ⊆ l := by intro x hx; simp [l,hx]
  have fx : Frame v l := by
    intro z zh ne nv
    have pos := p.mem_iff.mpr (show z ∈ [0,1,2,3,4] by simp; omega)
    simp at pos
    rcases pos with rfl|rfl|rfl|e|e
    · exact ⟨A,ma,by intro x hx; simp [l,hx]⟩
    · exact ⟨B,mb,by intro x hx; simp [l,hx]⟩
    · exact ⟨C,mc,by intro x hx; simp [l,hx]⟩
    · contradiction
    · contradiction
  have dens : 20≤V.length := by rw [sv,small]; decide
  have len := done v hv f fx subU subV du dv lu lv dens
  rw [su,small] at len
  exact absurd len (by decide)

#print axioms back
end Eleven
