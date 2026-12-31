import SextantRoute

namespace Sextant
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
  ¬ Free (sites a A ++ sites b B ++ sites c C ++ U ++ V)

/-- No other premise is weakened when k=6 is discharged. -/
theorem back (done : Finish) (rem : Rest) : Decade.Rest := by
  intro a b c u v p ab bc side A ma B mb C mc k lo hi U V du dv su sv lu lv old prev last old6 last6 prev5 prev6 short4 short3 left right l6 s3 s4 f
  refine rem a b c u v p ab bc side A ma B mb C mc k ?_ hi U V du dv su sv lu lv old prev last old6 last6 prev5 prev6 short4 short3 left right l6 s3 s4 f
  by_cases small : k=6
  · have range (i) (h : i∈[a,b,c,u,v]) : i<5 := by
      have m := p.mem_iff.mp h
      simp at m
      omega
    have hu := range u (by simp)
    have hv := range v (by simp)
    have nd : [a,b,c,u,v].Nodup := p.nodup_iff.mpr (by decide)
    have ne : u≠v := by
      simp only [List.nodup_cons] at nd
      exact fun e => nd.2.2.2.1 (by simp [e])
    have exclude (eu : u=sparse v) : False := by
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
      have dens : 21≤V.length := by rw [sv,small]; decide
      have len := done v hv f fx subU subV du dv lu lv dens
      rw [su,small] at len
      exact absurd len (by decide)
    have eu := Middle.last_direction hu hv ne side
      (fun x y => prev6 x y small) (fun x y => last6 x y small)
      (fun x y => s3 x y small) (fun x y => s4 x y small)
      (fun x y => l6 x y small) (fun x y => exclude (by simp [sparse,x,y]))
    exact False.elim (exclude (by simp [sparse,eu,show v≠3 by omega]))
  · omega

#print axioms back
end Sextant
