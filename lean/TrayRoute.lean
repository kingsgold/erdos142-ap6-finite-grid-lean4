import Ninth

namespace Trays
open Columns Saturation PairCut Tiles
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

def Limit (v : Nat) : Prop := ∀ {l U V : List Nat}, Free l → Frame v l → U ⊆ l → V ⊆ l →
  U.Nodup → V.Nodup → Loc U 3 → Loc V v → 22≤V.length → U.length≤4

def layout (bags labels : Groups) :=
  (List.range 29).all (fun i =>
    bags.flatten.contains (point 3 i) ||
    labels.contains [point 3 i]) &&
  bags.all fun g => g.all fun x => g.all fun y =>
    decide (y≤x) || labels.contains [x,y]

theorem select {bags labels : Groups} {l U : List Nat}
    (tbl : layout bags labels=true) (ok : Avoid l labels) (sub : U ⊆ l)
    (loc : Loc U 3) :
    U ⊆ bags.flatten ∧ Zero.Uniform U bags := by
  simp only [layout,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.contains_iff_mem] at tbl
  constructor
  · intro x hx
    obtain ⟨mem,lim⟩ := loc x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
    have hi : i∈List.range 29 := List.mem_range.mpr (by unfold point at lim; omega)
    rcases tbl.1 i hi with m|b
    · exact m
    · exact False.elim (ok _ b (by simp [List.cons_subset,sub hx]))
  have no (g) (hg : g∈bags) (x) (mx : x∈g) (y) (myy : y∈g)
      (hx : x∈U) (hy : y∈U) (lt : x<y) : False := by
    rcases tbl.2 g hg x mx y myy with le|b
    · omega
    · exact ok _ b (by simp [List.cons_subset,sub hx,sub hy])
  intro g hg x mx y myy hx hy
  exact Nat.le_antisymm (Nat.le_of_not_gt (no _ hg y myy x mx hy hx))
    (Nat.le_of_not_gt (no _ hg x mx y myy hx hy))

theorem four {v : Nat} {bags labels : Groups} (hv : Valid v) (tbl : layout bags labels=true)
    (length : bags.length=4) (pass : ∀ {l V}, Wide v l V → Avoid l labels) : Limit v := by
  intro l U V f fx su sv du dv lu lv n
  obtain ⟨cover,same⟩ := select tbl (pass (wide hv f fx sv dv lv n)) su lu
  exact Nat.le_trans (Zero.capacity same du cover) (Nat.le_of_eq length)

def Finish := ∀ v, Valid v → Limit v

def Rest : Prop := ∀ a b c u v, [a,b,c,u,v].Perm [0,1,2,3,4] → a<b → b<c →
  oriented u v → ∀ A ∈ allowed a, ∀ B ∈ allowed b, ∀ C ∈ allowed c,
  ∀ k, 6 ≤ k → k ≤ 13 →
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
  ¬ Free (sites a A ++ sites b B ++ sites c C ++ U ++ V)

theorem back (done : Finish) (rem : Rest) : Middle.Rest := by
  intro a b c u v p ab bc side A ma B mb C mc k lo hi U V du dv su sv lu lv old prev last old6 last6 prev5 prev6 short4 short3 left right f
  refine rem a b c u v p ab bc side A ma B mb C mc k ?_ hi U V du dv su sv lu lv old prev last old6 last6 prev5 prev6 short4 short3 left right f
  by_cases small : k=5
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
    have eu := Middle.last_direction hu hv ne side
      (fun x y => prev5 x y small) (fun x y => last x y small)
      (fun x y => short3 x y small) (fun x y => short4 x y small)
      (fun x y => left x y small) (fun x y => right x y small)
    subst u
    have valid : Valid v := by unfold Valid; omega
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
    have dens : 22≤V.length := by rw [sv,small]; decide
    have len := done v valid f fx subU subV du dv lu lv dens
    rw [su,small] at len
    exact False.elim (absurd len (by decide))
  · omega

#print axioms select
#print axioms four
#print axioms back
end Trays
