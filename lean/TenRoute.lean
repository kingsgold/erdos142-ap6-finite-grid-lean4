import Tenth

namespace Decade
open Columns Saturation PairCut Tiles
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

def Limit (v : Nat) : Prop := ∀ {l U V : List Nat}, Free l → Frame v l → U ⊆ l → V ⊆ l →
  U.Nodup → V.Nodup → Loc U (sparse v) → Loc V v → 21≤V.length → U.length≤5

def layout (v : Nat) (bags labels : Groups) :=
  (List.range 30).all (fun i =>
    bags.flatten.contains (point (sparse v) i) ||
    labels.contains [point (sparse v) i]) &&
  bags.all fun g => g.all fun x => g.all fun y =>
    decide (y≤x) || labels.contains [x,y]

theorem select {v : Nat} {bags labels : Groups} {l U : List Nat}
    (tbl : layout v bags labels=true) (ok : Avoid l labels) (sub : U ⊆ l)
    (loc : Loc U (sparse v)) :
    U ⊆ bags.flatten ∧ Zero.Uniform U bags := by
  simp only [layout,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.contains_iff_mem] at tbl
  constructor
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (loc x hx).1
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

theorem five {v : Nat} {bags labels : Groups} (hv : Valid v) (tbl : layout v bags labels=true)
    (length : bags.length=5) (pass : ∀ {l V}, Wide v l V → Avoid l labels) : Limit v := by
  intro l U V f fx su sv du dv lu lv n
  obtain ⟨cover,same⟩ := select tbl (pass (wide hv f fx sv dv lv n)) su lu
  exact Nat.le_trans (Zero.capacity same du cover) (Nat.le_of_eq length)

theorem conditional {v : Nat} (hv : Valid v) {core : List Nat} {labels : Groups}
    (pass : ∀ {l V}, Wide v l V → Avoid l labels)
    (block : core∈labels)
    (palette : ∀ t∈core, ∃ bags, bags.length=5 ∧ layout v bags ([t]::labels)=true) :
    Limit v := by
  intro l U V f fx su sv du dv lu lv n
  have clear := pass (wide hv f fx sv dv lv n)
  have absent : ∃ t∈core, t∉l := by
    apply Classical.byContradiction
    intro no
    exact clear _ block (fun t m => Classical.byContradiction (fun miss => no ⟨t,m,miss⟩))
  obtain ⟨t,ht,miss⟩ := absent
  obtain ⟨bags,len,layout⟩ := palette t ht
  have good : Avoid l ([t]::labels) := by
    intro r mr
    rcases List.mem_cons.mp mr with rfl|m
    · exact fun sub => miss (sub (by simp))
    · exact clear _ m
  obtain ⟨cover,same⟩ := select layout good su lu
  exact Nat.le_trans (Zero.capacity same du cover) (Nat.le_of_eq len)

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
  (u=1 → v=0 → k≠6) →
  (u=0 → v=3 → k≠6) →
  (u=0 → v=4 → k≠6) →
  ¬ Free (sites a A ++ sites b B ++ sites c C ++ U ++ V)

theorem back (done : Finish) (rem : Rest) : Trays.Rest := by
  intro a b c u v p ab bc side A ma B mb C mc k lo hi U V du dv su sv lu lv old prev last old6 last6 prev5 prev6 short4 short3 left right f
  have exclude (valid : Valid v) (eu : u=sparse v) : k≠6 := by
    intro small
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
    have len := done v valid f fx subU subV du dv lu lv dens
    rw [su,small] at len
    exact absurd len (by decide)
  refine rem a b c u v p ab bc side A ma B mb C mc k lo hi U V du dv su sv lu lv old prev last old6 last6 prev5 prev6 short4 short3 left right ?_ ?_ ?_ f
  · rintro eu rfl
    exact exclude (by unfold Valid; decide) eu
  · rintro eu rfl
    exact exclude (by unfold Valid; decide) eu
  · rintro eu rfl
    exact exclude (by unfold Valid; decide) eu

#print axioms select
#print axioms five
#print axioms conditional
#print axioms back
end Decade
