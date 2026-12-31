import MidLong
import MidBits

namespace Middle
open Columns Saturation PairCut Tiles
set_option maxHeartbeats 2300000
set_option maxRecDepth 4096

def Frame (v : Nat) (l : List Nat) := ∀ c, c<5 → c≠1 → c≠v →
    ∃ m ∈ allowed c, sites c m ⊆ l

def Limit (v n : Nat) : Prop := ∀ {l U V : List Nat}, Free l → Frame v l → U ⊆ l → V ⊆ l →
  U.Nodup → V.Nodup → Loc U 1 → Loc V v → 22≤V.length → U.length≤n

def layout (bags labels : Groups) :=
  (List.range 30).all (fun i =>
    bags.flatten.contains (point 1 i) ||
    labels.contains [point 1 i]) &&
  bags.all fun g => g.all fun x => g.all fun y =>
    decide (y≤x) || labels.contains [x,y]

theorem select {bags labels : Groups} {l U : List Nat}
    (tbl : layout bags labels=true) (ok : Avoid l labels) (sub : U ⊆ l)
    (loc : Loc U 1) :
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

theorem long {bags labels : Groups} (tbl : layout bags labels=true)
    (length : bags.length=3) (pass : ∀ {l V}, MidLong.Wide l V → Avoid l labels) : Limit 0 3 := by
  intro l U V f fx su sv du dv lu lv n
  have hf : Rim.Fixed l 1 := fun c lo hi ne => fx c hi ne (by omega)
  obtain ⟨cov,same⟩ := select tbl (pass (MidLong.wide f hf sv dv lv n)) su lu
  exact Nat.le_trans (Zero.capacity same du cov) (Nat.le_of_eq length)

theorem four {bags labels : Groups} (tbl : layout bags labels=true)
    (length : bags.length=4) (pass : ∀ {l V}, MidShort.Wide l V → Avoid l labels) : Limit 3 4 := by
  intro l U V f fx su sv du dv lu lv n
  obtain ⟨cov,same⟩ := select tbl (pass (MidShort.wide f fx sv dv lv n)) su lu
  exact Nat.le_trans (Zero.capacity same du cov) (Nat.le_of_eq length)

def triangle := [2,137,142]

theorem three {labels : Groups}
    (pass : ∀ {l V}, MidShort.Wide l V → Avoid l labels)
    (block : triangle∈labels)
    (palette : ∀ t∈triangle, ∃ bags, bags.length=3 ∧ layout bags ([t]::labels)=true) :
    Limit 3 3 := by
  intro l U V f fx su sv du dv lu lv n
  have clear := pass (MidShort.wide f fx sv dv lv n)
  have absent : ∃ t∈triangle, t∉l := by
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

def Rest : Prop := ∀ a b c u v, [a,b,c,u,v].Perm [0,1,2,3,4] → a<b → b<c →
  oriented u v → ∀ A ∈ allowed a, ∀ B ∈ allowed b, ∀ C ∈ allowed c,
  ∀ k, 5 ≤ k → k ≤ 13 →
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

theorem back (left : Limit 0 3) (right : Limit 3 4) (rem : Rest) : Third.Rest := by
  intro a b c u v p ab bc side A ma B mb C mc k lo hi U V du dv su sv lu lv old prev last old6 last6 prev5 prev6 short4 short3 f
  have exclude : u=1 → (v=0 ∨ v=3) → k≠5 := by
    intro eu ev small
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
    have dens : 22≤V.length := by rw [sv,small]; decide
    have len : U.length≤4 := by
      rcases ev with rfl|rfl
      · exact Nat.le_trans (left f fx subU subV du dv lu lv dens) (by decide)
      · exact right f fx subU subV du dv lu lv dens
    rw [su,small] at len
    exact absurd len (by decide)
  exact rem a b c u v p ab bc side A ma B mb C mc k lo hi U V du dv su sv lu lv old prev last old6 last6 prev5 prev6 short4 short3
    (fun eq e => exclude eq (.inl e)) (fun eq e => exclude eq (.inr e)) f

#print axioms select
#print axioms long
#print axioms four
#print axioms three
#print axioms back
end Middle
