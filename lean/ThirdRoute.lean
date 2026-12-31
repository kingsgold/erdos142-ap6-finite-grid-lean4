import SplitBits
namespace Third
open Columns Saturation PairCut Tiles
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

def Limit (n : Nat) : Prop := ∀ {l U V : List Nat}, Free l → Rim.Fixed l 3 → U ⊆ l → V ⊆ l →
  U.Nodup → V.Nodup → Loc U 0 → Loc V 3 → 22≤V.length → U.length≤n

theorem four {bags labels : Groups} (tbl : Near.layout bags labels=true)
    (length : bags.length=4) (pass : ∀ {l V}, Wide l V → Avoid l labels) : Limit 4 := by
  intro l U V f fx su sv du dv lu lv n
  obtain ⟨cov,same⟩ := Near.select tbl (pass (wide f fx sv dv lv n)) su lu
  exact Nat.le_trans (Zero.capacity same du cov) (Nat.le_of_eq length)

def triangle := [6,11,146]

theorem three {labels : Groups}
    (pass : ∀ {l V}, Wide l V → Avoid l labels)
    (block : triangle∈labels)
    (palette : ∀ t∈triangle, ∃ bags, bags.length=3 ∧ Near.layout bags ([t]::labels)=true) :
    Limit 3 := by
  intro l U V f fx su sv du dv lu lv n
  have clear := pass (wide f fx sv dv lv n)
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
  obtain ⟨cover,same⟩ := Near.select layout good su lu
  exact Nat.le_trans (Zero.capacity same du cover) (Nat.le_of_eq len)

def Dense (s : List Nat) := Good s ∧ column s 1=23 ∧ column s 2=23 ∧
    column s 4=23 ∧ 22≤column s 3

theorem mass (s : List Nat) :
    column s 0 + (column s 1 + (column s 2 + (column s 3 + column s 4))) = s.length := by
  induction s with
  | nil => rfl
  | cons x l ih =>
    have possible : (x-1)%5=0 ∨ (x-1)%5=1 ∨ (x-1)%5=2 ∨ (x-1)%5=3 ∨ (x-1)%5=4 := by omega
    unfold column at *
    rcases possible with h|h|h|h|h <;>
      simp only [List.length_cons,List.filter_cons,h] <;> simp <;> omega

theorem fixed {s : List Nat} (h : Dense s) : Rim.Fixed s 3 := by
  obtain ⟨g,h2,h3,h4,_⟩ := h
  show Rim.Fixed s 3
  exact by
    intro z i j ne
    have h : column s z=23 := by
      have : z=1 ∨ z=2 ∨ z=4 := by omega
      rcases this with rfl|rfl|rfl <;> assumption
    obtain ⟨m,mem,rep⟩ := hot_columns s g z h
    refine ⟨m,mem,?_⟩
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    have b := List.mem_filter.mp hy
    exact (rep y (List.mem_range.mp b.1)).mp b.2

theorem bound (cut : Limit 3) {s : List Nat} (h : Dense s) :
    s.length ≤ 94 ∧ (s.length=94 → profile s=[3,23,23,22,23] ∨ profile s=[2,23,23,23,23]) := by
  have g := h.1
  have nd (z) : (openCol s z).Nodup := List.filter_sublist.nodup g.1
  have u : column s 0 ≤ 3 := cut g.2.2 (fixed h) (Zero.subCol s 0) (Zero.subCol s 3)
    (nd 0) (nd 3) (Zero.localCol g 0) (Zero.localCol g 3) h.2.2.2.2
  obtain ⟨_,h1,h2,h3,n⟩ := h
  have v := cap allSlices _ g 3
  have total := mass s
  by_cases e : column s 3=23
  · have high : Four.full s 0 := by
      intro z hi ne
      have : z=1 ∨ z=2 ∨ z=3 ∨ z=4 := by omega
      rcases this with rfl|rfl|rfl|rfl <;> assumption
    refine ⟨Four.upper g (by decide) high,fun sz => Or.inr ?_⟩
    have m : column s 0=2 := by omega
    simp [profile,m,h1,h2,h3,e]
  · refine ⟨by omega,fun sz => Or.inl ?_⟩
    have m : column s 0=3 := by omega
    have r : column s 3=22 := by omega
    simp [profile,m,h1,h2,h3,r]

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
  ¬ Free (sites a A ++ sites b B ++ sites c C ++ U ++ V)

theorem back (cut : Limit 4) (rem : Rest) : Short.Rest := by
  intro a b c u v p ab bc side A ma B mb C mc k lo hi U V du dv su sv lu lv old prev last old6 last6 prev5 prev6 short4 f
  apply rem a b c u v p ab bc side A ma B mb C mc k lo hi U V du dv su sv lu lv old prev last old6 last6 prev5 prev6 short4 _ f
  intro eu ev small
  subst u v
  let l := sites a A ++ sites b B ++ sites c C ++ U ++ V
  have fx : Rim.Fixed l 3 := by
    intro z i j ne
    have pos := p.mem_iff.mpr (show z ∈ [0,1,2,3,4] by simp; omega)
    simp at pos
    rcases pos with rfl|rfl|rfl|e|e
    · exact ⟨A,ma,by intro x hx; simp [l,hx]⟩
    · exact ⟨B,mb,by intro x hx; simp [l,hx]⟩
    · exact ⟨C,mc,by intro x hx; simp [l,hx]⟩
    · omega
    · contradiction
  have subU : U ⊆ l := by intro x hx; simp [l,hx]
  have subV : V ⊆ l := by intro x hx; simp [l,hx]
  have := cut f fx subU subV du dv lu lv (by omega)
  omega

#print axioms four
#print axioms three
#print axioms fixed
#print axioms bound
#print axioms back
end Third
