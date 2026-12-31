import Strip
namespace Strip
open Columns Saturation PairCut Tiles
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

def Limit (m n : Nat) : Prop := ∀ {l U V : List Nat}, Free l → Rim.Fixed l 1 → U ⊆ l → V ⊆ l →
  U.Nodup → V.Nodup → Loc U 0 → Loc V 1 → m≤V.length → U.length≤n

theorem five {bags labels : Groups} (tbl : Near.layout bags labels=true)
    (length : bags.length=5) (pass : ∀ {l V}, Wide l V → Avoid l labels) : Limit 21 5 := by
  intro l U V f fx su sv du dv lu lv n
  obtain ⟨cov,same⟩ := Near.select tbl (pass (wide f fx sv dv lv n)) su lu
  exact Nat.le_trans (Zero.capacity same du cov) (Nat.le_of_eq length)

/-- The six edges of this four-clique do not force a common template. -/
def core := [1,136,141,146]

theorem three {labels : Groups}
    (pass : ∀ {l V}, Near.Wide l V → Avoid l labels)
    (block : core∈labels)
    (palette : ∀ t∈core, ∃ bags, bags.length=3 ∧ Near.layout bags ([t]::labels)=true) :
    Limit 22 3 := by
  intro l U V f fx su sv du dv lu lv n
  have clear := pass (Near.wide f fx sv dv lv n)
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
  obtain ⟨cover,same⟩ := Near.select layout good su lu
  exact Nat.le_trans (Zero.capacity same du cover) (Nat.le_of_eq len)

def Dense (m : Nat) (s : List Nat) := Good s ∧ column s 2=23 ∧ column s 3=23 ∧
    column s 4=23 ∧ m≤column s 1

private theorem mass (s : List Nat) :
    column s 0 + (column s 1 + (column s 2 + (column s 3 + column s 4))) = s.length := by
  induction s with
  | nil => rfl
  | cons x l ih =>
    have possible : (x-1)%5=0 ∨ (x-1)%5=1 ∨ (x-1)%5=2 ∨ (x-1)%5=3 ∨ (x-1)%5=4 := by omega
    unfold column at *
    rcases possible with h|h|h|h|h <;>
      simp only [List.length_cons,List.filter_cons,h] <;> simp <;> omega

theorem fixed {s : List Nat} {m : Nat} (h : Dense m s) : Rim.Fixed s 1 := by
  obtain ⟨g,h2,h3,h4,_⟩ := h
  show Rim.Fixed s 1
  exact by
    intro z i j ne
    have h : column s z=23 := by
      have : z=2 ∨ z=3 ∨ z=4 := by omega
      rcases this with rfl|rfl|rfl <;> assumption
    obtain ⟨m,mem,rep⟩ := hot_columns s g z h
    refine ⟨m,mem,?_⟩
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    have b := List.mem_filter.mp hy
    exact (rep y (List.mem_range.mp b.1)).mp b.2

theorem cap0 {m n : Nat} (cut : Limit m n) {s : List Nat} (h : Dense m s) :
    column s 0 ≤ n := by
  have g := h.1
  have nd (z) : (openCol s z).Nodup := List.filter_sublist.nodup g.1
  exact cut g.2.2 (fixed h) (Zero.subCol s 0) (Zero.subCol s 1) (nd 0) (nd 1)
    (Zero.localCol g 0) (Zero.localCol g 1) h.2.2.2.2

theorem sharp_if (cut : Limit 22 3) :
    (∀ s, Dense 22 s → s.length≤94) ∧ (∃ s, Dense 22 s ∧ s.length=94) := by
  constructor
  · intro s h
    have u := cap0 cut h
    obtain ⟨g,h2,h3,h4,n⟩ := h
    have v := cap allSlices _ g 1
    have := mass s
    by_cases e : column s 1=23
    · have high : Four.full s 0 := by
        intro z hi ne
        have : z=1 ∨ z=2 ∨ z=3 ∨ z=4 := by omega
        rcases this with rfl|rfl|rfl|rfl <;> assumption
      exact Four.upper g (by decide) high
    · omega
  · obtain ⟨s,g,full,sz⟩ := (Four.sharp 0 (by decide)).2
    have v := full 1 (by decide) (by decide)
    exact ⟨s,⟨g,full 2 (by decide) (by decide),full 3 (by decide) (by decide),
      full 4 (by decide) (by decide),by omega⟩,sz⟩

theorem upper_if (fiveCut : Limit 21 5) (threeCut : Limit 22 3) {s : List Nat}
    (h : Dense 21 s) : s.length≤95 ∧ (s.length=95 → column s 0=5 ∧ column s 1=21) := by
  have u := cap0 fiveCut h
  obtain ⟨g,h2,h3,h4,n⟩ := h
  have := mass s
  by_cases big : 22≤column s 1
  · have := (sharp_if threeCut).1 _ ⟨g,h2,h3,h4,big⟩
    omega
  · omega

theorem profile94 {s : List Nat} (h : Dense 22 s) (n : s.length=94) :
    profile s=[3,22,23,23,23] ∨ profile s=[2,23,23,23,23] := by
  obtain ⟨g,h2,h3,h4,v⟩ := h
  have total := mass s
  have capV := cap allSlices s g 1
  have cases : column s 1=22 ∨ column s 1=23 := by omega
  rcases cases with e|e
  · have u : column s 0=3 := by omega
    exact .inl (by simp [profile,u,e,h2,h3,h4])
  · have u : column s 0=2 := by omega
    exact .inr (by simp [profile,u,e,h2,h3,h4])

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
  ¬ Free (sites a A ++ sites b B ++ sites c C ++ U ++ V)

theorem back (cut : Limit 21 5) (rem : Rest) : Near.Left := by
  intro a b c u v p ab bc side A ma B mb C mc k lo hi U V du dv su sv lu lv old prev last old6 last6 prev5 f
  apply rem a b c u v p ab bc side A ma B mb C mc k lo hi U V du dv su sv lu lv old prev last old6 last6 prev5 _ f
  intro eu ev small
  subst u v
  let l := sites a A ++ sites b B ++ sites c C ++ U ++ V
  have fx : Rim.Fixed l 1 := by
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

#print axioms five
#print axioms three
#print axioms sharp_if
#print axioms upper_if
#print axioms profile94
#print axioms back
end Strip
