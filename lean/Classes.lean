import Complete

namespace Zero
open Columns Saturation PairCut Tiles
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

/-- Every possible U-site must be covered, ruled out on its own, or one
    of the three anchors explicitly excluded by the branch hypothesis. -/
def layout (bags labels : Groups) :=
  (List.range 30).all (fun i =>
    bags.flatten.contains (point 0 i) || [131,136,141].contains (point 0 i) ||
    labels.contains [point 0 i]) &&
  bags.all fun g => g.all fun x => g.all fun y =>
    decide (y≤x) || labels.contains [x,y]

def Uniform (U : List Nat) (bags : Groups) :=
  ∀ g∈bags, ∀ x∈g, ∀ y∈g, x∈U → y∈U → x=y

theorem select {bags labels : Groups} {l U : List Nat}
    (tbl : layout bags labels=true) (ok : Avoid l labels) (sub : U ⊆ l)
    (loc : Loc U 0) (zero : ¬ Tens.Anchored U) :
    U ⊆ bags.flatten ∧ Uniform U bags := by
  simp only [layout,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.contains_iff_mem] at tbl
  constructor
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (loc x hx).1
    rcases tbl.1 i hi with (m|a)|b
    · exact m
    · exact False.elim (zero ⟨_,a,hx⟩)
    · exact False.elim (ok _ b (by simp [List.cons_subset,sub hx]))
  have no (g) (hg : g∈bags) (x) (mx : x∈g) (y) (myy : y∈g)
      (hx : x∈U) (hy : y∈U) (lt : x<y) : False := by
    rcases tbl.2 g hg x mx y myy with le|b
    · omega
    · exact ok _ b (by simp [List.cons_subset,sub hx,sub hy])
  intro g hg x mx y myy hx hy
  exact Nat.le_antisymm (Nat.le_of_not_gt (no _ hg y myy x mx hy hx))
    (Nat.le_of_not_gt (no _ hg x mx y myy hx hy))

theorem capacity {U : List Nat} {groups : Groups} (unique : Uniform U groups)
    (nd : U.Nodup) (cover : U ⊆ groups.flatten) : U.length≤groups.length := by
  obtain ⟨D,len,all⟩ := representatives unique
  have b := nd.length_le_of_subset (l₂:=D) (fun x hx => all x hx (cover hx))
  rw [len] at b
  exact b

def Bound : Prop := ∀ {l U V : List Nat}, Free l → Rim.Fixed l 2 → U ⊆ l → V ⊆ l →
  U.Nodup → V.Nodup → Loc U 0 → Loc V 2 → 21≤V.length → U.length≤5

theorem five {bags labels : Groups} (tbl : layout bags labels=true)
    (length : bags.length=5) (pass : ∀ {l V}, Tens.Wide l V → Avoid l labels) : Bound := by
  intro l U V f fx su sv du dv lu lv n
  by_cases pin : Tens.Anchored U
  · exact Nat.le_trans (Tens.limit f fx su sv du dv lu lv n pin) (by decide)
  obtain ⟨cov,same⟩ := select tbl (pass (Tens.wide f fx sv dv lv n)) su lu pin
  exact Nat.le_trans (capacity same du cov) (Nat.le_of_eq length)

def Large (s : List Nat) : Prop := Good s ∧ column s 1=23 ∧ column s 3=23 ∧
    column s 4=23 ∧ 21≤column s 2

def Wins22 (s : List Nat) := Tiles.Dense s ∧ s.length=95

private theorem mass (s : List Nat) :
    column s 0 + (column s 1 + (column s 2 + (column s 3 + column s 4))) = s.length := by
  induction s with
  | nil => rfl
  | cons x l ih =>
    have possible : (x-1)%5=0 ∨ (x-1)%5=1 ∨ (x-1)%5=2 ∨ (x-1)%5=3 ∨ (x-1)%5=4 := by omega
    unfold column at *
    rcases possible with h|h|h|h|h <;>
      simp only [List.length_cons,List.filter_cons,h] <;> simp <;> omega

theorem fixed {s : List Nat} (h : Large s) : Rim.Fixed s 2 := by
  obtain ⟨g,h1,h3,h4,_⟩ := h
  show Rim.Fixed s 2
  exact by
    intro z i j ne
    have h : column s z=23 := by
      have : z=1 ∨ z=3 ∨ z=4 := by omega
      rcases this with rfl|rfl|rfl <;> assumption
    obtain ⟨m,mem,rep⟩ := hot_columns s g z h
    refine ⟨m,mem,?_⟩
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    have b := List.mem_filter.mp hy
    exact (rep y (List.mem_range.mp b.1)).mp b.2

theorem subCol (s : List Nat) (z : Nat) : openCol s z ⊆ s := fun _ m => (List.mem_filter.mp m).1

theorem localCol {s : List Nat} (g : Good s) (z : Nat) : Loc (openCol s z) z := by
  intro x hx
  have b := g.2.1 _ (subCol s z hx)
  have e := beq_iff_eq.mp (List.mem_filter.mp hx).2
  exact ⟨List.mem_map.mpr ⟨(x-1)/5,List.mem_range.mpr (by omega),by unfold point; omega⟩,b.2⟩

theorem sharp_if (cut : Bound) :
    (∀ s, Large s → s.length≤95) ∧ (∃ s, Large s ∧ s.length=95) := by
  constructor
  · intro s h
    have fx := fixed h
    obtain ⟨g,h1,h3,h4,n⟩ := h
    by_cases big : 22≤column s 2
    · exact Tiles.sharp.1 _ ⟨g,h1,h3,h4,big⟩
    have nd (z) : (openCol s z).Nodup := List.filter_sublist.nodup g.1
    have c0 : column s 0 ≤ 5 := cut g.2.2 fx (subCol s 0) (subCol s 2) (nd 0) (nd 2)
      (localCol g 0) (localCol g 2) n
    have := mass s
    omega
  · obtain ⟨s,⟨g,h1,h3,h4,n⟩,sz⟩ := Tiles.sharp.2
    exact ⟨s,⟨g,h1,h3,h4,by omega⟩,sz⟩

theorem dense_info {s : List Nat} (win : Wins22 s) :
    Tiles.Case s (openCol s 2) ∧ column s 0=4 ∧ column s 2=22 := by
  obtain ⟨⟨g,h1,h3,h4,n⟩,sz⟩ := win
  have fx := fixed (s:=s) ⟨g,h1,h3,h4,by omega⟩
  have nd (z) : (openCol s z).Nodup := List.filter_sublist.nodup g.1
  have c0 : column s 0 ≤ 4 := Tiles.four_sites g.2.2 fx (subCol s 0) (subCol s 2) (nd 0) (nd 2)
    (localCol g 0) (localCol g 2) n
  have c2 := cap allSlices s g 2
  have less : column s 2 ≠ 23 := by
    intro eq
    have high : Four.full s 0 := by
      intro z hi ne
      have : z=1 ∨ z=2 ∨ z=3 ∨ z=4 := by omega
      rcases this with rfl|rfl|rfl|rfl <;> assumption
    have b : s.length≤94 := Four.upper g (by decide) high
    omega
  obtain ⟨hit,lim⟩ := account g.2.2 (subCol s 2) (nd 2) (localCol g 2)
  have v : 22≤(openCol s 2).length := n
  have := mass s
  exact ⟨⟨g.2.2,fx,subCol s 2,hit,by omega⟩,by omega,by omega⟩

theorem both_anchors {s : List Nat} (win : Wins22 s) (pin : Tens.Anchored s) : PairCut.Wins s := by
  obtain ⟨⟨g,h1,h3,h4,n⟩,sz⟩ := win
  exact (Tens.equivalent Tens.single_limit).mp ⟨⟨g,h1,h3,h4,by omega,pin⟩,sz⟩

def Missing : Prop := ∀ a b c u v, [a,b,c,u,v].Perm [0,1,2,3,4] → a<b → b<c →
  oriented u v → ∀ A ∈ allowed a, ∀ B ∈ allowed b, ∀ C ∈ allowed c,
  ∀ k, 5 ≤ k → k ≤ 13 →
  ∀ U V : List Nat, U.Nodup → V.Nodup → U.length = k → V.length = 27-k →
  Loc U u → Loc V v →
  (u=0 → (k=5 → ¬ Rim.rim v ⊆ U) ∧ (k=6 → ¬ Rim.rim6 v ⊆ U)) →
  (u=0 → v=2 → k≤6 → ¬ Two U) →
  (u=0 → v=2 → k≠5) →
  (u=0 → v=2 → k=6 → ¬ Tens.Anchored U) →
  (u=0 → v=2 → k≠6) →
  ¬ Free (sites a A ++ sites b B ++ sites c C ++ U ++ V)

theorem back (cut : Bound) (rem : Missing) : Tens.Rest := by
  intro a b c u v p ab bc side A ma B mb C mc k lo hi U V du dv su sv lu lv old prev last old6 f
  apply rem a b c u v p ab bc side A ma B mb C mc k lo hi U V du dv su sv lu lv old prev last old6 _ f
  intro eu ev small
  subst u v
  let l := sites a A ++ sites b B ++ sites c C ++ U ++ V
  have fx : Rim.Fixed l 2 := by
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

#print axioms select
#print axioms five
#print axioms sharp_if
#print axioms dense_info
#print axioms both_anchors
#print axioms back
end Zero
