import Patterns
namespace Tens
open Columns Saturation PairCut
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

def Family (s : List Nat) : Prop := Good s ∧ column s 1=23 ∧ column s 3=23 ∧
    column s 4=23 ∧ 21≤column s 2 ∧ Anchored s

private theorem mass (s : List Nat) :
    column s 0 + (column s 1 + (column s 2 + (column s 3 + column s 4))) = s.length := by
  induction s with
  | nil => rfl
  | cons x l ih =>
    have possible : (x-1)%5=0 ∨ (x-1)%5=1 ∨ (x-1)%5=2 ∨ (x-1)%5=3 ∨ (x-1)%5=4 := by omega
    unfold column at *
    rcases possible with h|h|h|h|h <;>
      simp only [List.length_cons,List.filter_cons,h] <;> simp <;> omega

private theorem use_cut {s : List Nat} {n : Nat} (h : Family s)
    (cut : ∀ {U V : List Nat}, Free s → Rim.Fixed s 2 → U ⊆ s → V ⊆ s →
      U.Nodup → V.Nodup → Loc U 0 → Loc V 2 → 21≤V.length → Anchored U → U.length≤n) :
    column s 0 ≤ n := by
  obtain ⟨g,h1,h3,h4,large,pin⟩ := h
  have fx : Rim.Fixed s 2 := by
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
  have sub (z) : openCol s z ⊆ s := fun _ m => (List.mem_filter.mp m).1
  have loc (z) : Loc (openCol s z) z := by
    intro x hx
    have b := g.2.1 _ (sub z hx)
    have e := beq_iff_eq.mp (List.mem_filter.mp hx).2
    exact ⟨List.mem_map.mpr ⟨(x-1)/5,List.mem_range.mpr (by omega),by unfold point; omega⟩,b.2⟩
  have nd (z) : (openCol s z).Nodup := List.filter_sublist.nodup g.1
  apply cut g.2.2 fx (sub 0) (sub 2) (nd 0) (nd 2) (loc 0) (loc 2) large
  obtain ⟨p,hp,m⟩ := pin
  refine ⟨p,hp,List.mem_filter.mpr ⟨m,?_⟩⟩
  simp at hp
  rcases hp with rfl|rfl|rfl <;> decide

theorem four (cut : Limit) {s : List Nat} (h : Family s) : column s 0 ≤ 4 :=
  use_cut h (fun f fx su sv du dv lu lv large a => cut f fx su sv du dv lu lv large a)

def Single (s : List Nat) := Family s ∧ ¬ Two s

theorem upper_one (cut : Strict) {s : List Nat} (h : Single s) : s.length≤94 := by
  have c0 : column s 0 ≤ 3 := by
    apply use_cut h.1
    intro U V f fx su sv du dv lu lv large a
    apply cut f fx su sv du dv lu lv large a
    intro two
    apply h.2
    rcases two with t|t|t
    · exact .inl ⟨su t.1,su t.2⟩
    · exact .inr (.inl ⟨su t.1,su t.2⟩)
    · exact .inr (.inr ⟨su t.1,su t.2⟩)
  obtain ⟨g,h1,h3,h4,_,_⟩ := h.1
  have c2 := cap allSlices _ g 2
  by_cases eq : column s 2 = 23
  · have high : Four.full s 0 := by
      intro z hi ne
      have : z=1 ∨ z=2 ∨ z=3 ∨ z=4 := by omega
      rcases this with rfl|rfl|rfl|rfl <;> assumption
    exact Four.upper g (by decide) high
  have := mass s
  omega

def exemplar := photo 699238994502111228147962499882274726229243838

theorem attains : Single exemplar ∧ exemplar.length=94 := by
  have g : Good exemplar := by
    exact check 148 699238994502111228147962499882274726229243838 (by decide) (by decide)
  refine ⟨⟨⟨g,by decide,by decide,by decide,by decide,⟨131,by simp,by decide⟩⟩,?_⟩,by decide⟩
  unfold Two; decide

theorem equivalent (cut : Strict) {s : List Nat} : Family s ∧ s.length=95 ↔ Wins s := by
  constructor
  · intro h
    have yes : Two s := Classical.byContradiction fun n => by
      have := upper_one cut ⟨h.1,n⟩
      have := h.2
      omega
    obtain ⟨g,h1,h3,h4,large,_⟩ := h.1
    exact ⟨⟨g,h1,h3,h4,large,yes⟩,h.2⟩
  · rintro ⟨⟨g,h1,h3,h4,large,two⟩,size⟩
    refine ⟨⟨g,h1,h3,h4,large,?_⟩,size⟩
    rcases two with h|h|h
    · exact ⟨131,by simp,h.1⟩
    · exact ⟨131,by simp,h.1⟩
    · exact ⟨136,by simp,h.1⟩

theorem sharp_if (cut : Limit) :
    (∀ s, Family s → s.length≤95) ∧ (∃ s, Family s ∧ s.length=95) := by
  constructor
  · intro s h
    have c0 := four cut h
    obtain ⟨g,h1,h3,h4,_,_⟩ := h
    by_cases hi : 22 ≤ column s 2
    · exact Tiles.sharp.1 _ ⟨g,h1,h3,h4,hi⟩
    have := mass s
    omega
  · obtain ⟨s,⟨g,h1,h3,h4,large,two⟩,sz⟩ := PairCut.sharp.2
    refine ⟨s,⟨g,h1,h3,h4,large,?_⟩,sz⟩
    rcases two with ab|ac|bc
    · exact ⟨131,by simp,ab.1⟩
    · exact ⟨131,by simp,ac.1⟩
    · exact ⟨136,by simp,bc.1⟩

/-- Only k=6 with an anchor is removed from the remaining obligations. -/
def Rest : Prop := ∀ a b c u v, [a,b,c,u,v].Perm [0,1,2,3,4] → a<b → b<c →
  oriented u v → ∀ A ∈ allowed a, ∀ B ∈ allowed b, ∀ C ∈ allowed c,
  ∀ k, 5 ≤ k → k ≤ 13 →
  ∀ U V : List Nat, U.Nodup → V.Nodup → U.length = k → V.length = 27-k →
  Loc U u → Loc V v →
  (u=0 → (k=5 → ¬ Rim.rim v ⊆ U) ∧ (k=6 → ¬ Rim.rim6 v ⊆ U)) →
  (u=0 → v=2 → k≤6 → ¬ Two U) →
  (u=0 → v=2 → k≠5) →
  (u=0 → v=2 → k=6 → ¬ Anchored U) →
  ¬ Free (sites a A ++ sites b B ++ sites c C ++ U ++ V)

theorem back (cut : Limit) (rem : Rest) : Tiles.Left := by
  intro a b c u v p ab bc side A ma B mb C mc k lo hi U V du dv su sv lu lv old prev last f
  apply rem a b c u v p ab bc side A ma B mb C mc k lo hi U V du dv su sv lu lv old prev last _ f
  intro eu ev small anchor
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
  have := cut f fx subU subV du dv lu lv (by omega) anchor
  omega

#print axioms four
#print axioms upper_one
#print axioms attains
#print axioms equivalent
#print axioms sharp_if
#print axioms back
end Tens
