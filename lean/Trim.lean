import Check131
import Check136
import Check141
import Cut

namespace PairCut
open Columns Saturation
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

/-- Any two of the three former anchors, not necessarily exactly two. -/
def Two (s : List Nat) := (131 ∈ s ∧ 136 ∈ s) ∨ (131 ∈ s ∧ 141 ∈ s) ∨ (136 ∈ s ∧ 141 ∈ s)

theorem narrow {l U V : List Nat} (f : Free l) (fx : Rim.Fixed l 2) (pins : Two l)
    (su : U ⊆ l) (sv : V ⊆ l) (dv : V.Nodup) (lu : Loc U 0) (lv : Loc V 2)
    (large : 21 ≤ V.length) :
    ¬ (131 ∈ l ∧ 136 ∈ l) ∧
    ((131 ∈ l ∧ 141 ∈ l ∧ U ⊆ [1,131,141,146]) ∨
     (136 ∈ l ∧ 141 ∈ l ∧ U ⊆ [1,136,141,146])) := by
  have no : ¬ (131 ∈ l ∧ 136 ∈ l) := by
    intro both
    apply no_seed (V:=V) (l:=l) _ ok141 final141
    refine ⟨f,fx,?_,sv,dv,lv,large⟩
    intro x hx
    change x ∈ [131,136] at hx
    simp at hx
    rcases hx with rfl|rfl
    · exact both.1
    · exact both.2
  have bound (avoid : ∀ i, i<25 → point 0 (i+1) ∉ l) (x : Nat) (hx : x ∈ U) :
      x=1 ∨ x=131 ∨ x=136 ∨ x=141 ∨ x=146 := by
    obtain ⟨m,hi⟩ := lu x hx
    obtain ⟨i,ri,rfl⟩ := List.mem_map.mp m
    have lt := List.mem_range.mp ri
    by_cases e : 1≤i ∧ i≤25
    · have h := avoid (i-1) (by omega)
      rw [show i-1+1=i by omega] at h
      exact False.elim (h (su hx))
    · unfold point; omega
  refine ⟨no,?_⟩
  rcases pins with pair|⟨a,b⟩|⟨a,b⟩
  · exact False.elim (no pair)
  · have sc : Scenario p136 l V := by
      refine ⟨f,fx,?_,sv,dv,lv,large⟩
      intro x m
      change x ∈ [131,141] at m
      simp at m; rcases m with rfl|rfl <;> assumption
    refine Or.inl ⟨a,b,?_⟩
    intro x hx
    have opts := bound (no_interior sc ok136 final136) x hx
    have ban : x≠136 := fun eq => no ⟨a,eq ▸ su hx⟩
    simp; omega
  · have sc : Scenario p131 l V := by
      refine ⟨f,fx,?_,sv,dv,lv,large⟩
      intro x m
      change x ∈ [136,141] at m
      simp at m; rcases m with rfl|rfl <;> assumption
    refine Or.inr ⟨a,b,?_⟩
    intro x hx
    have opts := bound (no_interior sc ok131 final131) x hx
    have ban : x≠131 := fun eq => no ⟨eq ▸ su hx,a⟩
    simp; omega

theorem at_most_four {l U V : List Nat} (f : Free l) (fx : Rim.Fixed l 2) (pins : Two l)
    (su : U ⊆ l) (sv : V ⊆ l) (du : U.Nodup) (dv : V.Nodup) (lu : Loc U 0) (lv : Loc V 2)
    (large : 21 ≤ V.length) : U.length ≤ 4 := by
  rcases (narrow f fx pins su sv dv lu lv large).2 with h|h <;>
    exact du.length_le_of_subset h.2.2

/-- Retain the old orientation and all the old side conditions. Only the last
    requirement changes the set of obligations. -/
def OpenCases : Prop := ∀ a b c u v, [a,b,c,u,v].Perm [0,1,2,3,4] → a<b → b<c →
  oriented u v → ∀ A ∈ allowed a, ∀ B ∈ allowed b, ∀ C ∈ allowed c,
  ∀ k, 5 ≤ k → k ≤ 13 →
  ∀ U V : List Nat, U.Nodup → V.Nodup → U.length = k → V.length = 27-k →
  Loc U u → Loc V v →
  (u=0 → (k=5 → ¬ Rim.rim v ⊆ U) ∧ (k=6 → ¬ Rim.rim6 v ⊆ U)) →
  (u=0 → v=2 → k≤6 → ¬ Two U) →
  ¬ Free (sites a A ++ sites b B ++ sites c C ++ U ++ V)

theorem reduce (rem : OpenCases) : Rim.Pending := by
  intro a b c u v p ab bc side A ma B mb C mc k lo hi U V du dv su sv lu lv old f
  apply rem a b c u v p ab bc side A ma B mb C mc k lo hi U V du dv su sv lu lv old _ f
  intro eu ev small pin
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
  have two : Two l := by
    rcases pin with h|h|h
    · exact .inl ⟨subU h.1,subU h.2⟩
    · exact .inr (.inl ⟨subU h.1,subU h.2⟩)
    · exact .inr (.inr ⟨subU h.1,subU h.2⟩)
  have := at_most_four f fx two subU subV du dv lu lv (by omega)
  omega

theorem remaining (rem : OpenCases) : ResidualCheck := Rim.remaining (reduce rem)

#print axioms narrow
#print axioms at_most_four
#print axioms reduce
#print axioms remaining
end PairCut
