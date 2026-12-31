import Six
import Finish
namespace Rim
open Saturation Columns
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

private theorem mass (s : List Nat) : (profile s).sum = s.length := by
  induction s with
  | nil => rfl
  | cons x l ih =>
    have possible : (x-1)%5=0 ∨ (x-1)%5=1 ∨ (x-1)%5=2 ∨ (x-1)%5=3 ∨ (x-1)%5=4 := by omega
    unfold profile column at *
    simp only [List.sum_cons,List.sum_nil] at ih
    rcases possible with h|h|h|h|h <;>
      simp only [List.sum_cons,List.sum_nil,List.filter_cons,h,List.length_cons] <;> simp <;> omega

theorem other {s : List Nat} {v : Nat} (g : Good s) (lo : 1≤v) (hi : v<5)
    (hot : ∀ c, 1 ≤ c → c<5 → c≠v → column s c=23) :
    (rim v ⊆ s → column s v ≤ 21) ∧ (rim6 v ⊆ s → column s v ≤ 20) := by
  have fix : Fixed s v := by
    intro c hc bound ne
    obtain ⟨m,hm,view⟩ := hot_columns s g c (hot c hc bound ne)
    refine ⟨m,hm,?_⟩
    intro x hx
    obtain ⟨i,mem,rfl⟩ := List.mem_map.mp hx
    obtain ⟨range,bit⟩ := List.mem_filter.mp mem
    exact (view i (List.mem_range.mp range)).mp bit
  have sub : openCol s v ⊆ s := fun _ hx => (List.mem_filter.mp hx).1
  have nd : (openCol s v).Nodup := List.filter_sublist.nodup g.1
  have loc : ∀ x ∈ openCol s v, x ∈ (List.range 30).map (point v) ∧ x ≤ 148 := by
    intro x hx
    obtain ⟨m,e⟩ := List.mem_filter.mp hx
    have hv := beq_iff_eq.mp e
    have b := g.2.1 _ m
    exact ⟨List.mem_map.mpr ⟨(x-1)/5,List.mem_range.mpr (by omega),by unfold point; omega⟩,b.2⟩

  exact ⟨fun h => edge_cap lo hi g.2.2 fix h sub nd loc,fun h => edge6 lo hi g.2.2 fix h sub nd loc⟩

def Left (s : List Nat) := column s 0 ≤ 5 ∧ 131 ∈ s ∧ 136 ∈ s ∧ 141 ∈ s
def Right (s : List Nat) := column s 2 ≤ 5 ∧ 8 ∈ s ∧ 13 ∈ s ∧ 18 ∈ s

/-- No saturation assumption. If the total were 96, the other four columns
    would have to contain at least 91 points, contradicting the rim bound. -/
theorem upper {s : List Nat} (g : Good s) (pin : Left s) : s.length ≤ 95 := by
  obtain ⟨small,a,b,c⟩ := pin
  have cut (v : Nat) (lo : 1≤v) (hi : v<5)
      (hot : ∀ z, 1 ≤ z → z<5 → z≠v → column s z=23) : column s v ≤ 21 := by
    apply (other g lo hi hot).1
    intro x m
    have : x=131 ∨ x=136 ∨ x=141 := by
      unfold rim at m
      split at m <;> try split at m
      all_goals simp at m; omega
    rcases this with rfl|rfl|rfl <;> assumption
  have size := mass s
  simp only [profile,List.sum_cons,List.sum_nil] at size
  have c1 := cap allSlices s g 1
  have c2 := cap allSlices s g 2
  have c3 := cap allSlices s g 3
  have c4 := cap allSlices s g 4
  have resolve (z : Nat) (i : 1≤z) (j : z<5) : z=1 ∨ z=2 ∨ z=3 ∨ z=4 := by omega
  have f1 : column s 2=23 → column s 3=23 → column s 4=23 → column s 1 ≤ 21 := by
    intro _ _ _
    apply cut 1 (by decide) (by decide)
    intro z i j ne; rcases resolve z i j with rfl|rfl|rfl|rfl <;> omega
  have f2 : column s 1=23 → column s 3=23 → column s 4=23 → column s 2 ≤ 21 := by
    intro _ _ _
    apply cut 2 (by decide) (by decide)
    intro z i j ne; rcases resolve z i j with rfl|rfl|rfl|rfl <;> omega
  have f3 : column s 1=23 → column s 2=23 → column s 4=23 → column s 3 ≤ 21 := by
    intro _ _ _
    apply cut 3 (by decide) (by decide)
    intro z i j ne; rcases resolve z i j with rfl|rfl|rfl|rfl <;> omega
  have f4 : column s 1=23 → column s 2=23 → column s 3=23 → column s 4 ≤ 21 := by
    intro _ _ _
    apply cut 4 (by decide) (by decide)
    intro z i j ne; rcases resolve z i j with rfl|rfl|rfl|rfl <;> omega
  omega

theorem flipped {s : List Nat} (g : Good s) (pin : Right s) : Left (s.map mirror) := by
  obtain ⟨small,a,b,c⟩ := pin
  have col := reflect_col g.2.1 2 (by decide)
  change column (s.map mirror) 0 = column s 2 at col
  exact ⟨by omega,List.mem_map.mpr ⟨18,c,rfl⟩,List.mem_map.mpr ⟨13,b,rfl⟩,
    List.mem_map.mpr ⟨8,a,rfl⟩⟩

theorem sharp :
    (∀ s, Good s → (Left s ∨ Right s) → s.length ≤ 95) ∧
    (∃ s, Good s ∧ Left s ∧ s.length=95) ∧ (∃ s, Good s ∧ Right s ∧ s.length=95) := by
  refine ⟨?_,⟨historical,historical_lower.1,?_,historical_lower.2.1⟩,
    ⟨historical.map mirror,reflect_good historical_lower.1,?_,by rw [List.length_map,historical_lower.2.1]⟩⟩
  · intro s g h
    rcases h with a|b
    · exact upper g a
    · simpa only [List.length_map] using upper (reflect_good g) (flipped g b)
  · unfold Left; decide
  · unfold Right; decide

def Pinned6 (s : List Nat) := column s 0 ≤ 6 ∧ ∃ v, 1 ≤ v ∧ v < 5 ∧ rim6 v ⊆ s ∧
  ∀ c, 1 ≤ c → c<5 → c≠v → column s c=23

/-- Here the three saturated columns ARE required, unlike in sharp. -/
theorem sharp6 : (∀ s, Good s → Pinned6 s → s.length ≤ 95) ∧
    (∃ s, Good s ∧ Pinned6 s ∧ s.length = 95) := by
  refine ⟨?_,⟨fresh,fresh_lower.1,?_,fresh_lower.2.1⟩⟩
  · intro s g pin
    obtain ⟨small,v,lo,hi,tail,hot⟩ := pin
    have capV := (other g lo hi hot).2 tail
    have size := mass s
    simp only [profile,List.sum_cons,List.sum_nil] at size
    have c1 := cap allSlices s g 1
    have c2 := cap allSlices s g 2
    have c3 := cap allSlices s g 3
    have c4 := cap allSlices s g 4
    have : v=1 ∨ v=2 ∨ v=3 ∨ v=4 := by omega
    rcases this with rfl|rfl|rfl|rfl <;> omega
  · refine ⟨by decide,2,by decide,by decide,?_,?_⟩
    · intro x hx
      simp [rim6,rim] at hx
      rcases hx with rfl|rfl|rfl <;> decide
    · intro z lo hi ne
      have : z=1 ∨ z=3 ∨ z=4 := by omega
      rcases this with rfl|rfl|rfl <;> decide

/-- The original Five interface with the proven implications removed from
    the required inputs. This definition is not an assertion of its truth. -/
def Pending : Prop := ∀ a b c u v, [a,b,c,u,v].Perm [0,1,2,3,4] → a<b → b<c →
  oriented u v → ∀ A ∈ allowed a, ∀ B ∈ allowed b, ∀ C ∈ allowed c,
  ∀ k, 5 ≤ k → k ≤ 13 →
  ∀ U V : List Nat, U.Nodup → V.Nodup → U.length = k → V.length = 27-k →
  (∀ x ∈ U, x ∈ (List.range 30).map (point u) ∧ x ≤ 148) →
  (∀ x ∈ V, x ∈ (List.range 30).map (point v) ∧ x ≤ 148) →
  (u=0 → (k=5 → ¬ rim v ⊆ U) ∧ (k=6 → ¬ rim6 v ⊆ U)) →
  ¬ Free (sites a A ++ sites b B ++ sites c C ++ U ++ V)

theorem reduce (rem : Pending) : Five := by
  intro a b c u v p ab bc side A ma B mb C mc k lo hi U V du dv su sv lu lv f
  apply rem a b c u v p ab bc side A ma B mb C mc k lo hi U V du dv su sv lu lv _ f
  intro eu
  subst u
  have hv : 1≤v ∧ v<5 := by
    have nd := p.symm.nodup (by decide)
    have yes := p.mem_iff.mp (show v ∈ [a,b,c,0,v] by simp)
    simp at nd yes
    omega
  let l := sites a A ++ sites b B ++ sites c C ++ U ++ V
  have fx : Fixed l v := by
    intro z i j ne
    have pos := p.mem_iff.mpr (show z ∈ [0,1,2,3,4] by simp; omega)
    simp at pos
    rcases pos with rfl|rfl|rfl|e|e
    · exact ⟨A,ma,by intro x hx; simp [l,hx]⟩
    · exact ⟨B,mb,by intro x hx; simp [l,hx]⟩
    · exact ⟨C,mc,by intro x hx; simp [l,hx]⟩
    · omega
    · contradiction
  have sub : V ⊆ l := by intro x hx; simp [l,hx]
  constructor
  · intro ek pin
    have tail : rim v ⊆ l := by intro x hx; simp [l,pin hx]
    have := edge_cap hv.1 hv.2 f fx tail sub dv lv
    omega
  · intro ek pin
    have tail : rim6 v ⊆ l := by intro x hx; simp [l,pin hx]
    have := edge6 hv.1 hv.2 f fx tail sub dv lv
    omega

theorem remaining (rem : Pending) : ResidualCheck := Columns.remaining (reduce rem)

#print axioms other
#print axioms upper
#print axioms sharp
#print axioms sharp6
#print axioms reduce
#print axioms remaining
end Rim
