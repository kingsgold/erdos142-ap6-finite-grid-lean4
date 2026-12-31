import Residual
namespace Columns
set_option maxHeartbeats 800000

/-- Use four copies of the same row set, leaving residue 1 empty except
    for the two endpoints of the enlarged interval. -/
def slab (s : List Nat) := s.flatMap (fun x => [5*x-3,5*x-2,5*x-1,5*x])
def extend (m : Nat) (s : List Nat) := 1 :: (5*m+1) :: slab s

def Valid (m : Nat) (s : List Nat) :=
  s.Nodup ∧ (∀ x ∈ s, 1 ≤ x ∧ x ≤ m) ∧ Free s

theorem in_slab {s : List Nat} {y : Nat} (h : y ∈ slab s) :
    ∃ x ∈ s, 5*x-3 ≤ y ∧ y ≤ 5*x := by
  obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp h
  refine ⟨x,hx,?_⟩
  simp at h
  omega

private theorem slab_size (s : List Nat) : (slab s).length = 4*s.length := by
  induction s with
  | nil => rfl
  | cons x s ih => simp only [slab, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at *; omega

private theorem slab_nd (s : List Nat) (nd : s.Nodup) (p : ∀ x ∈ s, 1 ≤ x) : (slab s).Nodup := by
  induction s with
  | nil => exact List.nodup_nil
  | cons x s ih =>
    have hx := p x (by simp)
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have t := ih tail (fun z h => p z (by simp [h]))
    have miss : ∀ y, 5*x-3 ≤ y → y ≤ 5*x → y ∉ slab s := by
      intro y lo hi hy
      obtain ⟨z,hz,lt,gt⟩ := in_slab hy
      have hne : x ≠ z := fun eq => fresh (eq.symm ▸ hz)
      omega
    change ((5*x-3) :: (5*x-2) :: (5*x-1) :: (5*x) :: slab s).Nodup
    simp only [List.nodup_cons, List.mem_cons, not_or]
    exact ⟨⟨by omega,by omega,by omega,miss _ (by omega) (by omega)⟩,
      ⟨by omega,by omega,miss _ (by omega) (by omega)⟩,
      ⟨by omega,miss _ (by omega) (by omega)⟩,miss _ (by omega) (by omega),t⟩

private theorem bad_residue (a d : Nat) (h : d%5 ≠ 0)
    (h1 : (a+d)%5 ≠ 1) (h2 : (a+2*d)%5 ≠ 1)
    (h3 : (a+3*d)%5 ≠ 1) (h4 : (a+4*d)%5 ≠ 1) : a%5 = 1 := by
  have finite : (List.range 5).all (fun x => (List.range 5).all (fun y =>
    decide (y ≠ 0 → (x+y)%5 ≠ 1 → (x+2*y)%5 ≠ 1 → (x+3*y)%5 ≠ 1 → (x+4*y)%5 ≠ 1 → x=1))) = true := by decide
  have row := List.all_eq_true.mp finite (a%5) (List.mem_range.mpr (by omega))
  have proof := of_decide_eq_true (List.all_eq_true.mp row (d%5) (List.mem_range.mpr (by omega)))
  apply proof h
  · rwa [← Nat.add_mod]
  · rw [show (a%5+2*(d%5))%5 = (a+2*d)%5 by omega]; exact h2
  · rw [show (a%5+3*(d%5))%5 = (a+3*d)%5 by omega]; exact h3
  · rw [show (a%5+4*(d%5))%5 = (a+4*d)%5 by omega]; exact h4

/-- One missing interior site of the only possible endpoint progression
    suffices. No maximality of the initial set is assumed. -/
theorem endpoints (m : Nat) (s : List Nat) (hm : 0 < m) (ok : Valid m s)
    (gap : 1+3*m ∉ slab s) :
    Valid (5*m+1) (extend m s) ∧ (extend m s).length = 4*s.length+2 := by
  have inside : ∀ y ∈ slab s, 2 ≤ y ∧ y ≤ 5*m ∧ y%5 ≠ 1 ∧ (y+3)/5 ∈ s := by
    intro y hy
    obtain ⟨x,hx,lo,hi⟩ := in_slab hy
    have lim := ok.2.1 x hx
    rw [show (y+3)/5 = x by omega]
    exact ⟨by omega,by omega,by omega,hx⟩
  have edges (y : Nat) (h : y ∈ extend m s) : y=1 ∨ y=5*m+1 ∨ y ∈ slab s := by
    simpa only [extend,List.mem_cons] using h
  have bounds : ∀ y ∈ extend m s, 1 ≤ y ∧ y ≤ 5*m+1 := by
    intro y h
    rcases edges y h with e|e|hy
    · omega
    · omega
    · have b := inside _ hy; omega
  have left : 1 ∉ slab s := fun h => by have := inside _ h; omega
  have right : 5*m+1 ∉ slab s := fun h => by have := inside _ h; omega
  refine ⟨⟨?_,bounds,?_⟩,by simp [extend,slab_size]⟩
  · unfold extend
    rw [List.nodup_cons,List.nodup_cons,List.mem_cons,not_or]
    exact ⟨⟨by omega,left⟩,right,slab_nd s ok.1 fun x h => (ok.2.1 x h).1⟩
  intro a d hd h0 h1 h2 h3 h4 h5
  have lo := bounds _ h0
  have hi := bounds _ h5
  have mid (y : Nat) (h : y ∈ extend m s) (l : 1 < y) (r : y < 5*m+1) : y ∈ slab s := by
    rcases edges _ h with e|e|hy
    · omega
    · omega
    · exact hy
  have b1 := inside _ (mid _ h1 (by omega) (by omega))
  have b2 := inside _ (mid _ h2 (by omega) (by omega))
  have b3 := inside _ (mid _ h3 (by omega) (by omega))
  have b4 := inside _ (mid _ h4 (by omega) (by omega))
  by_cases hh : d%5 = 0
  · have b0 : a ∈ slab s := by
      rcases edges _ h0 with e|e|hy
      · omega
      · omega
      · exact hy
    have b5 : a+5*d ∈ slab s := by
      rcases edges _ h5 with e|e|hy
      · omega
      · omega
      · exact hy
    apply ok.2.2 ((a+3)/5) (d/5) (by omega) (inside _ b0).2.2.2
    · rw [show (a+3)/5+d/5=(a+d+3)/5 by omega]; exact b1.2.2.2
    · rw [show (a+3)/5+2*(d/5)=(a+2*d+3)/5 by omega]; exact b2.2.2.2
    · rw [show (a+3)/5+3*(d/5)=(a+3*d+3)/5 by omega]; exact b3.2.2.2
    · rw [show (a+3)/5+4*(d/5)=(a+4*d+3)/5 by omega]; exact b4.2.2.2
    · rw [show (a+3)/5+5*(d/5)=(a+5*d+3)/5 by omega]; exact (inside _ b5).2.2.2
  · have rem := bad_residue a d hh b1.2.2.1 b2.2.2.1 b3.2.2.1 b4.2.2.1
    have start : a=1 := by
      rcases edges _ h0 with e|e|hy
      · exact e
      · omega
      · exact False.elim ((inside _ hy).2.2.1 rem)
    have stop : a+5*d=5*m+1 := by
      rcases edges _ h5 with e|e|hy
      · omega
      · exact e
      · have := (inside _ hy).2.2.1; omega
    apply gap
    rw [show 1+3*m = a+3*d by omega]
    exact mid _ h3 (by omega) (by omega)

end Columns
