import Domain
namespace Columns
open Saturation
set_option maxHeartbeats 1000000

def point (r i : Nat) := 1+r+5*i

def holes (s : List Nat) (r : Nat) := (List.range 30).filter (fun i => point r i ∉ s)

theorem hmem (s : List Nat) (r i : Nat) : i ∈ holes s r ↔ i < 30 ∧ point r i ∉ s := by
  simp [holes]

private theorem partition (l : List Nat) (p : Nat → Bool) :
    (l.filter p).length + (l.filter fun i => !p i).length = l.length := by
  induction l with
  | nil => rfl
  | cons x l ih => cases hx : p x <;> simp [hx] <;> omega

theorem count (s : List Nat) (h : Good s) (r : Nat) :
    column s r + (holes s r).length ≤ 30 := by
  let q := fun i => decide (point r i ∉ s)
  let occ := (List.range 30).filter fun i => !q i
  have sub : (s.filter fun x => (x-1)%5 == r) ⊆ occ.map (point r) := by
    intro x hx
    obtain ⟨m, e⟩ := List.mem_filter.mp hx
    have hr := beq_iff_eq.mp e
    have lim := h.2.1 _ m
    have eq : point r ((x-1)/5) = x := by unfold point; omega
    refine List.mem_map.mpr ⟨(x-1)/5, List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), ?_⟩, eq⟩
    simp [q, eq, m]
  have le := (List.filter_sublist.nodup h.1).length_le_of_subset sub
  rw [List.length_map] at le
  have len : (holes s r).length + occ.length = 30 := by
    have len := partition (List.range 30) q
    rw [List.length_range] at len
    exact len
  unfold column
  omega

theorem hits_col (s : List Nat) (h : Good s) (r : Nat) : hits (holes s r) := by
  intro d hd _ a endpt
  simp only [hmem]
  apply Classical.byContradiction
  intro bad
  have m0 : point r (a) ∈ s := by
    apply Classical.byContradiction
    intro no
    exact bad (Or.inl ⟨by omega,no⟩)
  have m1 : point r (a+d) ∈ s := by
    apply Classical.byContradiction
    intro no
    exact bad (Or.inr (Or.inl ⟨by omega,no⟩))
  have m2 : point r (a+2*d) ∈ s := by
    apply Classical.byContradiction
    intro no
    exact bad (Or.inr (Or.inr (Or.inl ⟨by omega,no⟩)))
  have m3 : point r (a+3*d) ∈ s := by
    apply Classical.byContradiction
    intro no
    exact bad (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,no⟩))))
  have m4 : point r (a+4*d) ∈ s := by
    apply Classical.byContradiction
    intro no
    exact bad (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,no⟩)))))
  have m5 : point r (a+5*d) ∈ s := by
    apply Classical.byContradiction
    intro no
    exact bad (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨by omega,no⟩))))))
  exact h.2.2 (point r a) (5*d) (by omega) m0
    (by rw [show point r a + 5*d = point r (a+d) by unfold point; omega]; exact m1)
    (by rw [show point r a + 2*(5*d) = point r (a+2*d) by unfold point; omega]; exact m2)
    (by rw [show point r a + 3*(5*d) = point r (a+3*d) by unfold point; omega]; exact m3)
    (by rw [show point r a + 4*(5*d) = point r (a+4*d) by unfold point; omega]; exact m4)
    (by rw [show point r a + 5*(5*d) = point r (a+5*d) by unfold point; omega]; exact m5)

def Represents (s : List Nat) (r m : Nat) :=
  ∀ i, i < 30 → (m.testBit i = true ↔ point r i ∈ s)

theorem hot (cert : Slices) (s : List Nat) (h : Good s) (r : Nat) (hs : 23 ≤ column s r) :
    column s r = 23 ∧ ∃ m ∈ bank, Represents s r m := by
  have sz := count s h r
  obtain ⟨m,hm,sub⟩ := cover cert (holes s r) (fun i hi => ((hmem ..).mp hi).1)
    (hits_col s h r) (by omega)
  have nd : (zeros m).Nodup := List.filter_sublist.nodup List.nodup_range
  have eq := bank_size _ hm
  have le := nd.length_le_of_subset sub
  refine ⟨by omega, m,hm,fun i hi => ?_⟩
  constructor
  · intro b
    apply Classical.byContradiction
    intro no
    have nd' : (i::zeros m).Nodup := List.nodup_cons.mpr ⟨by simp [zeros,b],nd⟩
    have bound := nd'.length_le_of_subset (l₂ := holes s r) (by
      intro x hx
      rcases List.mem_cons.mp hx with e|mem
      · rw [e]; exact (hmem ..).mpr ⟨hi,no⟩
      · exact sub mem)
    rw [List.length_cons] at bound
    omega
  · intro yes
    apply Classical.byContradiction
    intro b
    have bit : m.testBit i = false := by
      cases hp : m.testBit i
      · rfl
      · exact False.elim (b hp)
    have mem : i ∈ zeros m := by simp [zeros,hi,bit]
    exact ((hmem ..).mp (sub mem)).2 yes

theorem cap (cert : Slices) (s : List Nat) (h : Good s) (r : Nat) : column s r ≤ 23 := by
  by_cases big : 23 ≤ column s r
  · exact Nat.le_of_eq (hot cert s h r big).1
  · omega

theorem domain_of (cert : Slices) : DomainCheck := by
  intro s h z hz
  simp only [profile, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl <;> exact cap cert s h _
end Columns
