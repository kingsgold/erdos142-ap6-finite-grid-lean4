import Panels
namespace Rim
open Columns Packed
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

/-- The required sparse-column sites depend on the OTHER free column. -/
def rim (v : Nat) := if v=1 then [131,136] else if v=4 then [136,141] else [131,136,141]

def bans (v i : Nat) : Lines := match v,i with
  | 1,25 => [(124,3),(100,9)]
  | 1,26 => [(130,2),(124,4)]
  | 1,27 => [(134,1),(125,3)]
  | 1,28 => [(134,2),(118,6)]
  | 2,25 => [(125,3),(124,4)]
  | 2,26 => [(130,3),(124,3)]
  | 2,27 => [(134,2),(110,7)]
  | 2,28 => [(139,1),(127,4)]
  | 3,25 => [(125,4),(127,1),(117,6)]
  | 3,26 => [(125,3),(130,2),(133,1),(130,1)]
  | 3,27 => [(135,2),(130,3),(123,4),(131,2)]
  | 4,25 => [(124,3),(128,2),(118,6)]
  | 4,26 => [(134,1),(117,6),(129,3),(132,1)]
  | 4,27 => [(139,1),(136,1),(124,4)]
  | _,_ => []

def finish (v : Nat) : Lines := if v=1 then [(110,7),(75,14),(88,12)] else [(118,6),(75,14)]

def lastSet (v : Nat) := rim v ++ [20,22,23,29].map (point v)

def test (v : Nat) := (targets v).all (fun i =>
    decide (148 < point v i) || (cover v (point v i :: rim v) (bans v i) == low N)) &&
    (decide (3 ≤ v) || (cover v (lastSet v) (finish v) == low N))

theorem verified (v : Nat) (lo : 1 ≤ v) (hi : v < 5) : test v = true := by
  have : v=1 ∨ v=2 ∨ v=3 ∨ v=4 := by omega
  rcases this with rfl|rfl|rfl|rfl <;> decide

theorem forced {V l : List Nat} {v : Nat} (lo : 1≤v) (hi : v<5)
    (f : Free l) (fix : Fixed l v) (tail : rim v ⊆ l) (sub : V ⊆ l)
    (loc : ∀ x ∈ V, x ∈ (List.range 30).map (point v) ∧ x ≤ 148) :
    ∀ i ∈ targets v, point v i ∉ V := by
  have h := verified v lo hi
  simp only [test,Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,decide_eq_true_eq,
    beq_iff_eq] at h
  obtain ⟨first,_⟩ := h
  intro i hi' e
  rcases first i hi' with big|cert
  · have := (loc _ e).2
    omega
  · apply exclude f fix _ cert
    intro x hx
    rcases List.mem_cons.mp hx with rfl|m
    · exact sub e
    · exact tail m

/-- This restriction is independent of the unknown U size. It does not
    require U to contain 1 or 146, nor V to be part of an ordered list. -/
theorem edge_cap {V l : List Nat} {v : Nat} (lo : 1≤v) (hi : v<5)
    (f : Free l) (fix : Fixed l v) (tail : rim v ⊆ l) (sub : V ⊆ l) (nd : V.Nodup)
    (loc : ∀ x ∈ V, x ∈ (List.range 30).map (point v) ∧ x ≤ 148) : V.length ≤ 21 := by
  have h := verified v lo hi
  simp only [test,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  have last := h.2
  have out := forced lo hi f fix tail sub loc
  apply Nat.le_of_not_gt
  intro big
  obtain ⟨long,rows⟩ := dense hi f sub nd big loc out
  rcases last with short|cert
  · omega
  · apply exclude f fix _ cert
    intro x hx
    rcases List.mem_append.mp hx with m|m
    · exact tail m
    obtain ⟨i,hi',rfl⟩ := List.mem_map.mp m
    exact sub (rows i hi')

#print axioms verified
#print axioms edge_cap
end Rim
