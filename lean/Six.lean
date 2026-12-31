import Edge
import Sieve
namespace Rim
open Columns Packed
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

def rim6 (v : Nat) := if v=2 then rim v else (if v=4 then 131 else 126)::rim v

def cases6 (v : Nat) : List (List Nat × Lines) := match v with
  | 1 => [([16,23],[(110,7),(38,22)]),
          ([18,23],[(110,7),(58,17)]),
          ([16,18],[(58,17),(38,22)])]
  | 2 => [([23,29],[(118,6),(100,9)]),
          ([23,24],[(100,9),(117,6)]),
          ([17,20,22,24,29],[(88,12),(75,14),(95,9),(99,8)])]
  | 3 => [([22,28],[(140,1),(132,3),(110,4)]),
          ([21,22,23],[(58,17),(105,7),(78,12),(110,4),(100,9)]),
          ([21,28],[(140,1),(132,3),(100,9)])]
  | 4 => [([19,22,28],[(137,2),(133,3),(108,7),(100,9)]),
          ([21,22,23,24],[(104,8),(108,7),(123,2),(103,7),(122,3)]),
          ([19,24,28],[(137,2),(133,3),(100,9),(123,2)])]
  | _ => []

def checkLines (v : Nat) := (cases6 v).all fun p =>
  (p.1.all fun i => decide (i<30)) && (cover v (rim6 v ++ p.1.map (point v)) p.2 == low N)

theorem lines6 (v : Nat) (lo : 1≤v) (hi : v<5) : checkLines v = true := by
  have : v=1 ∨ v=2 ∨ v=3 ∨ v=4 := by omega
  rcases this with rfl|rfl|rfl|rfl <;> decide

theorem rows6 (v : Nat) (lo : 1≤v) (hi : v<5) : Sieve.verified v ((cases6 v).map Prod.fst) := by
  have : v=1 ∨ v=2 ∨ v=3 ∨ v=4 := by omega
  unfold Sieve.verified
  rcases this with rfl|rfl|rfl|rfl <;> decide

theorem edge6 {V l : List Nat} {v : Nat} (lo : 1≤v) (hi : v<5)
    (f : Free l) (fix : Fixed l v) (tail : rim6 v ⊆ l) (sub : V ⊆ l) (nd : V.Nodup)
    (loc : ∀ x ∈ V, x ∈ (List.range 30).map (point v) ∧ x ≤ 148) : V.length ≤ 20 := by
  have old : rim v ⊆ l := by
    unfold rim6 at tail
    split at tail
    · exact tail
    · exact fun _ m => tail (List.mem_cons_of_mem _ m)
  have out := forced lo hi f fix old sub loc
  obtain ⟨ht,n,forcedRows⟩ := budget hi f sub nd loc out
  have rules := lines6 v lo hi
  simp only [checkLines,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at rules
  have bounds : ∀ key ∈ (cases6 v).map Prod.fst, ∀ i ∈ key, i<30 := by
    intro key mem
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp mem
    exact (rules p hp).1
  apply Nat.le_of_not_gt
  intro big
  obtain ⟨key,hk,active⟩ := Sieve.obtain_key (rows6 v lo hi) bounds ht (by omega) forcedRows
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hk
  apply exclude f fix _ (rules p hp).2
  intro x hx
  rcases List.mem_append.mp hx with m|m
  · exact tail m
  obtain ⟨i,mi,rfl⟩ := List.mem_map.mp m
  exact sub (active i mi)

#print axioms lines6
#print axioms rows6
#print axioms edge6
end Rim
