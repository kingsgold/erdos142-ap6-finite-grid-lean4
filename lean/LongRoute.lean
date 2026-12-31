import Eleventh

namespace Eleven
open Columns Saturation PairCut Tiles
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

def Limit (v : Nat) : Prop := ∀ {l U V : List Nat}, Free l → Frame v l → U ⊆ l → V ⊆ l →
  U.Nodup → V.Nodup → Loc U (sparse v) → Loc V v → 20≤V.length → U.length≤6

def layout (v : Nat) (bags labels : Groups) :=
  (List.range 30).all (fun i =>
    bags.flatten.contains (point (sparse v) i) ||
    labels.contains [point (sparse v) i]) &&
  bags.all fun g => g.all fun x => g.all fun y =>
    decide (y≤x) || labels.contains [x,y]

theorem select {v : Nat} {bags labels : Groups} {l U : List Nat}
    (tbl : layout v bags labels=true) (ok : Avoid l labels) (sub : U ⊆ l)
    (loc : Loc U (sparse v)) :
    U ⊆ bags.flatten ∧ Zero.Uniform U bags := by
  simp only [layout,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.contains_iff_mem] at tbl
  constructor
  · intro x hx
    obtain ⟨mem,lim⟩ := loc x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
    rcases tbl.1 i hi with m|b
    · exact m
    · exact False.elim (ok _ b (by simp [List.cons_subset,sub hx]))
  have no (g) (hg : g∈bags) (x) (mx : x∈g) (y) (myy : y∈g)
      (hx : x∈U) (hy : y∈U) (lt : x<y) : False := by
    rcases tbl.2 g hg x mx y myy with le|b
    · omega
    · exact ok _ b (by simp [List.cons_subset,sub hx,sub hy])
  intro g hg x mx y myy hx hy
  exact Nat.le_antisymm (Nat.le_of_not_gt (no _ hg y myy x mx hy hx))
    (Nat.le_of_not_gt (no _ hg x mx y myy hx hy))

def Finish := ∀ v, v<3 → Limit v

/-- The two subtrees are reached under different membership assumptions.
    A label beginning with x loses x only in the present subtree. -/
inductive Cases where
  | leaf (bags : Groups)
  | split (x : Nat) (yes no : Cases)

def certify (v : Nat) : Cases → Groups → Bool
  | .leaf bags, labels => bags.length==6 && layout v bags labels
  | .split x yes no, labels => certify v yes (Sextant.release x labels) &&
      certify v no ([x]::labels)

theorem dispatch {v : Nat} {l U : List Nat} {labels : Groups} {tree : Cases}
    (ok : certify v tree labels=true) (a : Avoid l labels)
    (su : U ⊆ l) (du : U.Nodup) (lu : Loc U (sparse v)) : U.length≤6 := by
  induction tree generalizing labels with
  | leaf bags =>
    simp only [certify,Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨cover,same⟩ := select ok.2 a su lu
    exact Nat.le_trans (Zero.capacity same du cover) (Nat.le_of_eq ok.1)
  | split x yes no ih jh =>
    rw [certify,Bool.and_eq_true] at ok
    by_cases h : x∈l
    · exact ih ok.1 (Sextant.present a h)
    · apply jh ok.2
      intro r m
      rcases List.mem_cons.mp m with rfl|mem
      · exact fun sub => h (sub (by simp))
      · exact a _ mem

theorem guarded {v : Nat} (hv : v<3) {tree : Cases} {labels : Groups}
    (ok : certify v tree labels=true) (pass : ∀ {l V}, Wide v l V → Avoid l labels) : Limit v := by
  intro l U V f fx su sv du dv lu lv n
  exact dispatch ok (pass (wide hv f fx sv dv lv n)) su du lu

#print axioms select
#print axioms dispatch
#print axioms guarded
end Eleven
