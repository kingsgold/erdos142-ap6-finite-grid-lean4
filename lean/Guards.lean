import SextantRoute

namespace Sextant
open Columns Tiles
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

/-- When p is already present a forbidden p::tail forbids tail.
    If it is absent we gain [p] instead, without conditioning the other labels. -/
def release (p : Nat) (labels : Groups) := labels ++
  (labels.filter (fun r => r.head? == some p)).map List.tail

theorem present {p : Nat} {l : List Nat} {labels : Groups}
    (a : Avoid l labels) (m : p∈l) : Avoid l (release p labels) := by
  intro r hr
  rcases List.mem_append.mp hr with h|h
  · exact a _ h
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
  obtain ⟨h0,h1⟩ := List.mem_filter.mp hz
  cases z with
  | nil => simp at h1
  | cons x t =>
    simp at h1
    subst x
    exact fun sub => a _ h0 (List.cons_subset.mpr ⟨m,sub⟩)

def certify (v : Nat) : List Nat → List Groups → Groups → Bool
  | [],[g],labels => g.length==5 && layout v g labels
  | p::ps,g::gs,labels => (g.length==5 && layout v g (release p labels)) &&
      certify v ps gs ([p]::labels)
  | _,_,_ => false

private theorem applyTable {v : Nat} {l U : List Nat} {g labels : Groups}
    (h : (g.length==5 && layout v g labels)=true) (a : Avoid l labels)
    (su : U ⊆ l) (du : U.Nodup) (lu : PairCut.Loc U (sparse v)) : U.length≤5 := by
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨cover,same⟩ := select h.2 a su lu
  exact Nat.le_trans (Zero.capacity same du cover) (Nat.le_of_eq h.1)

theorem dispatch {v : Nat} {l U : List Nat} {labels : Groups} {ps : List Nat} {gs : List Groups}
    (ok : certify v ps gs labels=true) (a : Avoid l labels)
    (su : U ⊆ l) (du : U.Nodup) (lu : PairCut.Loc U (sparse v)) : U.length≤5 := by
  induction ps generalizing labels gs with
  | nil =>
    cases gs with
    | nil => simp [certify] at ok
    | cons g rest =>
      cases rest with
      | nil => exact applyTable (g:=g) ok a su du lu
      | cons => simp [certify] at ok
  | cons p ps ih =>
    cases gs with
    | nil => simp [certify] at ok
    | cons g rest =>
      rw [certify,Bool.and_eq_true] at ok
      by_cases h : p∈l
      · exact applyTable ok.1 (present a h) su du lu
      · apply ih ok.2
        intro r m
        rcases List.mem_cons.mp m with rfl|mem
        · exact fun sub => h (sub (by simp))
        · exact a _ mem

theorem guarded {v : Nat} (hv : v<5) {ps : List Nat} {gs : List Groups} {labels : Groups}
    (ok : certify v ps gs labels=true) (pass : ∀ {l V}, Wide v l V → Avoid l labels) : Limit v := by
  intro l U V f fx su sv du dv lu lv n
  exact dispatch ok (pass (wide hv f fx sv dv lv n)) su du lu

#print axioms present
#print axioms dispatch
#print axioms guarded
end Sextant
