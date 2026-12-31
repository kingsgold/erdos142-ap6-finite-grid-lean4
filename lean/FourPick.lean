import Classes
namespace Zero
open Columns Saturation PairCut Tiles
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

/-- At capacity no color can be empty. No assumption on the order of U. -/
private theorem pick {U : List Nat} {bags : Groups} (nd : U.Nodup)
    (full : U.length=bags.length) (sub : U ⊆ bags.flatten) (same : Uniform U bags)
    (g : List Nat) (hg : g∈bags) : ∃ x∈g, x∈U := by
  apply Classical.byContradiction
  intro no
  have cover : U ⊆ (bags.erase g).flatten := by
    intro x hx
    obtain ⟨other,mo,mx⟩ := List.mem_flatten.mp (sub hx)
    have ne : other ≠ g := by intro eq; subst other; exact no ⟨x,mx,hx⟩
    exact List.mem_flatten.mpr ⟨other,(List.mem_erase_of_ne ne).mpr mo,mx⟩
  have unique : Uniform U (bags.erase g) := fun t m => same t (List.mem_of_mem_erase m)
  have n := capacity unique nd cover
  rw [List.length_erase_of_mem hg] at n
  have positive : 0<bags.length := List.length_pos_of_mem hg
  omega

/-- Test all products of one site per color, not just the graph cliques.
    A cross-color obstruction can need three or four points. -/
def only (A B C D : List Nat) (cuts : Groups) :=
  A.all fun a => B.all fun b => C.all fun c => D.all fun d =>
    ([a,b,c,d] == [1,6,11,16]) || cuts.any (fun r => r.all (fun x => [a,b,c,d].contains x))

def NoPinShape : Prop := ∀ {s : List Nat}, Wins22 s → ¬ Tens.Anchored s →
  ∀ x, x ∈ openCol s 0 ↔ x ∈ [1,6,11,16]

theorem restrict4 {A B C D : List Nat} {cuts : Groups}
    (sameColor : layout [A,B,C,D] Tiles.labels=true) (across : only A B C D cuts=true)
    (pass : ∀ {s V}, Tiles.Case s V → Avoid s cuts) : NoPinShape := by
  intro s win zero
  obtain ⟨case2,n,_⟩ := dense_info win
  let U := openCol s 0
  have g := win.1.1
  have sub : U ⊆ s := subCol s 0
  have nd : U.Nodup := List.filter_sublist.nodup g.1
  have pin : ¬ Tens.Anchored U := fun ⟨p,hp,hu⟩ => zero ⟨p,hp,sub hu⟩
  obtain ⟨cover,agree⟩ := select sameColor (Tiles.blocks case2) sub (localCol g 0) pin
  have pickOne := pick nd (show U.length=[A,B,C,D].length from n) cover agree
  obtain ⟨a,ma,ha⟩ := pickOne A (by simp)
  obtain ⟨b,mb,hb⟩ := pickOne B (by simp)
  obtain ⟨c,mc,hc⟩ := pickOne C (by simp)
  obtain ⟨d,md,hd⟩ := pickOne D (by simp)
  have all : [a,b,c,d] ⊆ U := by simp [List.cons_subset,ha,hb,hc,hd]
  have test := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp across a ma) b mb) c mc) d md
  simp only [Bool.or_eq_true,beq_iff_eq,List.any_eq_true,List.all_eq_true,List.contains_iff_mem] at test
  rcases test with eq|⟨r,mr,found⟩
  · rw [eq] at all
    have back := Rim.exact_holes (by decide : [1,6,11,16].Nodup) all (Nat.le_of_eq n)
    exact fun _ => ⟨fun m => back m,fun m => all m⟩
  · exact False.elim (pass case2 _ mr (fun i hi => sub (all (found i hi))))

/-- A pairwise feasible four-clique that does not extend jointly. -/
theorem negative {s V : List Nat} (h : Tiles.Case s V) {cuts : Groups}
    (ok : Avoid s cuts) (key : [6,11,146] ∈ cuts) : ¬ [1,6,11,146] ⊆ s := by
  intro sub
  have _ := h.limit
  exact ok _ key (fun x m => sub (List.mem_cons_of_mem 1 m))

#print axioms restrict4
#print axioms negative
end Zero
