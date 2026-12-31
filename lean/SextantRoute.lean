import SextantMeter

namespace Sextant
open Columns Saturation PairCut Tiles
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

def Limit (v : Nat) : Prop := ∀ {l U V : List Nat}, Free l → Frame v l → U ⊆ l → V ⊆ l →
  U.Nodup → V.Nodup → Loc U (sparse v) → Loc V v → 21≤V.length → U.length≤5

def height (v : Nat) := if v=3 then 30 else 29

def layout (v : Nat) (bags labels : Groups) :=
  (List.range (height v)).all (fun i =>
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
    have legal : i ∈ List.range (height v) := by
      by_cases e : v=3
      · simpa [height,e] using hi
      · simp [point,sparse,e] at lim
        simp [height,e]
        omega
    rcases tbl.1 i legal with m|b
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

theorem five {v : Nat} {bags labels : Groups} (hv : v<5) (tbl : layout v bags labels=true)
    (length : bags.length=5) (pass : ∀ {l V}, Wide v l V → Avoid l labels) : Limit v := by
  intro l U V f fx su sv du dv lu lv n
  obtain ⟨cover,same⟩ := select tbl (pass (wide hv f fx sv dv lv n)) su lu
  exact Nat.le_trans (Zero.capacity same du cover) (Nat.le_of_eq length)

theorem conditional {v : Nat} (hv : v<5) {core : List Nat} {labels : Groups}
    (pass : ∀ {l V}, Wide v l V → Avoid l labels)
    (block : core∈labels)
    (palette : ∀ t∈core, ∃ bags, bags.length=5 ∧ layout v bags ([t]::labels)=true) :
    Limit v := by
  intro l U V f fx su sv du dv lu lv n
  have clear := pass (wide hv f fx sv dv lv n)
  have absent : ∃ t∈core, t∉l := by
    apply Classical.byContradiction
    intro no
    exact clear _ block (fun t m => Classical.byContradiction (fun miss => no ⟨t,m,miss⟩))
  obtain ⟨t,ht,miss⟩ := absent
  obtain ⟨bags,len,layout⟩ := palette t ht
  have good : Avoid l ([t]::labels) := by
    intro r mr
    rcases List.mem_cons.mp mr with rfl|m
    · exact fun sub => miss (sub (by simp))
    · exact clear _ m
  obtain ⟨cover,same⟩ := select layout good su lu
  exact Nat.le_trans (Zero.capacity same du cover) (Nat.le_of_eq len)

def Finish := ∀ v, v<5 → Limit v

#print axioms select
#print axioms five
#print axioms conditional
end Sextant
