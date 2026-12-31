import Columns

/- A rigidity lemma for a 22-point column. All positions here are zero-based
   row numbers. There is no assumption about its three saturated neighbours. -/
namespace Rim
open Columns Saturation
set_option maxHeartbeats 1200000

def tailRow (v : Nat) := if v < 3 then 28 else 29

def targets (v : Nat) := [25,26,27,tailRow v]

theorem blockHole {H : List Nat} (g : hits H) (i : Nat) (hi : i+5<30) :
    ∃ x ∈ H, i ≤ x ∧ x < i+6 := by
  rcases g 1 (by decide) (by decide) i hi with h|h|h|h|h|h <;> exact ⟨_,h,by omega⟩

/-- In adjacent blocks of six with only one hole each, the distance
    between the holes is at most five: stride two rules out distance six. -/
private theorem gap {H : List Nat} (g : hits H) (t x y : Nat) (room : t+11<30)
    (a : t ≤ x ∧ x<t+6) (b : t+6 ≤ y ∧ y<t+12)
    (only : ∀ z ∈ H, t ≤ z → z<t+12 → z=x ∨ z=y) : y ≤ x+5 := by
  obtain ⟨u,h,lo,hi⟩ := blockHole g (x+1) (by omega)
  have d := only u h (by omega) (by omega)
  have k : y ≤ x+6 := by omega
  by_cases e : y=x+6
  · let z := t+1-((x-t)%2)
    have a0 : t ≤ z ∧ z ≤ t+1 := by unfold z; omega
    have ne : z%2 ≠ x%2 := by unfold z; omega
    have miss {w : Nat} (hw : w ∈ H) (lo : t ≤ w) (hi : w<t+12) (step : w%2=z%2) : False := by
      have := only w hw lo hi
      omega
    rcases g 2 (by decide) (by decide) z (by omega) with m|m|m|m|m|m <;>
      exact False.elim (miss m (by omega) (by omega) (by omega))
  · omega

theorem exact_holes {D H : List Nat} (nd : D.Nodup) (sub : D ⊆ H)
    (sz : H.length ≤ D.length) : H ⊆ D := by
  intro x hx
  apply Classical.byContradiction
  intro no
  have unique := List.nodup_cons.mpr ⟨no,nd⟩
  have := unique.length_le_of_subset (l₂:=H) (by
    intro z hz
    rcases List.mem_cons.mp hz with rfl|m
    · exact hx
    · exact sub m)
  rw [List.length_cons] at this
  omega

/-- These four forced holes leave only the long-column case. Four more
    holes must then be at 4,9,14,19; only the stated consequences are needed. -/
theorem rigid {H : List Nat} {v : Nat} (g : hits H) (budget : H.length ≤ 8)
    (forced : targets v ⊆ H) : v < 3 ∧ 20 ∉ H ∧ 22 ∉ H ∧ 23 ∉ H ∧ 29 ∉ H := by
  obtain ⟨a,ma,ha⟩ := blockHole g 0 (by decide)
  obtain ⟨b,mb,hb⟩ := blockHole g 6 (by decide)
  obtain ⟨c,mc,hc⟩ := blockHole g 12 (by decide)
  obtain ⟨d,md,hd⟩ := blockHole g 18 (by decide)
  have last : (v<3 ∧ tailRow v = 28) ∨ (3≤v ∧ tailRow v=29) := by
    unfold tailRow; split <;> omega
  have cover : H ⊆ [a,b,c,d,25,26,27,tailRow v] := by
    apply exact_holes _ _ budget
    · simp [List.nodup_cons]
      omega
    · intro i hi
      change i ∈ a::b::c::d::targets v at hi
      simp only [List.mem_cons] at hi
      rcases hi with rfl|rfl|rfl|rfl|m <;> first | assumption | exact forced m
  have pos {z : Nat} (hz : z ∈ H) :
      z=a ∨ z=b ∨ z=c ∨ z=d ∨ z=25 ∨ z=26 ∨ z=27 ∨ z=tailRow v := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using cover hz
  have ab := gap g 0 a b (by decide) ha hb (by intro z hz lo hi; have := pos hz; omega)
  have bc := gap g 6 b c (by decide) hb hc (by intro z hz lo hi; have := pos hz; omega)
  have cd := gap g 12 c d (by decide) hc hd (by intro z hz lo hi; have := pos hz; omega)
  have endpt : d ≥ 19 := by
    obtain ⟨z,hz,lo,hi⟩ := blockHole g 19 (by decide)
    have := pos hz
    omega
  have long : v<3 := by
    rcases g 5 (by decide) (by decide) 3 (by decide) with m|m|m|m|m|m <;> have := pos m <;> omega
  have ld : d ≤ 19 := by
    rcases g 5 (by decide) (by decide) 4 (by decide) with m|m|m|m|m|m <;> have := pos m <;> omega
  refine ⟨long,?_,?_,?_,?_⟩ <;> intro m <;> have := pos m <;> omega

/-- A list in a single column need not be sorted. -/
theorem budget {V l : List Nat} {v : Nat} (hv : v<5) (f : Free l) (sub : V ⊆ l)
    (nd : V.Nodup)
    (loc : ∀ x ∈ V, x ∈ (List.range 30).map (point v) ∧ x ≤ 148)
    (out : ∀ i ∈ targets v, point v i ∉ V) :
    hits (holes V v) ∧ V.length + (holes V v).length ≤ 30 ∧ targets v ⊆ holes V v := by
  have bound (x : Nat) (m : x ∈ V) : 1 ≤ x ∧ x ≤ 148 ∧ (x-1)%5=v := by
    obtain ⟨h,b⟩ := loc x m
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    unfold point at *; omega
  have ok : Good V := by
    refine ⟨nd,fun x m => ⟨(bound x m).1,(bound x m).2.1⟩,?_⟩
    intro a d hd h0 h1 h2 h3 h4 h5
    exact f a d hd (sub h0) (sub h1) (sub h2) (sub h3) (sub h4) (sub h5)
  have n := Columns.count V ok v
  have eq : column V v = V.length := by
    unfold column
    rw [List.filter_eq_self.mpr (fun x hx => beq_iff_eq.mpr (bound x hx).2.2)]
  have cover : targets v ⊆ holes V v := by
    intro i hi
    refine (hmem ..).mpr ⟨?_,out i hi⟩
    simp [targets,tailRow] at hi
    split at hi <;> omega
  exact ⟨hits_col V ok v,by omega,cover⟩

theorem dense {V l : List Nat} {v : Nat} (hv : v<5) (f : Free l) (sub : V ⊆ l)
    (nd : V.Nodup) (sz : 22 ≤ V.length)
    (loc : ∀ x ∈ V, x ∈ (List.range 30).map (point v) ∧ x ≤ 148)
    (out : ∀ i ∈ targets v, point v i ∉ V) :
    v<3 ∧ ∀ i ∈ [20,22,23,29], point v i ∈ V := by
  obtain ⟨ht,n,cover⟩ := budget hv f sub nd loc out
  obtain ⟨long,m20,m22,m23,m29⟩ := rigid ht (by omega) cover
  refine ⟨long,?_⟩
  intro i hi
  apply Classical.byContradiction
  intro no
  simp at hi
  have m := (hmem V v i).mpr ⟨by omega,no⟩
  rcases hi with rfl|rfl|rfl|rfl <;> contradiction

#print axioms rigid
#print axioms dense
end Rim
