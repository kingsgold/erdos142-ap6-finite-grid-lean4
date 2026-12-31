import MidMargin

namespace Middle
open Columns Saturation PairCut
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

/- A residual list need not itself be good. Clip it to the interval and
   forget repetitions, preserving the flexible lists and every fixed mask. -/
private def actual (l : List Nat) := (List.range 149).filter (fun x => decide (0 < x ∧ x ∈ l))

private theorem mem {x : Nat} {l : List Nat} : x ∈ actual l ↔ x<149 ∧ 0<x ∧ x∈l := by
  simp [actual]

private theorem good {l : List Nat} (f : Free l) : Good (actual l) := by
  have sub : actual l ⊆ l := fun _ h => (mem.mp h).2.2
  refine ⟨List.filter_sublist.nodup List.nodup_range,?_,?_⟩
  · intro x hx
    have := mem.mp hx
    omega
  intro a d hd h0 h1 h2 h3 h4 h5
  exact f a d hd (sub h0) (sub h1) (sub h2) (sub h3) (sub h4) (sub h5)

private theorem lower {r : Nat} {l w : List Nat} (hr : r<5) (nd : w.Nodup)
    (loc : Loc w r) (sub : w ⊆ l) : w.length ≤ column (actual l) r := by
  apply nd.length_le_of_subset (l₂ := openCol (actual l) r)
  intro x hx
  have ml := sub hx
  obtain ⟨m,lim⟩ := loc x hx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
  rw [openCol,List.mem_filter,mem,beq_iff_eq]
  unfold point at *
  exact ⟨⟨by omega,by omega,ml⟩,by omega⟩

private theorem mask {c m : Nat} (hi : c<5) (ma : m∈allowed c) :
    (sites c m).length=23 ∧ (sites c m).Nodup ∧ Loc (sites c m) c := by
  have check : (List.range 5).all (fun z => (allowed z).all (fun b =>
      (sites z b).length == 23 && decide (sites z b).Nodup && (sites z b).all (· ≤ 148))) = true := by
    decide +kernel
  have cert := List.all_eq_true.mp (List.all_eq_true.mp check c (List.mem_range.mpr hi)) m ma
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true] at cert
  refine ⟨cert.1.1,cert.1.2,?_⟩
  intro x hx
  refine ⟨?_,cert.2 x hx⟩
  obtain ⟨i,h,rfl⟩ := List.mem_map.mp hx
  exact List.mem_map.mpr ⟨i,(List.mem_filter.mp h).1,rfl⟩

theorem lift {v : Nat} (hv : v<5) (cut : At v) : Limit v 3 := by
  intro l U V f fx su sv du dv lu lv n
  have g := good f
  have d : Dense v (actual l) := by
    refine ⟨g,Nat.le_trans n (lower hv dv lv sv),?_⟩
    intro z hi ne nv
    obtain ⟨m,ma,sub⟩ := fx z hi ne nv
    obtain ⟨len,nd,locality⟩ := mask hi ma
    have enough := lower hi nd locality sub
    rw [len] at enough
    exact Nat.le_antisymm (cap allSlices _ g z) enough
  exact Nat.le_trans (lower (by decide) du lu su) (cut _ d).1

/-- A k=5 remainder can only have u=3 in the oriented list. -/
theorem last_direction {u v : Nat} (hu : u<5) (hv : v<5) (ne : u≠v) (orient : oriented u v)
    (a : u=0 → v=1 → False) (b : u=0 → v=2 → False)
    (c : u=0 → v=3 → False) (d : u=0 → v=4 → False)
    (e : u=1 → v=0 → False) (f : u=1 → v=3 → False) : u=3 := by
  have possible : u=0 ∨ (u=1 ∧ (v=0 ∨ v=3)) ∨ u=3 := by
    have check : (List.range 5).all (fun i => (List.range 5).all (fun j =>
      decide (i=j ∨ ¬(i < mc i ∨ (i = mc i ∧ j < mc j)) ∨
        i=0 ∨ (i=1 ∧ (j=0 ∨ j=3)) ∨ i=3)))=true := by decide
    have z := List.all_eq_true.mp (List.all_eq_true.mp check u (List.mem_range.mpr hu)) v (List.mem_range.mpr hv)
    exact ((of_decide_eq_true z).resolve_left ne).resolve_left (fun h => h orient)
  rcases possible with z|⟨z,t|t⟩|z
  · have h : v=1 ∨ v=2 ∨ v=3 ∨ v=4 := by omega
    exact False.elim (h.elim (a z) (fun h => h.elim (b z) (fun h => h.elim (c z) (d z))))
  · exact False.elim (e z t)
  · exact False.elim (f z t)
  · exact z

#print axioms lift
#print axioms last_direction
end Middle
