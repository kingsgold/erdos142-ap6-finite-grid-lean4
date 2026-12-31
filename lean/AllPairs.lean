import AfterSix

namespace Sextant
open Columns Saturation PairCut
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

def Dense (u v : Nat) (s : List Nat) := Good s ∧ 21≤column s v ∧
  ∀ z, z<5 → z≠u → z≠v → column s z=23

def At (u v : Nat) := ∀ s, Dense u v s → column s u≤5

theorem project (done : Finish) {v : Nat} (hv : v<5) : At (sparse v) v := by
  intro s d
  have fx : Frame v s := by
    intro c hi ne nv
    obtain ⟨m,mem,rep⟩ := hot_columns s d.1 c (d.2.2 c hi ne nv)
    refine ⟨m,mem,?_⟩
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    have b := List.mem_filter.mp hy
    exact (rep y (List.mem_range.mp b.1)).mp b.2
  have nd (z) : (openCol s z).Nodup := List.filter_sublist.nodup d.1.1
  exact done v hv d.1.2.2 fx (Zero.subCol s (sparse v)) (Zero.subCol s v)
    (nd (sparse v)) (nd v) (Zero.localCol d.1 _) (Zero.localCol d.1 v) d.2.1

theorem first {v : Nat} (lo : 1≤v) (hi : v<5) : At 0 v := by
  intro s d
  have fx : Rim.Fixed s v := by
    intro c pos hc nv
    obtain ⟨m,mem,rep⟩ := hot_columns s d.1 c (d.2.2 c hc (by omega) nv)
    refine ⟨m,mem,?_⟩
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    have b := List.mem_filter.mp hy
    exact (rep y (List.mem_range.mp b.1)).mp b.2
  have nd (z) : (openCol s z).Nodup := List.filter_sublist.nodup d.1.1
  exact Decade.zero lo hi d.1.2.2 fx (Zero.subCol s 0) (Zero.subCol s v)
    (nd 0) (nd v) (Zero.localCol d.1 0) (Zero.localCol d.1 v) d.2.1

private theorem reverse {c : Nat} (h : c<5) : mc (mc c)=c := by
  have : c=0 ∨ c=1 ∨ c=2 ∨ c=3 ∨ c=4 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl <;> decide

theorem reflected {u v : Nat} (hu : u<5) (hv : v<5) (cut : At (mc u) (mc v)) : At u v := by
  intro s d
  have other : Dense (mc u) (mc v) (s.map mirror) := by
    refine ⟨reflect_good d.1,?_,?_⟩
    · rw [reflect_col d.1.2.1 v hv]; exact d.2.1
    intro z hz ne nv
    have q := reflect_col d.1.2.1 (mc z) (Nat.mod_lt _ (by decide))
    rw [reverse hz] at q
    rw [q]
    apply d.2.2 _ (Nat.mod_lt _ (by decide))
    · exact fun eq => ne ((reverse hz).symm.trans (congrArg mc eq))
    · exact fun eq => nv ((reverse hz).symm.trans (congrArg mc eq))
  have h := cut _ other
  rw [reflect_col d.1.2.1 u hu] at h
  exact h

theorem pairs_if (done : Finish) {u v : Nat} (hu : u<5) (hv : v<5) (ne : u≠v) : At u v := by
  have middle : At 1 0 := fun s d => (Decade.partners (v:=0) (by unfold Decade.Valid; decide) d).1
  have three {z : Nat} (hi : z<5) (nz : 3≠z) : At 3 z := by
    have h := project done hi
    simpa [sparse,Ne.symm nz] using h
  have cases : u=0 ∨ u=1 ∨ u=2 ∨ u=3 ∨ u=4 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl
  · exact first (by omega) hv
  · have : v=0 ∨ v=2 ∨ v=3 ∨ v=4 := by omega
    rcases this with rfl|rfl|rfl|rfl
    · exact middle
    · exact reflected hu hv middle
    · exact project done hv
    · exact reflected hu hv (project (v:=3) done (by decide))
  · apply reflected hu hv
    change At 0 (mc v)
    exact first (by unfold mc; omega) (Nat.mod_lt _ (by decide))
  · exact three hv ne
  · apply reflected hu hv
    change At 3 (mc v)
    exact three (Nat.mod_lt _ (by decide)) (by unfold mc; omega)

theorem upper_if (done : Finish) {u v : Nat} (hu : u<5) (hv : v<5) (ne : u≠v)
    {s : List Nat} (d : Dense u v s) : s.length≤95 :=
  Trays.sharp.1 s ⟨d.1,u,hu,pairs_if done hu hv ne s d⟩

#print axioms project
#print axioms first
#print axioms reflected
#print axioms pairs_if
#print axioms upper_if
end Sextant
