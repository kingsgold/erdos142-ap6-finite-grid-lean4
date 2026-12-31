import Margin

namespace Third
open Columns Saturation PairCut
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096

/-- Column 0 and its actual reflected partner, column 2. -/
def Border (s : List Nat) := Good s ∧ s.length=95 ∧ (column s 0≤4 ∨ column s 2≤4)

def tickets : List (Bool × Nat) :=
  Zero.allPhotos.map (fun m => (false,m)) ++ Zero.allPhotos.map (fun m => (true,m))

def showSet (p : Bool × Nat) := if p.1 then (photo p.2).map mirror else photo p.2

def Census : Prop := tickets.Nodup ∧ tickets.length=74 ∧
  (∀ p∈tickets, Border (showSet p)) ∧
  (∀ p∈tickets, ∀ q∈tickets, Same (showSet p) (showSet q) → p=q) ∧
  (∀ s, Border s → ∃ p∈tickets, Same s (showSet p))

theorem floors_if (cut : Limit 3) {s : List Nat} (g : Good s) (n : 96≤s.length) :
    s.length ≤ column s 0 + 90 ∧ s.length ≤ column s 2 + 90 := by
  have len : (s.map mirror).length = s.length := by simp
  have other := left_floor cut (reflect_good g) (by omega)
  have flipped : column (s.map mirror) 0 = column s 2 := reflect_col g.2.1 2 (by decide)
  exact ⟨left_floor cut g n,by omega⟩

private theorem liftSame {s t : List Nat} (same : Same s t) : Same (s.map mirror) (t.map mirror) := by
  intro x
  simp only [List.mem_map]
  constructor
  · rintro ⟨i,m,e⟩; exact ⟨i,(same i).mp m,e⟩
  · rintro ⟨i,m,e⟩; exact ⟨i,(same i).mpr m,e⟩

private theorem twice {s : List Nat} (g : Good s) : (s.map mirror).map mirror=s := by
  have range := g.2.1
  clear g
  induction s with
  | nil => rfl
  | cons x xs ih =>
    have := range x (by simp)
    have inv : mirror (mirror x)=x := by unfold mirror; omega
    rw [List.map_cons,List.map_cons,inv,ih (fun y m => range y (List.mem_cons_of_mem x m))]

private theorem cross {s t : List Nat} (a : Zero.Wins22 s) (b : Zero.Wins22 t)
    (same : Same s (t.map mirror)) : False := by
  have nd : (openCol (t.map mirror) 0).Nodup := List.filter_sublist.nodup (reflect_good b.1.1).1
  have sub : openCol (t.map mirror) 0 ⊆ openCol s 0 := by
    intro x hx
    obtain ⟨m,h⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨(same x).mpr m,h⟩
  have le : column (t.map mirror) 0 ≤ column s 0 := nd.length_le_of_subset sub
  have flip : column (t.map mirror) 0 = column t 2 := reflect_col b.1.1.2.1 2 (by decide)
  have x := (Zero.dense_info a).2.1
  have y := (Zero.dense_info b).2.2
  omega

private theorem member (b : Bool) (m : Nat) : (b,m)∈tickets ↔ m∈Zero.allPhotos := by
  cases b <;> simp [tickets]

theorem census_if (cut : Limit 3) : Census := by
  obtain ⟨_,_,each,inj,onto⟩ := album cut
  refine ⟨by decide +kernel,by decide,?_,?_,?_⟩
  · rintro ⟨b,m⟩ mem
    obtain ⟨g,len,n⟩ := each m ((member b m).mp mem)
    cases b
    · exact ⟨g,len,.inl n⟩
    · change Border ((photo m).map mirror)
      have e : column ((photo m).map mirror) 2 = column (photo m) 0 := reflect_col g.2.1 0 (by decide)
      exact ⟨reflect_good g,by simpa using len,.inr (by omega)⟩
  · rintro ⟨i,m⟩ hm ⟨j,n⟩ hn h
    have am := (member i m).mp hm
    have an := (member j n).mp hn
    have a := (left_cases cut).mp (each _ am)
    have b := (left_cases cut).mp (each _ an)
    cases i <;> cases j
    · exact congrArg (fun t => (false,t)) (inj m am n an h)
    · exact False.elim (cross a b h)
    · exact False.elim (cross b a (fun x => (h x).symm))
    · change Same ((photo m).map mirror) ((photo n).map mirror) at h
      have restored := liftSame h
      rw [twice a.1.1,twice b.1.1] at restored
      exact congrArg (fun t => (true,t)) (inj m am n an restored)
  · rintro s ⟨g,len,lo|lo⟩
    · obtain ⟨m,mem,rep⟩ := onto s ⟨g,len,lo⟩
      exact ⟨(false,m),(member ..).mpr mem,rep⟩
    · have eq : column (s.map mirror) 0 = column s 2 := reflect_col g.2.1 2 (by decide)
      obtain ⟨m,mem,rep⟩ := onto (s.map mirror) ⟨reflect_good g,by simpa using len,by omega⟩
      have restored := liftSame rep
      rw [twice g] at restored
      exact ⟨(true,m),(member ..).mpr mem,restored⟩

#print axioms floors_if
#print axioms census_if
end Third
