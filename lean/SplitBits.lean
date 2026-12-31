import ThirdCol

/- Two bands of 1156 independent bits. In each band the spare column-3
   digit selects one of the two copies; it does not select a V mask. -/
namespace Third
open Columns Rim PairCut Packed Tiles Saturation
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096

abbrev Tag := Atom × Nat × Nat
abbrev Card := List Nat × List Tag × List (List Atom)

def copies (m : Nat) := m ||| (m <<< 1156)
def mark (t : Tag) : Nat := copies t.2.1 ||| (copies t.2.2 <<< 2312)

def live (ts : List Tag) (j : Nat) : Groups :=
  (ts.filter (fun t => (mark t).testBit j)).map (fun t => t.1.1)

open Short (Meter add bit value)

def tally : List Tag → Meter
  | [] => ⟨0,0,0,0⟩
  | t::ts => add (mark t) (tally ts)

private theorem step {j m : Nat} {s : Meter} (clear : s.over.testBit j=false)
    (sm : bit m j + value s j < 8) :
    (add m s).over.testBit j=false ∧ bit m j + value s j = value (add m s) j := by
  simp only [add,Short.value,bit,Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor,clear] at *
  cases e₀ : m.testBit j <;> cases e₁ : s.one.testBit j <;> cases e₂ : s.two.testBit j <;>
    cases e₃ : s.four.testBit j <;> simp_all

theorem counter {ts : List Tag} {j : Nat} (sm : (live ts j).length<8) :
    (tally ts).over.testBit j=false ∧ (live ts j).length=value (tally ts) j := by
  induction ts with
  | nil => simp [live,tally,Short.value,bit]
  | cons t ts ih =>
    have len : (live (t::ts) j).length = bit (mark t) j + (live ts j).length := by
      cases e : (mark t).testBit j <;> simp [live,e,bit,Nat.add_comm]
    rw [len] at sm ⊢
    obtain ⟨no,eq⟩ := ih (by omega)
    rw [eq] at sm ⊢
    exact step no sm

def compatible (t u : Tag) :=
  ((mark t &&& mark u)==0) || t.1.1.all (fun i => !(u.1.1.contains i))

def approve (p : List Nat) : List Tag → Bool
  | [] => true
  | t::ts => ((mark t &&& test3 p t.1) == mark t) &&
      decide (29::t.1.1).Nodup && ts.all (compatible t) && approve p ts

theorem separate {ts : List Tag} {p : List Nat} {j : Nat} (ok : approve p ts=true) :
    (29::(live ts j).flatten).Nodup := by
  induction ts with
  | nil => simp [live]
  | cons t ts ih =>
    simp only [approve,Bool.and_eq_true,decide_eq_true_eq,List.nodup_cons] at ok
    have tail := List.nodup_cons.mp (ih ok.2)
    by_cases flag : (mark t).testBit j=true
    · have eq : live (t::ts) j=t.1.1::live ts j := by simp [live,flag]
      rw [eq,List.flatten_cons,List.nodup_cons,List.nodup_append]
      refine ⟨fun h => (List.mem_append.mp h).elim ok.1.1.2.1 tail.1,
        ok.1.1.2.2,tail.2,?_⟩
      intro x hx y hy e
      subst y
      obtain ⟨g,mg,mx⟩ := List.mem_flatten.mp hy
      obtain ⟨u,mu,rfl⟩ := List.mem_map.mp mg
      obtain ⟨mem,bitu⟩ := List.mem_filter.mp mu
      have c := List.all_eq_true.mp ok.1.2 u mem
      simp only [compatible,Bool.or_eq_true,beq_iff_eq,List.all_eq_true,
        Bool.not_eq_true'] at c
      rcases c with zero|avoid
      · have both := congrArg (fun n : Nat => n.testBit j) zero
        simp [Nat.testBit_and,flag,bitu] at both
      · have pos : u.1.1.contains x = true := List.contains_iff_mem.mpr mx
        rw [avoid x hx] at pos
        contradiction
    · have eq : live (t::ts) j=live ts j := by simp [live,flag]
      rw [eq]
      exact ih ok.2

theorem support {ts : List Tag} {j : Nat} {l V p : List Nat} (hj : j<N)
    (view : View l 3 j) (h : Wide l V) (sub : p ⊆ l) (ok : approve p ts=true) :
    ∀ g ∈ live ts j, ∃ i∈g, i∈holes V 3 := by
  intro g m
  obtain ⟨u,mu,rfl⟩ := List.mem_map.mp m
  obtain ⟨mem,flag⟩ := List.mem_filter.mp mu
  have applies : (mark u &&& test3 p u.1) = mark u := by
    clear flag mu m
    induction ts with
    | nil => contradiction
    | cons t ts ih =>
      simp only [approve,Bool.and_eq_true,beq_iff_eq] at ok
      rcases List.mem_cons.mp mem with rfl|m
      · exact ok.1.1.1
      · exact ih ok.2 m
  have b := congrArg (fun n : Nat => n.testBit j) applies
  simp [Nat.testBit_and,flag] at b
  exact obligation hj view h sub u.1 b

def passes (r : Card) := approve r.1 r.2.1 &&
  (((tally r.2.1).over ||| anyOf r.2.2 (exception r.1)) == low N)

theorem forbid {r : Card} {l V : List Nat} (h : Wide l V) (pass : passes r=true) : ¬ r.1 ⊆ l := by
  intro sub
  obtain ⟨j,hj,view⟩ := choose h.fixed
  simp only [passes,Bool.and_eq_true,beq_iff_eq] at pass
  have b := congrArg (fun n : Nat => n.testBit j) pass.2
  rw [low_bit,decide_eq_true hj,Nat.testBit_or,Bool.or_eq_true] at b
  rcases b with high|extra
  · have nd : ([29]::live r.2.1 j).flatten.Nodup := separate pass.1
    have meet : ∀ g∈[29]::live r.2.1 j, ∃ i∈g, i∈holes V 3 := by
      intro g m
      rcases List.mem_cons.mp m with rfl|m
      · exact ⟨29,by simp,h.last⟩
      exact support hj view h sub pass.1 g m
    obtain ⟨D,len,dd,take,_⟩ := Tiles.distinct nd meet
    have n := dd.length_le_of_subset take
    have cap := h.limit
    rw [List.length_cons] at len
    have sm : (live r.2.1 j).length<8 := by omega
    have z := (counter sm).1
    simp [high] at z
  · obtain ⟨atoms,_,ok⟩ := (anyOf_bit ..).mp extra
    exact impossible hj view h sub atoms ok

theorem chapter {l V : List Nat} (h : Wide l V) {rs : List Card} (ok : rs.all passes=true) :
    Avoid l (rs.map Prod.fst) := by
  intro p m
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp m
  exact forbid h (List.all_eq_true.mp ok _ hr)

#print axioms counter
#print axioms separate
#print axioms support
#print axioms forbid
#print axioms chapter
end Third
