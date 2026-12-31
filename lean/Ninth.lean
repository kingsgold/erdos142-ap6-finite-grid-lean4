import TrayRows

/- Compute the charge masks in the kernel instead of trusting or storing
   a 39304-bit integer for every row group. Process the list from the tail. -/
namespace Trays
open Columns Packed Tiles
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096

abbrev Ticket := List Nat × Nat
abbrev Plan := List Nat × List Tiles.Atom × List (List Tiles.Atom)

def live (ts : List Ticket) (j : Nat) :=
  (ts.filter (fun t => t.2.testBit j)).map Prod.fst

def deny (g : List Nat) (ts : List Ticket) := Packed.anyOf ts fun t =>
  if g.any (fun x => t.1.contains x) then t.2 else 0

def charge (v : Nat) (p : List Nat) (a : Tiles.Atom) (ts : List Ticket) :=
  if a.1.Nodup then testAt v p a &&& (Packed.low (span v) ^^^ deny a.1 ts) else 0

def allocate (v : Nat) (p : List Nat) : List Tiles.Atom → List Ticket
  | [] => []
  | a::tail => let ts := allocate v p tail; (a.1,charge v p a ts)::ts

private theorem disjoint {ts : List Ticket} {g : List Nat} {j : Nat} (off : (deny g ts).testBit j=false) :
    ∀ x∈g, ∀ y∈(live ts j).flatten, x≠y := by
  intro x hx y hy eq
  subst y
  obtain ⟨z,hz,m⟩ := List.mem_flatten.mp hy
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hz
  obtain ⟨mem,flag⟩ := List.mem_filter.mp ht
  have any : g.any (fun i => t.1.contains i) = true :=
    List.any_eq_true.mpr ⟨x,hx,List.contains_iff_mem.mpr m⟩
  have on : (deny g ts).testBit j=true := (Packed.anyOf_bit ..).mpr ⟨t,mem,by simp only [ite_eq_left any,flag]⟩
  simp [off] at on

theorem packing {v j : Nat} {l V p : List Nat} (hj : j<span v) (view : Grid v j l)
    (h : Wide v l V) (sub : p ⊆ l) (as : List Tiles.Atom) :
    (live (allocate v p as) j).flatten.Nodup ∧
    ∀ g∈live (allocate v p as) j, ∃ i∈g, i∈Columns.holes V v := by
  induction as with
  | nil => simp [allocate,live]
  | cons a tail ih =>
    let ts := allocate v p tail
    by_cases flag : (charge v p a ts).testBit j=true
    · have step : live (allocate v p (a::tail)) j=a.1::live ts j := by
        change live ((a.1,charge v p a ts)::ts) j = _
        simp [live,flag]
      rw [step,List.flatten_cons,List.nodup_append]
      unfold charge at flag
      split at flag
      · rename_i nd
        simp [Nat.testBit_and,Nat.testBit_xor,Packed.low_bit,hj] at flag
        refine ⟨⟨nd,ih.1,disjoint flag.2⟩,?_⟩
        intro g m
        rcases List.mem_cons.mp m with rfl|m
        · exact obligation hj view h sub a flag.1
        · exact ih.2 _ m
      · simp at flag
    · have step : live (allocate v p (a::tail)) j=live ts j := by
        change live ((a.1,charge v p a ts)::ts) j = _
        simp [live,flag]
      rw [step]
      exact ih

/-- The high flag of Short.Meter certifies eight, not nine. Set a separate
    sticky bit only on adding a demand to a lane already at eight. -/
structure Count where
  meter : Short.Meter
  ninth : Nat

def tally : List Ticket → Count
  | [] => ⟨⟨0,0,0,0⟩,0⟩
  | t::ts => let s := tally ts
             ⟨Short.add t.2 s.meter,s.ninth ||| (s.meter.over &&& t.2)⟩

private theorem step8 {j m : Nat} {s : Short.Meter} (clear : s.over.testBit j=false)
    (sm : Short.bit m j + Short.value s j < 8) :
    (Short.add m s).over.testBit j=false ∧
      Short.bit m j + Short.value s j = Short.value (Short.add m s) j := by
  simp only [Short.add,Short.value,Short.bit,Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor,clear] at *
  cases e₀ : m.testBit j <;> cases e₁ : s.one.testBit j <;> cases e₂ : s.two.testBit j <;>
    cases e₃ : s.four.testBit j <;> simp_all

theorem counter {ts : List Ticket} {j : Nat} (sm : (live ts j).length<9) :
    (tally ts).ninth.testBit j=false ∧ ((live ts j).length<8 →
     (tally ts).meter.over.testBit j=false ∧ (live ts j).length=Short.value (tally ts).meter j) := by
  induction ts with
  | nil => simp [live,tally,Short.value,Short.bit]
  | cons t ts ih =>
    have len : (live (t::ts) j).length = Short.bit t.2 j + (live ts j).length := by
      cases e : t.2.testBit j <;> simp [live,e,Short.bit,Nat.add_comm]
    rw [len] at sm ⊢
    obtain ⟨clear,old⟩ := ih (by omega)
    constructor
    · cases e : t.2.testBit j
      · simp [tally,Nat.testBit_or,Nat.testBit_and,clear,e]
      · simp [Short.bit,e] at sm
        have no := (old (by omega)).1
        simp [tally,Nat.testBit_or,Nat.testBit_and,clear,no]
    · intro small
      obtain ⟨no,eq⟩ := old (by omega)
      rw [eq] at small ⊢
      exact step8 no small

def passes (v : Nat) (r : Plan) :=
  ((tally (allocate v r.1 r.2.1)).ninth ||| Packed.anyOf r.2.2 (extra v r.1)) == Packed.low (span v)

theorem forbid {v : Nat} {r : Plan} {l V : List Nat} (h : Wide v l V) (pass : passes v r=true) : ¬ r.1 ⊆ l := by
  intro sub
  obtain ⟨j,hj,view⟩ := grid h.valid h.fixed
  have b := congrArg (fun n : Nat => n.testBit j) (beq_iff_eq.mp pass)
  rw [Packed.low_bit,decide_eq_true hj,Nat.testBit_or,Bool.or_eq_true] at b
  rcases b with high|supplement
  · obtain ⟨nd,meet⟩ := packing hj view h sub r.2.1
    obtain ⟨D,len,dd,take,_⟩ := Tiles.distinct nd meet
    have n := dd.length_le_of_subset take
    have cap := h.limit
    have sm : (live (allocate v r.1 r.2.1) j).length<9 := by omega
    have z := (counter sm).1
    simp [high] at z
  · obtain ⟨atoms,_,ok⟩ := (Packed.anyOf_bit ..).mp supplement
    exact impossible hj view h sub atoms ok

theorem chapter {v : Nat} {l V : List Nat} (h : Wide v l V) {rs : List Plan}
    (ok : rs.all (passes v)=true) : Tiles.Avoid l (rs.map Prod.fst) := by
  intro p m
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp m
  exact forbid h (List.all_eq_true.mp ok _ hr)

#print axioms packing
#print axioms counter
#print axioms forbid
#print axioms chapter
end Trays
