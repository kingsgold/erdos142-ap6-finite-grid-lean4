import TenRows

namespace Decade
open Columns Packed Tiles
open Trays (Ticket Plan live deny)
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096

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

/-- Gate the tenth bit with the ninth bit *before* the current ticket.
    Reuse the proven eight-to-nine threshold unchanged. -/
def tenth : List Trays.Ticket → Nat
  | [] => 0
  | t::ts => tenth ts ||| ((Trays.tally ts).ninth &&& t.2)

theorem counter {ts : List Trays.Ticket} {j : Nat} (sm : (Trays.live ts j).length<10) :
    (tenth ts).testBit j=false := by
  induction ts with
  | nil => simp [tenth]
  | cons t ts ih =>
    have len : (Trays.live (t::ts) j).length = Short.bit t.2 j + (Trays.live ts j).length := by
      cases e : t.2.testBit j <;> simp [Trays.live,e,Short.bit,Nat.add_comm]
    rw [len] at sm
    have clear := ih (by omega)
    cases e : t.2.testBit j
    · simp [tenth,Nat.testBit_or,Nat.testBit_and,clear,e]
    · simp [Short.bit,e] at sm
      have no := (Trays.counter (ts:=ts) (j:=j) (by omega)).1
      simp [tenth,Nat.testBit_or,Nat.testBit_and,clear,no]

theorem thresholds :
    tenth (List.replicate 9 ([],1))=0 ∧ tenth (List.replicate 10 ([],1))=1 ∧
    tenth (List.replicate 17 ([],1))=1 ∧
    tenth (([],2)::List.replicate 9 ([],3))=2 ∧
    testAt 0 [] ([29],[])=0 ∧ testAt 3 [] ([29],[])=low 2312 ∧
    testAt 4 [] ([29],[])=low 2312 := by decide +kernel

def passes (v : Nat) (r : Plan) :=
  (tenth (allocate v r.1 r.2.1) ||| Packed.anyOf r.2.2 (extra v r.1)) == Packed.low (span v)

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
    have sm : (live (allocate v r.1 r.2.1) j).length<10 := by omega
    have z := counter sm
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
#print axioms thresholds
#print axioms forbid
#print axioms chapter
end Decade
