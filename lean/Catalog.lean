import Portraits
namespace Zero
open Columns Saturation PairCut
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

/-- The three APs that suffice after the two nonsaturated columns are fixed. -/
def clash (a b c : Nat) :=
  (a.testBit 2 && c.testBit 3 && b.testBit 4 && a.testBit 6) ||
  (b.testBit 0 && c.testBit 1 && a.testBit 4 && b.testBit 6) ||
  (a.testBit 1 && c.testBit 2 && b.testBit 3 && a.testBit 5)

theorem cover : (allowed 1).all (fun a => (allowed 3).all (fun b => (allowed 4).all (fun c =>
    clash a b c || (atlas.map Prod.fst).contains (a,b,c)))) = true := by decide +kernel

private theorem survive (cut : NoPinShape) {s : List Nat} {a b c : Nat}
    (h : Unmarked s) (view : Trace s (a,b,c)) : clash a b c ≠ true := by
  obtain ⟨left,right⟩ := shape cut h
  have ends (x : Nat) (m : x∈[1,6,11,16]) : x∈s := (List.mem_filter.mp ((left x).mpr m)).1
  have dense (i : Nat) (hi : i<30) (ne : i∉gaps) : point 2 i∈s := by
    exact Classical.byContradiction fun no => ne ((right i).mp ((hmem ..).mpr ⟨hi,no⟩))
  have a0 (i : Nat) (hi : i<30) := (view.1 i hi).mp
  have b0 (i : Nat) (hi : i<30) := (view.2.1 i hi).mp
  have c0 (i : Nat) (hi : i<30) := (view.2.2 i hi).mp
  have f := h.1.1.1.2.2
  intro bad
  simp only [clash,Bool.and_eq_true,Bool.or_eq_true] at bad
  rcases bad with (⟨⟨⟨p,q⟩,r⟩,t⟩|⟨⟨⟨p,q⟩,r⟩,t⟩)|⟨⟨⟨p,q⟩,r⟩,t⟩
  · exact f 12 4 (by decide) (a0 2 (by decide) p) (ends 16 (by decide)) (c0 3 (by decide) q)
      (b0 4 (by decide) r) (dense 5 (by decide) (by decide)) (a0 6 (by decide) t)
  · exact f 4 6 (by decide) (b0 0 (by decide) p) (c0 1 (by decide) q) (ends 16 (by decide))
      (a0 4 (by decide) r) (dense 5 (by decide) (by decide)) (b0 6 (by decide) t)
  · exact f 7 4 (by decide) (a0 1 (by decide) p) (ends 11 (by decide)) (c0 2 (by decide) q)
      (b0 3 (by decide) r) (dense 4 (by decide) (by decide)) (a0 5 (by decide) t)

theorem exhaust (cut : NoPinShape) {s : List Nat} (win : Unmarked s) :
    ∃ m∈first, Same s (photo m) := by
  obtain ⟨g,n1,n3,n4,_⟩ := win.1.1
  obtain ⟨a,ma,va⟩ := hot_columns s g 1 n1
  obtain ⟨b,mb,vb⟩ := hot_columns s g 3 n3
  obtain ⟨c,mc,vc⟩ := hot_columns s g 4 n4
  have view : Trace s (a,b,c) := ⟨va,vb,vc⟩
  have mem := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp cover a ma) b mb) c mc
  simp only [Bool.or_eq_true,List.contains_iff_mem] at mem
  obtain ⟨p,hp,eq⟩ := List.mem_map.mp (mem.resolve_left (survive cut win view))
  obtain ⟨good,label⟩ := each hp
  rw [eq] at label
  exact ⟨p.2,List.mem_map.mpr ⟨p,hp,rfl⟩,unique cut win good view label⟩

def Exact (codes : List Nat) (n : Nat) (P : List Nat → Prop) :=
    codes.Nodup ∧ codes.length=n ∧
    (∀ m∈codes, P (photo m)) ∧
    (∀ a∈codes, ∀ b∈codes, Same (photo a) (photo b) → a=b) ∧
    (∀ s, P s → ∃ m∈codes, Same s (photo m))

theorem twentyFour_if (cut : NoPinShape) : Exact first 24 Unmarked := by
  have subset : first ⊆ allPhotos := fun _ h => List.mem_append.mpr (.inl h)
  refine ⟨by decide +kernel,by decide,?_,fun _ a _ b => injective (subset a) (subset b),
    fun _ => exhaust cut⟩
  intro m hm
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hm
  exact (each hp).1

theorem thirtySeven_if (cut : NoPinShape) : Exact allPhotos 37 Wins22 := by
  obtain ⟨_,_,achieve,_,all⟩ := Tens.thirteen_more
  obtain ⟨_,_,firstGood,_,allFirst⟩ := twentyFour_if cut
  refine ⟨by decide +kernel,by decide,?_,fun _ a _ b => injective a b,?_⟩
  · intro m hm
    rcases List.mem_append.mp hm with here|there
    · exact (firstGood _ here).1
    have w := (Tens.equivalent Tens.single_limit).mp (achieve _ there)
    have pr := (PairCut.shape w).1
    simp only [profile,List.cons.injEq] at pr
    obtain ⟨⟨g,h1,h3,h4,_,_⟩,sz⟩ := w
    exact ⟨⟨g,h1,h3,h4,by omega⟩,sz⟩
  · intro s h
    by_cases pin : Tens.Anchored s
    · have mem := (Tens.equivalent Tens.single_limit).mpr (both_anchors h pin)
      obtain ⟨m,hm,eq⟩ := all s mem.1 mem.2
      exact ⟨m,List.mem_append.mpr (.inr hm),eq⟩
    · obtain ⟨m,hm,eq⟩ := allFirst s ⟨h,pin⟩
      exact ⟨m,List.mem_append.mpr (.inl hm),eq⟩

theorem supports_if (cut : NoPinShape) {s : List Nat} (h : Wins22 s) :
    (∀ x, x∈openCol s 0 ↔ x∈[1,6,11,16]) ∨ (∀ x, x∈openCol s 0 ↔ x∈[1,131,141,146]) := by
  by_cases p : Tens.Anchored s
  · exact .inr (PairCut.shape (both_anchors h p)).2.1
  · exact .inl (cut h p)

#print axioms cover
#print axioms exhaust
#print axioms twentyFour_if
#print axioms thirtySeven_if
#print axioms supports_if
end Zero
