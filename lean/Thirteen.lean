import Photos
namespace PairCut
open Columns Saturation
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

/-- All other cells of the four indicated progressions are forced by shape. -/
def clash (a b c : Nat) :=
  (a.testBit 23 && b.testBit 25 && c.testBit 26 && a.testBit 29) ||
  (b.testBit 19 && a.testBit 21 && c.testBit 22 && b.testBit 27) ||
  (b.testBit 15 && a.testBit 18 && c.testBit 20 && b.testBit 28) ||
  (c.testBit 18 && b.testBit 20 && a.testBit 24 && c.testBit 27)

theorem cover : (allowed 1).all (fun a => (allowed 3).all (fun b => (allowed 4).all (fun c =>
    clash a b c || (gallery.map Prod.fst).contains (a,b,c)))) = true := by decide

private theorem survive {s : List Nat} {a b c : Nat} (h : Wins s) (view : Trace s (a,b,c)) :
    clash a b c ≠ true := by
  obtain ⟨_,left,right⟩ := shape h
  have ends (x : Nat) (m : x∈[1,131,141,146]) : x ∈ s := (List.mem_filter.mp ((left x).mpr m)).1
  have dense (i : Nat) (hi : i<30) (ne : i ∉ missingRows) : point 2 i ∈ s := by
    exact Classical.byContradiction fun no => ne ((right i).mp ((hmem ..).mpr ⟨hi,no⟩))
  have a0 (i : Nat) (hi : i<30) := (view.1 i hi).mp
  have b0 (i : Nat) (hi : i<30) := (view.2.1 i hi).mp
  have c0 (i : Nat) (hi : i<30) := (view.2.2 i hi).mp
  have f := h.1.1.2.2
  intro bad
  simp only [clash,Bool.and_eq_true,Bool.or_eq_true] at bad
  rcases bad with ((⟨⟨⟨p,q⟩,r⟩,t⟩|⟨⟨⟨p,q⟩,r⟩,t⟩)|⟨⟨⟨p,q⟩,r⟩,t⟩)|⟨⟨⟨p,q⟩,r⟩,t⟩
  · exact f 117 6 (by decide) (a0 23 (by decide) p) (dense 24 (by decide) (by decide))
      (b0 25 (by decide) q) (c0 26 (by decide) r) (ends 141 (by decide)) (a0 29 (by decide) t)
  · exact f 99 8 (by decide) (b0 19 (by decide) p) (a0 21 (by decide) q)
      (c0 22 (by decide) r) (dense 24 (by decide) (by decide)) (ends 131 (by decide)) (b0 27 (by decide) t)
  · exact f 79 13 (by decide) (b0 15 (by decide) p) (a0 18 (by decide) q)
      (c0 20 (by decide) r) (dense 23 (by decide) (by decide)) (ends 131 (by decide)) (b0 28 (by decide) t)
  · exact f 95 9 (by decide) (c0 18 (by decide) p) (b0 20 (by decide) q)
      (dense 22 (by decide) (by decide)) (a0 24 (by decide) r) (ends 131 (by decide)) (c0 27 (by decide) t)

theorem exhaust {s : List Nat} (win : Wins s) : ∃ m ∈ album, Same s (photo m) := by
  obtain ⟨g,n1,n3,n4,_,_⟩ := win.1
  obtain ⟨a,ma,va⟩ := hot_columns s g 1 n1
  obtain ⟨b,mb,vb⟩ := hot_columns s g 3 n3
  obtain ⟨c,mc,vc⟩ := hot_columns s g 4 n4
  have view : Trace s (a,b,c) := ⟨va,vb,vc⟩
  have mem := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp cover a ma) b mb) c mc
  simp only [Bool.or_eq_true,List.contains_iff_mem] at mem
  obtain ⟨p,hp,eq⟩ := List.mem_map.mp (mem.resolve_left (survive win view))
  obtain ⟨good,label⟩ := each hp
  rw [eq] at label
  exact ⟨p.2,List.mem_map.mpr ⟨p,hp,rfl⟩,unique win good view label⟩

/-- Exactly thirteen extremal sets, counting by membership, not list order.
    Each listed code is realized, their represented sets differ pairwise,
    and every attaining list has the same membership as a listed code. -/
theorem thirteen :
    album.Nodup ∧ album.length=13 ∧
    (∀ m ∈ album, Wins (photo m)) ∧
    (∀ a ∈ album, ∀ b ∈ album, Same (photo a) (photo b) → a=b) ∧
    (∀ s, Wins s → ∃ m ∈ album, Same s (photo m)) := by
  refine ⟨by decide,by decide,?_,fun _ ha _ hb => injective ha hb,fun _ => exhaust⟩
  intro m hm
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hm
  exact (each hp).1

theorem sharp : (∀ s, Class s → s.length ≤ 95) ∧ (∃ s, Class s ∧ s.length=95) := by
  have e : 702026587651927556040654464666355771417491390 ∈ album := by decide
  exact ⟨fun _ => upper,⟨_,thirteen.2.2.1 _ e⟩⟩

#print axioms cover
#print axioms exhaust
#print axioms thirteen
#print axioms sharp
end PairCut
