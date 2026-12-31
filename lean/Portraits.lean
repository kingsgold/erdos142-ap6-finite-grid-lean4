import Listing
import Gaps
namespace Zero
open Columns Saturation PairCut
set_option maxHeartbeats 4200000
set_option maxRecDepth 4096

private theorem represents {m c tag : Nat} (ok : described m c tag = true) :
    Represents (photo m) c tag := by
  intro i hi
  have b := beq_iff_eq.mp (List.all_eq_true.mp ok i (List.mem_range.mpr hi))
  simp [b,photo,bits]

def info (p : Triple × Nat) :=
  !p.2.testBit 0 && clean p.2 && described p.2 1 p.1.1 && described p.2 3 p.1.2.1 &&
  described p.2 4 p.1.2.2 && decide ((photo p.2).length=95 ∧
    profile (photo p.2)=[4,23,22,23,23] ∧ 131 ∉ photo p.2 ∧ 136 ∉ photo p.2 ∧ 141 ∉ photo p.2)

theorem checked : atlas.all info = true := by decide +kernel

theorem each {p : Triple × Nat} (hp : p ∈ atlas) : Unmarked (photo p.2) ∧ Trace (photo p.2) p.1 := by
  have data := List.all_eq_true.mp checked p hp
  simp only [info,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at data
  obtain ⟨⟨⟨⟨⟨zero,free⟩,r1⟩,r3⟩,r4⟩,size,pr,x,y,z⟩ := data
  have good : Good (photo p.2) := by
    exact check 148 p.2 (by simp [bits,zero]) free
  simp only [profile,List.cons.injEq] at pr
  have none : ¬ Tens.Anchored (photo p.2) := by simp [Tens.Anchored,x,y,z]
  exact ⟨⟨⟨⟨good,pr.2.1,pr.2.2.2.1,pr.2.2.2.2.1,by omega⟩,size⟩,none⟩,
    represents r1,represents r3,represents r4⟩

private theorem distinct : allPhotos.all (fun a => allPhotos.all (fun b => a==b ||
    (List.range 149).any (fun i => a.testBit i != b.testBit i))) = true := by decide +kernel

theorem injective {a b : Nat} (ha : a ∈ allPhotos) (hb : b ∈ allPhotos)
    (same : Same (photo a) (photo b)) : a=b := by
  have cert := List.all_eq_true.mp (List.all_eq_true.mp distinct a ha) b hb
  simp only [Bool.or_eq_true,beq_iff_eq,List.any_eq_true,bne_iff_ne] at cert
  rcases cert with eq|⟨i,hi,ne⟩
  · exact eq
  · have m := same i
    simp only [photo,bits,List.mem_filter,hi,true_and] at m
    exact False.elim (ne (Bool.eq_iff_iff.mpr m))

#print axioms checked
#print axioms each
#print axioms injective
end Zero
