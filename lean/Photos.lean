import Album
namespace PairCut
open Columns Saturation
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

def photo (m : Nat) := bits 148 m

def clean (m : Nat) := (List.range 30).all fun d => d==0 ||
  ((m &&& (m >>> d) &&& (m >>> (2*d)) &&& (m >>> (3*d)) &&& (m >>> (4*d)) &&&
    (m >>> (5*d))) == 0)

def described (m c tag : Nat) := (List.range 30).all fun i =>
  tag.testBit i == (decide (point c i < 149) && m.testBit (point c i))

private theorem represents {m c tag : Nat} (ok : described m c tag = true) :
    Represents (photo m) c tag := by
  intro i hi
  have b := beq_iff_eq.mp (List.all_eq_true.mp ok i (List.mem_range.mpr hi))
  simp [b,photo,bits]

def info (p : Triple × Nat) :=
  !p.2.testBit 0 && clean p.2 && described p.2 1 p.1.1 && described p.2 3 p.1.2.1 &&
  described p.2 4 p.1.2.2 && decide ((photo p.2).length=95 ∧
    profile (photo p.2)=[4,23,22,23,23] ∧ 131 ∈ photo p.2 ∧ 141 ∈ photo p.2)

theorem checked : gallery.all info = true := by decide

theorem each {p : Triple × Nat} (hp : p ∈ gallery) : Wins (photo p.2) ∧ Trace (photo p.2) p.1 := by
  have data := List.all_eq_true.mp checked p hp
  simp only [info,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at data
  obtain ⟨⟨⟨⟨⟨zero,free⟩,r1⟩,r3⟩,r4⟩,size,shape,x,y⟩ := data
  have good : Good (photo p.2) := by
    exact check 148 p.2 (by simp [bits,zero]) free
  simp only [profile,List.cons.injEq] at shape
  exact ⟨⟨⟨good,shape.2.1,shape.2.2.2.1,shape.2.2.2.2.1,by omega,.inr (.inl ⟨x,y⟩)⟩,size⟩,
    represents r1,represents r3,represents r4⟩

private theorem distinct : album.all (fun a => album.all (fun b => a==b ||
    (List.range 149).any (fun i => a.testBit i != b.testBit i))) = true := by decide

theorem injective {a b : Nat} (ha : a ∈ album) (hb : b ∈ album)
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
end PairCut
