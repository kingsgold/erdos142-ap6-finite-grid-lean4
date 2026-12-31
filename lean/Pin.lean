import Residual

namespace Columns.Pin
open Saturation Packed
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

def internal (s d : Nat) :=
  ((s <<< (1*d)) &&& ((s >>> (1*d)) &&& ((s >>> (2*d)) &&& ((s >>> (3*d)) &&& (s >>> (4*d)))))) |||
  (((s <<< (2*d)) &&& ((s <<< (1*d)) &&& ((s >>> (1*d)) &&& ((s >>> (2*d)) &&& (s >>> (3*d)))))) |||
  (((s <<< (3*d)) &&& ((s <<< (2*d)) &&& ((s <<< (1*d)) &&& ((s >>> (1*d)) &&& (s >>> (2*d)))))) |||
  (((s <<< (4*d)) &&& ((s <<< (3*d)) &&& ((s <<< (2*d)) &&& ((s <<< (1*d)) &&& (s >>> (1*d)))))))))

def killed (s : Nat) := anyOf (List.range 30) (fun d => if d=0 then 0 else internal s d)

def scatter (c m : Nat) := anyOf ((List.range 30).filter m.testBit)
    (fun i => 1 <<< point c i)

def masks (r c : Nat) := if r=c then [0] else shortBank.map (scatter c)

def missing (r a b c d e : Nat) :=
  let bad := killed (a ||| b ||| c ||| d ||| e)
  (List.range 30).filter fun i => 1+r+5*i ≤ 148 && !bad.testBit (1+r+5*i)

def test (r : Nat) :=
  (masks r 0).all fun a => (masks r 1).all fun b =>
  (masks r 2).all fun c => (masks r 3).all fun d =>
  (masks r 4).all fun e => (missing r a b c d e).length ≤ 2

def Inside (s : List Nat) (a : Nat) := ∀ x : Nat, a.testBit x = true → x ∈ s

private theorem combine {s : List Nat} {a b : Nat} (ha : Inside s a) (hb : Inside s b) :
    Inside s (a ||| b) := by
  intro x hx
  rw [Nat.testBit_or,Bool.or_eq_true] at hx
  exact hx.elim (ha x) (hb x)

private theorem block {s : List Nat} (g : Good s) {a : Nat} (h : Inside s a) {x : Nat}
    (hx : x ∈ s) : (killed a).testBit x ≠ true := by
  intro no
  obtain ⟨d,_,det⟩ := (anyOf_bit ..).mp no
  have hd : 0 < d := by
    by_cases he : d = 0
    · simp [he] at det
    · omega
  simp only [ite_eq_right (Nat.ne_of_gt hd), internal, Nat.testBit_or, Nat.testBit_and,
    Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at det
  rcases det with det|det|det|det
  · obtain ⟨⟨l0,b0⟩,b2,b3,b4,b5⟩ := det
    apply g.2.2 (x-1*d) d hd (h _ b0)
    · rw [show x-1*d+d = x by omega]; exact hx
    · rw [show x-1*d+2*d = 1*d+x by omega]; exact h _ b2
    · rw [show x-1*d+3*d = 2*d+x by omega]; exact h _ b3
    · rw [show x-1*d+4*d = 3*d+x by omega]; exact h _ b4
    · rw [show x-1*d+5*d = 4*d+x by omega]; exact h _ b5
  · obtain ⟨⟨l0,b0⟩,⟨l1,b1⟩,b3,b4,b5⟩ := det
    apply g.2.2 (x-2*d) d hd (h _ b0)
    · rw [show x-2*d+d = x-1*d by omega]; exact h _ b1
    · rw [show x-2*d+2*d = x by omega]; exact hx
    · rw [show x-2*d+3*d = 1*d+x by omega]; exact h _ b3
    · rw [show x-2*d+4*d = 2*d+x by omega]; exact h _ b4
    · rw [show x-2*d+5*d = 3*d+x by omega]; exact h _ b5
  · obtain ⟨⟨l0,b0⟩,⟨l1,b1⟩,⟨l2,b2⟩,b4,b5⟩ := det
    apply g.2.2 (x-3*d) d hd (h _ b0)
    · rw [show x-3*d+d = x-2*d by omega]; exact h _ b1
    · rw [show x-3*d+2*d = x-1*d by omega]; exact h _ b2
    · rw [show x-3*d+3*d = x by omega]; exact hx
    · rw [show x-3*d+4*d = 1*d+x by omega]; exact h _ b4
    · rw [show x-3*d+5*d = 2*d+x by omega]; exact h _ b5
  · obtain ⟨⟨l0,b0⟩,⟨l1,b1⟩,⟨l2,b2⟩,⟨l3,b3⟩,b5⟩ := det
    apply g.2.2 (x-4*d) d hd (h _ b0)
    · rw [show x-4*d+d = x-3*d by omega]; exact h _ b1
    · rw [show x-4*d+2*d = x-2*d by omega]; exact h _ b2
    · rw [show x-4*d+3*d = x-1*d by omega]; exact h _ b3
    · rw [show x-4*d+4*d = x by omega]; exact hx
    · rw [show x-4*d+5*d = 1*d+x by omega]; exact h _ b5

def NoTop (s : List Nat) (c : Nat) := column s c = 23 ∧ point c 29 ∉ s

private theorem fixed (cert : Slices) (s : List Nat) (g : Good s) (r c : Nat)
    (all : ∀ z, z < 5 → z ≠ r → NoTop s z) (hc : c < 5) :
    ∃ a ∈ masks r c, Inside s a := by
  unfold masks
  split
  · exact ⟨0, by simp, by intro x h; simp at h⟩
  · rename_i ne
    obtain ⟨hotc,miss⟩ := all c hc (Ne.symm ne)
    obtain ⟨m,hm,rep⟩ := (hot cert s g c (Nat.le_of_eq hotc.symm)).2
    have cs : bank.all (fun b => b.testBit 29 || shortBank.contains b) = true := by decide
    have top : m.testBit 29 ≠ true := fun h => miss ((rep 29 (by decide)).mp h)
    have z := List.all_eq_true.mp cs m hm
    simp [top] at z
    refine ⟨scatter c m, List.mem_map.mpr ⟨m,z,rfl⟩,?_⟩
    intro x hx
    obtain ⟨i,hi,b⟩ := (anyOf_bit ..).mp hx
    simp only [Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow,decide_eq_true_eq] at b
    rw [← b]
    obtain ⟨ih,bit⟩ := List.mem_filter.mp hi
    exact (rep i (List.mem_range.mp ih)).mp bit

theorem sparse (cert : Slices) (s : List Nat) (g : Good s) (r : Nat) (hr : r < 5)
    (all : ∀ c, c < 5 → c ≠ r → NoTop s c) : column s r ≤ 2 := by
  obtain ⟨a,ma,ha⟩ := fixed cert s g r 0 all (by decide)
  obtain ⟨b,mb,hb⟩ := fixed cert s g r 1 all (by decide)
  obtain ⟨c,mc,hc⟩ := fixed cert s g r 2 all (by decide)
  obtain ⟨d,md,hd⟩ := fixed cert s g r 3 all (by decide)
  obtain ⟨e,me,he⟩ := fixed cert s g r 4 all (by decide)
  have ins := combine (combine (combine (combine ha hb) hc) hd) he
  have ok : (List.range 5).all test = true := by decide +kernel
  have t := List.all_eq_true.mp ok r (List.mem_range.mpr hr)
  have f0 := List.all_eq_true.mp t a ma
  have f1 := List.all_eq_true.mp f0 b mb
  have f2 := List.all_eq_true.mp f1 c mc
  have f3 := List.all_eq_true.mp f2 d md
  have lim : (missing r a b c d e).length ≤ 2 := of_decide_eq_true (List.all_eq_true.mp f3 e me)
  have sub : openCol s r ⊆ (missing r a b c d e).map (point r) := by
    intro x hx
    obtain ⟨m,hcol⟩ := List.mem_filter.mp hx
    have eq := beq_iff_eq.mp hcol
    have h := g.2.1 _ m
    have loc : point r ((x-1)/5) = x := by unfold point; omega
    refine List.mem_map.mpr ⟨(x-1)/5,List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),?_⟩,loc⟩
    unfold point at loc
    rw [loc, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
    refine ⟨h.2, ?_⟩
    have z := block g ins m
    exact Bool.eq_false_iff.mpr z
  have red := (List.filter_sublist.nodup g.1).length_le_of_subset sub
  rw [List.length_map] at red
  exact Nat.le_trans red lim

end Columns.Pin
