import Init

/- A bit position is a possible assignment. Binary tiling makes a periodic
   property available simultaneously at every value of the other digits. -/
namespace Packed
set_option maxHeartbeats 1000000

def low (w : Nat) := (1 <<< w : Nat) - 1

theorem low_bit (w i : Nat) : (low w).testBit i = decide (i < w) := by
  simp only [low, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]

def tile (w x : Nat) : Nat → Nat
  | 0 => x
  | t+1 => let a := tile w x t; a ||| (a <<< (w * 2^t))

theorem tile_bit (w x : Nat) (bounded : ∀ j, w ≤ j → x.testBit j = false)
    (t i : Nat) : (tile w x t).testBit i =
    (decide (i < w*2^t) && x.testBit (i%w)) := by
  induction t generalizing i with
  | zero =>
    by_cases h : i < w
    · simp [tile, h, Nat.mod_eq_of_lt h]
    · simp [tile, h, bounded i (by omega)]
  | succ t ih =>
    rw [tile, Nat.testBit_or, Nat.testBit_shiftLeft, ih, ih, Nat.pow_succ, ← Nat.mul_assoc]
    by_cases z : i < w*2^t
    · rw [decide_eq_true z, decide_eq_false (show ¬ i ≥ w*2^t by omega),
        decide_eq_true (show i < w*2^t*2 by omega)]
      simp
    · have eq : (i-w*2^t)%w = i%w := by
        rw [← Nat.add_mul_mod_self_left _ w (2^t), Nat.sub_add_cancel (by omega)]
      rw [eq, decide_eq_false z, decide_eq_true (show i ≥ w*2^t by omega),
        show decide (i-w*2^t < w*2^t) = decide (i < w*2^t*2) by
          apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega]
      simp

def stripe (t w m a : Nat) := tile (m*w) (low w <<< (a*w)) t

theorem stripe_bit {t w m a i : Nat} (hw : 0 < w) (ha : a < m) (hi : i < m*w*2^t) :
    (stripe t w m a).testBit i = decide ((i%(m*w))/w = a) := by
  have top : a*w+w ≤ m*w := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right w ha
  unfold stripe
  rw [tile_bit, decide_eq_true hi, Bool.true_and, Nat.testBit_shiftLeft, low_bit]
  · have hdiv : ∀ j, j/w = a ↔ a*w ≤ j ∧ j < a*w+w := by
      intro j
      constructor
      · intro h
        have low := Nat.div_mul_le_self j w
        have high : j < j / w * w + w := Nat.lt_div_mul_add hw
        rw [h] at low high
        exact ⟨low, high⟩
      · intro h
        exact Nat.div_eq_of_lt_le h.1 (by rw [Nat.succ_mul]; exact h.2)
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq, hdiv]
    omega
  · intro j hj
    rw [Nat.testBit_shiftLeft, low_bit, decide_eq_false (show ¬ j-a*w < w by omega)]
    simp

/-- Intersect or union a small list of predicates, one bit per assignment. -/
def both (ls : List α) (f : α → Nat) (init : Nat) :=
  ls.foldr (fun a b => f a &&& b) init

def anyOf (ls : List α) (f : α → Nat) :=
  ls.foldr (fun a b => f a ||| b) 0

theorem both_bit (ls : List α) (f : α → Nat) (init i : Nat) :
    (both ls f init).testBit i = true ↔ init.testBit i = true ∧ ∀ a ∈ ls, (f a).testBit i = true := by
  induction ls with
  | nil => simp [both]
  | cons a l ih =>
    rw [show both (a::l) f init = f a &&& both l f init from rfl,
      Nat.testBit_and, Bool.and_eq_true, ih]
    simp [and_left_comm]

theorem anyOf_bit (ls : List α) (f : α → Nat) (i : Nat) :
    (anyOf ls f).testBit i = true ↔ ∃ a ∈ ls, (f a).testBit i = true := by
  induction ls with
  | nil => simp [anyOf]
  | cons a l ih =>
    rw [show anyOf (a::l) f = f a ||| anyOf l f from rfl,
      Nat.testBit_or, Bool.or_eq_true, ih]
    simp

end Packed
