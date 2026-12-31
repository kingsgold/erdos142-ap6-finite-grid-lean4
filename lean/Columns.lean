import Examples
import Slices
namespace Columns
open Saturation

theorem domain : DomainCheck := domain_of allSlices

theorem hot_columns (s : List Nat) (g : Good s) (r : Nat) (c : column s r = 23) :
    ∃ m ∈ allowed r, Represents s r m := restrict allSlices s g r c

theorem residual (remaining : Branches) : ResidualCheck := residual_of allSlices remaining

theorem cut (remaining : Branches) (s : List Nat) (g : Good s) (sz : 96 ≤ s.length) :
    (profile s).count 23 ≤ 2 ∧ ∀ x ∈ profile s, 6 ≤ x :=
  transfer domain (residual remaining) s g sz

/-- The four-column no-top subcase of the residual bound is closed
    without the remaining Branches hypothesis. -/
theorem pinned_exact :
    (∀ s, Good s → ∀ r, r < 5 → Pinned s r → s.length ≤ 94) ∧
    (∃ s, Good s ∧ Pinned s 0 ∧ s.length = 94) :=
  ⟨pinned_cap allSlices, w148, pinned_lower⟩

#print axioms pinned_exact
#print axioms domain
#print axioms hot_columns
#print axioms residual
#print axioms cut
end Columns
