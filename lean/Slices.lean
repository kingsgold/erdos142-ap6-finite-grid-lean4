import Domain
namespace Columns
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

theorem c0 : SliceOK 0 := by unfold SliceOK; decide +kernel
theorem c1 : SliceOK 1 := by unfold SliceOK; decide +kernel
theorem c2 : SliceOK 2 := by unfold SliceOK; decide +kernel
theorem c3 : SliceOK 3 := by unfold SliceOK; decide +kernel
theorem c4 : SliceOK 4 := by unfold SliceOK; decide +kernel
theorem c5 : SliceOK 5 := by unfold SliceOK; decide +kernel

theorem allSlices : Slices := by
  intro i hi
  have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact c0
  · exact c1
  · exact c2
  · exact c3
  · exact c4
  · exact c5
#print axioms allSlices
end Columns
