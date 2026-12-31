import Four
namespace Columns.Four
set_option maxRecDepth 8192
set_option maxHeartbeats 4800000

/- The two other residues will follow by reflecting [1,148]. -/
theorem check0 : Test 0 := by unfold Test; decide +kernel
theorem check1 : Test 1 := by unfold Test; decide +kernel
theorem check3 : Test 3 := by unfold Test; decide +kernel
#print axioms check0
#print axioms check1
#print axioms check3
end Columns.Four
