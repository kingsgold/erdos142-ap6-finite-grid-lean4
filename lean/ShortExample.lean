import ShortRoute
namespace Short
open Columns Saturation PairCut
set_option maxHeartbeats 2000000

def sample := photo 175528443550108553035991201803319528442983390

theorem witness : Dense sample ∧ sample.length=94 ∧ profile sample=[3,23,23,23,22] := by
  have g : Good sample := check 148 175528443550108553035991201803319528442983390 (by decide) (by decide +kernel)
  exact ⟨⟨g,by decide,by decide,by decide,by decide⟩,by decide,by decide⟩

#print axioms witness
end Short
