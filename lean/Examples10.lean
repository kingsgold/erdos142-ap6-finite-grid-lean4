import Partition
namespace Strip
open Columns Saturation PairCut
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

def small := photo 175528443513762509653661808339055049623660410
def large := photo 351056807266140425165100080972674486885087166

theorem small_ok : Dense 22 small ∧ small.length=94 ∧ profile small=[3,22,23,23,23] := by
  have g : Good small := check 148 175528443513762509653661808339055049623660410 (by decide) (by decide +kernel)
  exact ⟨⟨g,by decide,by decide,by decide,by decide⟩,by decide,by decide⟩

theorem large_ok : Dense 21 large ∧ large.length=95 ∧ profile large=[5,21,23,23,23] := by
  have g : Good large := check 148 351056807266140425165100080972674486885087166 (by decide) (by decide +kernel)
  exact ⟨⟨g,by decide,by decide,by decide,by decide⟩,by decide,by decide⟩

#print axioms small_ok
#print axioms large_ok
end Strip
