import Pair
namespace PairCut
open Rim Packed
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

-- Mixed hints are (start, stride), and keys are dense-column row masks.
def p141 : Plan where
  pins := [131, 136]
  groups := [[20, 22, 25, 26, 27], [20, 23, 25, 26, 27], [20, 24, 25, 26, 27], [22, 23, 25, 26, 27], [23, 24, 25, 26, 27], [23, 25, 26, 27, 28]]
  bans := [(20, [(75, 14), (92, 11)]), (22, [(95, 9)]), (23, [(100, 9), (112, 6), (79, 13)]), (24, [(99, 8)]), (25, [(125, 3), (127, 1)]), (26, [(130, 3), (129, 1)]), (27, [(134, 2), (134, 1)]), (28, [(127, 4)])]
  keys := [292518879, 552565727, 561495535, 812612575, 813153775, 813424375, 813558751, 813559675, 820739039, 820764407, 820992991, 821000927, 821001175, 826142191, 826142575, 826209775, 828865503, 828882415, 829373407, 829389279, 829389775, 829398511, 833584367]
  seed := [(127, 4), (88, 12), (108, 7), (95, 9), (75, 14), (118, 6), (123, 4), (99, 8), (100, 9)]
  extra := []

theorem ok141 : Certified p141 := by
  refine ⟨?_,?_,?_⟩
  · unfold complete; decide
  · decide
  · decide

theorem final141 : solid p141 = low N := by decide

#print axioms ok141
#print axioms final141
end PairCut
