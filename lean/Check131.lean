import Pair
namespace PairCut
open Rim Packed
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

-- Mixed hints are (start, stride), and keys are dense-column row masks.
def p131 : Plan where
  pins := [136, 141]
  groups := [[23, 24, 26, 27, 28], [23, 25, 26, 27, 28], [24, 25, 26, 27, 28]]
  bans := [(23, [(100, 9), (112, 6)]), (24, [(117, 6)]), (25, [(124, 4)]), (26, [(130, 3), (132, 1)]), (27, [(134, 2), (134, 1)]), (28, [(139, 1), (135, 2)])]
  keys := [552565727, 553106927, 553377527, 561495535, 578677727]
  seed := [(88, 12), (124, 4), (118, 6), (92, 11), (117, 6), (100, 9)]
  extra := [[(2, 1)], [(3, 2)], [(13, 1)], [(17, 1)], [(2, 6), (5, 7)], [(3, 7)], [(3, 11), (32, 4)], [(9, 8)], [(7, 13)], [(15, 18), (43, 2)], [(2, 18)], [(17, 22)], [(3, 21)], [(43, 7), (59, 4)], [(44, 16)], [(75, 6)], [(50, 18)], [(40, 17)], [(83, 13)], [(99, 2), (97, 1)], [(49, 19)], [(39, 18)], [(20, 24)], [(105, 8)], [(74, 13)]]

theorem ok131 : Certified p131 := by
  refine ⟨?_,?_,?_⟩
  · unfold complete; decide
  · decide
  · decide

theorem final131 : shuts p131 = true := by decide

#print axioms ok131
#print axioms final131
end PairCut
