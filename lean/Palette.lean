import Frame
import Part0
import Part1
import Part2
import Part3
import Part4
import Part5
import Part6
import Part7
import Part8
import Part9
import Part10
import Part11
import Part12
import Part13
import Part14
import Part15
import Part16
import Part17
namespace Tiles
open Saturation
set_option maxHeartbeats 4500000
set_option maxRecDepth 4096

def bags : Groups := [[1, 56], [6, 21, 26, 51, 71, 101, 111, 126], [11, 66, 81, 96, 121, 131, 136, 141], [16, 36, 46, 76, 106, 146]]
def labels : Groups := (((((((((((((((((part0.map Prod.fst ++ part1.map Prod.fst) ++ part2.map Prod.fst) ++ part3.map Prod.fst) ++ part4.map Prod.fst) ++ part5.map Prod.fst) ++ part6.map Prod.fst) ++ part7.map Prod.fst) ++ part8.map Prod.fst) ++ part9.map Prod.fst) ++ part10.map Prod.fst) ++ part11.map Prod.fst) ++ part12.map Prod.fst) ++ part13.map Prod.fst) ++ part14.map Prod.fst) ++ part15.map Prod.fst) ++ part16.map Prod.fst) ++ part17.map Prod.fst)

theorem scheme_ok : layout bags labels = true := by decide +kernel

theorem blocks {l V : List Nat} (h : Case l V) : Avoid l labels :=
  join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (ban h pass0) (ban h pass1)) (ban h pass2)) (ban h pass3)) (ban h pass4)) (ban h pass5)) (ban h pass6)) (ban h pass7)) (ban h pass8)) (ban h pass9)) (ban h pass10)) (ban h pass11)) (ban h pass12)) (ban h pass13)) (ban h pass14)) (ban h pass15)) (ban h pass16)) (ban h pass17)

theorem four_sites : Bound := by
  intro l U V f fx su sv du dv lu lv large
  exact combine scheme_ok blocks f fx su sv du dv lu lv large

theorem sharp : (∀ s, Dense s → s.length≤95) ∧ (∃ s, Dense s ∧ s.length=95) :=
  dense_result four_sites

theorem reduce (rem : Left) : PairCut.OpenCases := back four_sites rem

theorem remaining (rem : Left) : ResidualCheck := PairCut.remaining (reduce rem)

#print axioms scheme_ok
#print axioms blocks
#print axioms four_sites
#print axioms sharp
#print axioms reduce
#print axioms remaining
end Tiles
