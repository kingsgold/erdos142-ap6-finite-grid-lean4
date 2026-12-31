import LongRoute
import Long1Part0
import Long1Part1
import Long1Part2
import Long1Part3
import Long1Part4
import Long1Part5
import Long1Part6
import Long1Part7
import Long1Part8
import Long1Part9
import Long1Part10
import Long1Part11
import Long1Part12
import Long1Part13
import Long1Part14
import Long1Part15
import Long1Part16
import Long1Part17
namespace Eleven.V1
open Tiles
set_option maxRecDepth 4096
set_option maxHeartbeats 6000000

def labels : Groups := (((((((((((((((((cards0.map Prod.fst ++ cards1.map Prod.fst) ++ cards2.map Prod.fst) ++ cards3.map Prod.fst) ++ cards4.map Prod.fst) ++ cards5.map Prod.fst) ++ cards6.map Prod.fst) ++ cards7.map Prod.fst) ++ cards8.map Prod.fst) ++ cards9.map Prod.fst) ++ cards10.map Prod.fst) ++ cards11.map Prod.fst) ++ cards12.map Prod.fst) ++ cards13.map Prod.fst) ++ cards14.map Prod.fst) ++ cards15.map Prod.fst) ++ cards16.map Prod.fst) ++ cards17.map Prod.fst)

theorem pass {l V : List Nat} (h : Wide 1 l V) : Avoid l labels :=
  join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (chapter h ok0) (chapter h ok1)) (chapter h ok2)) (chapter h ok3)) (chapter h ok4)) (chapter h ok5)) (chapter h ok6)) (chapter h ok7)) (chapter h ok8)) (chapter h ok9)) (chapter h ok10)) (chapter h ok11)) (chapter h ok12)) (chapter h ok13)) (chapter h ok14)) (chapter h ok15)) (chapter h ok16)) (chapter h ok17)

#print axioms pass

def route : Cases := (.split 6 (.leaf [[6], [1, 61, 116], [11, 66, 76, 81, 111, 121, 126], [16, 36, 41, 56, 86, 141], [21, 26, 31, 51, 96, 101, 136], [46, 71, 91, 106, 131, 146]]) (.leaf [[1], [11, 66, 76, 81, 111, 121, 126], [16, 36, 41, 56, 86, 141], [21, 46, 71, 91, 106, 131], [26, 31, 51, 96, 101, 136], [61, 116, 146]]))

theorem covers : certify 1 route labels=true := by decide +kernel

theorem bound : Limit 1 := guarded (by decide) covers pass

#print axioms covers
#print axioms bound
end Eleven.V1
