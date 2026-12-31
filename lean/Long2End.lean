import LongRoute
import Long2Part0
import Long2Part1
import Long2Part2
import Long2Part3
import Long2Part4
import Long2Part5
import Long2Part6
import Long2Part7
import Long2Part8
import Long2Part9
import Long2Part10
import Long2Part11
import Long2Part12
import Long2Part13
import Long2Part14
import Long2Part15
import Long2Part16
import Long2Part17
import Long2Part18
import Long2Part19
import Long2Part20
import Long2Part21
import Long2Part22
import Long2Part23
import Long2Part24
import Long2Part25
namespace Eleven.V2
open Tiles
set_option maxRecDepth 4096
set_option maxHeartbeats 6000000

def labels : Groups := (((((((((((((((((((((((((cards0.map Prod.fst ++ cards1.map Prod.fst) ++ cards2.map Prod.fst) ++ cards3.map Prod.fst) ++ cards4.map Prod.fst) ++ cards5.map Prod.fst) ++ cards6.map Prod.fst) ++ cards7.map Prod.fst) ++ cards8.map Prod.fst) ++ cards9.map Prod.fst) ++ cards10.map Prod.fst) ++ cards11.map Prod.fst) ++ cards12.map Prod.fst) ++ cards13.map Prod.fst) ++ cards14.map Prod.fst) ++ cards15.map Prod.fst) ++ cards16.map Prod.fst) ++ cards17.map Prod.fst) ++ cards18.map Prod.fst) ++ cards19.map Prod.fst) ++ cards20.map Prod.fst) ++ cards21.map Prod.fst) ++ cards22.map Prod.fst) ++ cards23.map Prod.fst) ++ cards24.map Prod.fst) ++ cards25.map Prod.fst)

theorem pass {l V : List Nat} (h : Wide 2 l V) : Avoid l labels :=
  join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (chapter h ok0) (chapter h ok1)) (chapter h ok2)) (chapter h ok3)) (chapter h ok4)) (chapter h ok5)) (chapter h ok6)) (chapter h ok7)) (chapter h ok8)) (chapter h ok9)) (chapter h ok10)) (chapter h ok11)) (chapter h ok12)) (chapter h ok13)) (chapter h ok14)) (chapter h ok15)) (chapter h ok16)) (chapter h ok17)) (chapter h ok18)) (chapter h ok19)) (chapter h ok20)) (chapter h ok21)) (chapter h ok22)) (chapter h ok23)) (chapter h ok24)) (chapter h ok25)

#print axioms pass

def route : Cases := (.split 141 (.leaf [[141], [1, 46, 61, 66, 91], [6, 21, 51, 56, 76, 106, 136], [11, 26, 41, 81, 96, 121, 126], [16, 31, 36, 71, 86, 101, 111, 131], [116, 146]]) (.split 6 (.leaf [[6], [1, 61, 66, 91], [11, 41, 81, 96, 121, 126], [16, 31, 36, 71, 86, 111], [21, 46, 51, 56, 76, 106, 131, 136], [26, 101, 116, 146]]) (.split 11 (.leaf [[11], [1, 116], [16, 31, 36, 71, 86, 111], [21, 51, 56, 76, 106, 136], [26, 41, 81, 96, 121, 126], [46, 61, 66, 91, 101, 131, 146]]) (.leaf [[1], [16, 31, 36, 71, 86, 111], [21, 51, 56, 76, 106, 136], [26, 41, 81, 96, 121, 126], [46, 61, 66, 91, 101, 131], [116, 146]]))))

theorem covers : certify 2 route labels=true := by decide +kernel

theorem bound : Limit 2 := guarded (by decide) covers pass

#print axioms covers
#print axioms bound
end Eleven.V2
