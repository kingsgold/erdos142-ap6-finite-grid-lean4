import LongRoute
import Long0Part0
import Long0Part1
import Long0Part2
import Long0Part3
import Long0Part4
import Long0Part5
import Long0Part6
import Long0Part7
import Long0Part8
import Long0Part9
import Long0Part10
import Long0Part11
import Long0Part12
import Long0Part13
import Long0Part14
import Long0Part15
import Long0Part16
import Long0Part17
namespace Eleven.V0
open Tiles
set_option maxRecDepth 4096
set_option maxHeartbeats 6000000

def labels : Groups := (((((((((((((((((cards0.map Prod.fst ++ cards1.map Prod.fst) ++ cards2.map Prod.fst) ++ cards3.map Prod.fst) ++ cards4.map Prod.fst) ++ cards5.map Prod.fst) ++ cards6.map Prod.fst) ++ cards7.map Prod.fst) ++ cards8.map Prod.fst) ++ cards9.map Prod.fst) ++ cards10.map Prod.fst) ++ cards11.map Prod.fst) ++ cards12.map Prod.fst) ++ cards13.map Prod.fst) ++ cards14.map Prod.fst) ++ cards15.map Prod.fst) ++ cards16.map Prod.fst) ++ cards17.map Prod.fst)

theorem pass {l V : List Nat} (h : Wide 0 l V) : Avoid l labels :=
  join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (chapter h ok0) (chapter h ok1)) (chapter h ok2)) (chapter h ok3)) (chapter h ok4)) (chapter h ok5)) (chapter h ok6)) (chapter h ok7)) (chapter h ok8)) (chapter h ok9)) (chapter h ok10)) (chapter h ok11)) (chapter h ok12)) (chapter h ok13)) (chapter h ok14)) (chapter h ok15)) (chapter h ok16)) (chapter h ok17)

#print axioms pass

def route : Cases := (.split 7 (.leaf [[7], [2, 32], [12, 37, 52, 87, 112, 122, 127], [17, 47, 62, 107, 117, 142], [22, 27, 42, 72, 92, 97, 132], [57, 67, 77, 82, 102, 137, 147]]) (.leaf [[2], [12, 37, 52, 87, 112, 122, 127], [17, 47, 62, 107, 117, 142], [22, 27, 42, 72, 92, 97, 132], [32, 57, 67, 77, 82, 102, 137], [147]]))

theorem covers : certify 0 route labels=true := by decide +kernel

theorem bound : Limit 0 := guarded (by decide) covers pass

#print axioms covers
#print axioms bound
end Eleven.V0
