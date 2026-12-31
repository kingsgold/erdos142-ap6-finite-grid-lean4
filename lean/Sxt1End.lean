import Guards
import Sxt1Part0
import Sxt1Part1
import Sxt1Part2
import Sxt1Part3
import Sxt1Part4
import Sxt1Part5
import Sxt1Part6
import Sxt1Part7
import Sxt1Part8
import Sxt1Part9
import Sxt1Part10
import Sxt1Part11
import Sxt1Part12
import Sxt1Part13
import Sxt1Part14
import Sxt1Part15
import Sxt1Part16
import Sxt1Part17
import Sxt1Part18
import Sxt1Part19
import Sxt1Part20
import Sxt1Part21
import Sxt1Part22
import Sxt1Part23
import Sxt1Part24
import Sxt1Part25
import Sxt1Part26
import Sxt1Part27
import Sxt1Part28
import Sxt1Part29
namespace Sextant.V1
open Tiles
set_option maxRecDepth 4096
set_option maxHeartbeats 6000000

def labels : Groups := (((((((((((((((((((((((((((((cards0.map Prod.fst ++ cards1.map Prod.fst) ++ cards2.map Prod.fst) ++ cards3.map Prod.fst) ++ cards4.map Prod.fst) ++ cards5.map Prod.fst) ++ cards6.map Prod.fst) ++ cards7.map Prod.fst) ++ cards8.map Prod.fst) ++ cards9.map Prod.fst) ++ cards10.map Prod.fst) ++ cards11.map Prod.fst) ++ cards12.map Prod.fst) ++ cards13.map Prod.fst) ++ cards14.map Prod.fst) ++ cards15.map Prod.fst) ++ cards16.map Prod.fst) ++ cards17.map Prod.fst) ++ cards18.map Prod.fst) ++ cards19.map Prod.fst) ++ cards20.map Prod.fst) ++ cards21.map Prod.fst) ++ cards22.map Prod.fst) ++ cards23.map Prod.fst) ++ cards24.map Prod.fst) ++ cards25.map Prod.fst) ++ cards26.map Prod.fst) ++ cards27.map Prod.fst) ++ cards28.map Prod.fst) ++ cards29.map Prod.fst)

theorem pass {l V : List Nat} (h : Wide 1 l V) : Avoid l labels :=
  join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (chapter h ok0) (chapter h ok1)) (chapter h ok2)) (chapter h ok3)) (chapter h ok4)) (chapter h ok5)) (chapter h ok6)) (chapter h ok7)) (chapter h ok8)) (chapter h ok9)) (chapter h ok10)) (chapter h ok11)) (chapter h ok12)) (chapter h ok13)) (chapter h ok14)) (chapter h ok15)) (chapter h ok16)) (chapter h ok17)) (chapter h ok18)) (chapter h ok19)) (chapter h ok20)) (chapter h ok21)) (chapter h ok22)) (chapter h ok23)) (chapter h ok24)) (chapter h ok25)) (chapter h ok26)) (chapter h ok27)) (chapter h ok28)) (chapter h ok29)

#print axioms pass

def pivots : List Nat := [4, 144]
def tables : List Groups := [[[4], [9, 64, 84, 89, 94, 119, 124], [14, 29, 34, 49, 59, 74, 99, 139], [19, 44, 69, 104, 114, 129, 144], [24, 39, 54, 79, 109, 134]], [[144], [9, 14, 64, 84, 89, 94, 99, 119, 124], [19, 44, 69, 104, 114, 129], [24, 39, 54, 79, 109, 134], [29, 34, 49, 59, 74, 139]], [[9, 64, 84, 89, 124], [14, 34, 94, 99, 119], [19, 44, 69, 104, 114, 129], [24, 39, 54, 79, 109, 134], [29, 49, 59, 74, 139]]]

theorem covers : certify 1 pivots tables labels=true := by decide +kernel

theorem bound : Limit 1 := guarded (by decide) covers pass

#print axioms covers
#print axioms bound
end Sextant.V1
