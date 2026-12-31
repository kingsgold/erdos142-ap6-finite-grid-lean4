import Guards
import Sxt2Part0
import Sxt2Part1
import Sxt2Part2
import Sxt2Part3
import Sxt2Part4
import Sxt2Part5
import Sxt2Part6
import Sxt2Part7
import Sxt2Part8
import Sxt2Part9
import Sxt2Part10
import Sxt2Part11
import Sxt2Part12
import Sxt2Part13
import Sxt2Part14
import Sxt2Part15
import Sxt2Part16
import Sxt2Part17
import Sxt2Part18
import Sxt2Part19
import Sxt2Part20
import Sxt2Part21
import Sxt2Part22
import Sxt2Part23
import Sxt2Part24
import Sxt2Part25
import Sxt2Part26
import Sxt2Part27
namespace Sextant.V2
open Tiles
set_option maxRecDepth 4096
set_option maxHeartbeats 6000000

def labels : Groups := (((((((((((((((((((((((((((cards0.map Prod.fst ++ cards1.map Prod.fst) ++ cards2.map Prod.fst) ++ cards3.map Prod.fst) ++ cards4.map Prod.fst) ++ cards5.map Prod.fst) ++ cards6.map Prod.fst) ++ cards7.map Prod.fst) ++ cards8.map Prod.fst) ++ cards9.map Prod.fst) ++ cards10.map Prod.fst) ++ cards11.map Prod.fst) ++ cards12.map Prod.fst) ++ cards13.map Prod.fst) ++ cards14.map Prod.fst) ++ cards15.map Prod.fst) ++ cards16.map Prod.fst) ++ cards17.map Prod.fst) ++ cards18.map Prod.fst) ++ cards19.map Prod.fst) ++ cards20.map Prod.fst) ++ cards21.map Prod.fst) ++ cards22.map Prod.fst) ++ cards23.map Prod.fst) ++ cards24.map Prod.fst) ++ cards25.map Prod.fst) ++ cards26.map Prod.fst) ++ cards27.map Prod.fst)

theorem pass {l V : List Nat} (h : Wide 2 l V) : Avoid l labels :=
  join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (chapter h ok0) (chapter h ok1)) (chapter h ok2)) (chapter h ok3)) (chapter h ok4)) (chapter h ok5)) (chapter h ok6)) (chapter h ok7)) (chapter h ok8)) (chapter h ok9)) (chapter h ok10)) (chapter h ok11)) (chapter h ok12)) (chapter h ok13)) (chapter h ok14)) (chapter h ok15)) (chapter h ok16)) (chapter h ok17)) (chapter h ok18)) (chapter h ok19)) (chapter h ok20)) (chapter h ok21)) (chapter h ok22)) (chapter h ok23)) (chapter h ok24)) (chapter h ok25)) (chapter h ok26)) (chapter h ok27)

#print axioms pass

def pivots : List Nat := [144]
def tables : List Groups := [[[144], [4, 34, 54, 64, 89, 109, 119, 124], [9, 14, 59, 74, 99, 114, 129], [19, 39, 44, 79, 104, 134], [24, 29, 49, 69, 84, 94, 139]], [[4, 34, 89], [9, 54, 64, 109, 119, 124], [14, 59, 74, 99, 114, 129], [19, 39, 44, 79, 104, 134], [24, 29, 49, 69, 84, 94, 139]]]

theorem covers : certify 2 pivots tables labels=true := by decide +kernel

theorem bound : Limit 2 := guarded (by decide) covers pass

#print axioms covers
#print axioms bound
end Sextant.V2
