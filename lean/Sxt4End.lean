import Guards
import Sxt4Part0
import Sxt4Part1
import Sxt4Part2
import Sxt4Part3
import Sxt4Part4
import Sxt4Part5
import Sxt4Part6
import Sxt4Part7
import Sxt4Part8
import Sxt4Part9
import Sxt4Part10
import Sxt4Part11
import Sxt4Part12
import Sxt4Part13
import Sxt4Part14
import Sxt4Part15
import Sxt4Part16
import Sxt4Part17
import Sxt4Part18
import Sxt4Part19
import Sxt4Part20
import Sxt4Part21
import Sxt4Part22
import Sxt4Part23
import Sxt4Part24
import Sxt4Part25
import Sxt4Part26
import Sxt4Part27
import Sxt4Part28
import Sxt4Part29
import Sxt4Part30
import Sxt4Part31
import Sxt4Part32
import Sxt4Part33
import Sxt4Part34
import Sxt4Part35
import Sxt4Part36
import Sxt4Part37
import Sxt4Part38
import Sxt4Part39
import Sxt4Part40
import Sxt4Part41
import Sxt4Part42
import Sxt4Part43
namespace Sextant.V4
open Tiles
set_option maxRecDepth 4096
set_option maxHeartbeats 6000000

def labels : Groups := (((((((((((((((((((((((((((((((((((((((((((cards0.map Prod.fst ++ cards1.map Prod.fst) ++ cards2.map Prod.fst) ++ cards3.map Prod.fst) ++ cards4.map Prod.fst) ++ cards5.map Prod.fst) ++ cards6.map Prod.fst) ++ cards7.map Prod.fst) ++ cards8.map Prod.fst) ++ cards9.map Prod.fst) ++ cards10.map Prod.fst) ++ cards11.map Prod.fst) ++ cards12.map Prod.fst) ++ cards13.map Prod.fst) ++ cards14.map Prod.fst) ++ cards15.map Prod.fst) ++ cards16.map Prod.fst) ++ cards17.map Prod.fst) ++ cards18.map Prod.fst) ++ cards19.map Prod.fst) ++ cards20.map Prod.fst) ++ cards21.map Prod.fst) ++ cards22.map Prod.fst) ++ cards23.map Prod.fst) ++ cards24.map Prod.fst) ++ cards25.map Prod.fst) ++ cards26.map Prod.fst) ++ cards27.map Prod.fst) ++ cards28.map Prod.fst) ++ cards29.map Prod.fst) ++ cards30.map Prod.fst) ++ cards31.map Prod.fst) ++ cards32.map Prod.fst) ++ cards33.map Prod.fst) ++ cards34.map Prod.fst) ++ cards35.map Prod.fst) ++ cards36.map Prod.fst) ++ cards37.map Prod.fst) ++ cards38.map Prod.fst) ++ cards39.map Prod.fst) ++ cards40.map Prod.fst) ++ cards41.map Prod.fst) ++ cards42.map Prod.fst) ++ cards43.map Prod.fst)

theorem pass {l V : List Nat} (h : Wide 4 l V) : Avoid l labels :=
  join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (chapter h ok0) (chapter h ok1)) (chapter h ok2)) (chapter h ok3)) (chapter h ok4)) (chapter h ok5)) (chapter h ok6)) (chapter h ok7)) (chapter h ok8)) (chapter h ok9)) (chapter h ok10)) (chapter h ok11)) (chapter h ok12)) (chapter h ok13)) (chapter h ok14)) (chapter h ok15)) (chapter h ok16)) (chapter h ok17)) (chapter h ok18)) (chapter h ok19)) (chapter h ok20)) (chapter h ok21)) (chapter h ok22)) (chapter h ok23)) (chapter h ok24)) (chapter h ok25)) (chapter h ok26)) (chapter h ok27)) (chapter h ok28)) (chapter h ok29)) (chapter h ok30)) (chapter h ok31)) (chapter h ok32)) (chapter h ok33)) (chapter h ok34)) (chapter h ok35)) (chapter h ok36)) (chapter h ok37)) (chapter h ok38)) (chapter h ok39)) (chapter h ok40)) (chapter h ok41)) (chapter h ok42)) (chapter h ok43)

#print axioms pass

def pivots : List Nat := [144]
def tables : List Groups := [[[144], [4, 49, 59, 74, 89, 94, 104], [9, 14, 34, 54, 99, 124, 129], [19, 44, 64, 69, 84, 114, 119, 134], [24, 29, 39, 79, 109, 139]], [[4], [9, 49, 59, 74, 89, 94, 104], [14, 34, 54, 99, 124, 129], [19, 44, 64, 69, 84, 114, 119, 134], [24, 29, 39, 79, 109, 139]]]

theorem covers : certify 4 pivots tables labels=true := by decide +kernel

theorem bound : Limit 4 := guarded (by decide) covers pass

#print axioms covers
#print axioms bound
end Sextant.V4
