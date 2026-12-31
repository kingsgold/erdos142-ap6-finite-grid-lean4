import Guards
import Sxt0Part0
import Sxt0Part1
import Sxt0Part2
import Sxt0Part3
import Sxt0Part4
import Sxt0Part5
import Sxt0Part6
import Sxt0Part7
import Sxt0Part8
import Sxt0Part9
import Sxt0Part10
import Sxt0Part11
import Sxt0Part12
import Sxt0Part13
import Sxt0Part14
import Sxt0Part15
import Sxt0Part16
import Sxt0Part17
import Sxt0Part18
import Sxt0Part19
import Sxt0Part20
import Sxt0Part21
import Sxt0Part22
import Sxt0Part23
import Sxt0Part24
import Sxt0Part25
import Sxt0Part26
import Sxt0Part27
import Sxt0Part28
import Sxt0Part29
namespace Sextant.V0
open Tiles
set_option maxRecDepth 4096
set_option maxHeartbeats 6000000

def labels : Groups := (((((((((((((((((((((((((((((cards0.map Prod.fst ++ cards1.map Prod.fst) ++ cards2.map Prod.fst) ++ cards3.map Prod.fst) ++ cards4.map Prod.fst) ++ cards5.map Prod.fst) ++ cards6.map Prod.fst) ++ cards7.map Prod.fst) ++ cards8.map Prod.fst) ++ cards9.map Prod.fst) ++ cards10.map Prod.fst) ++ cards11.map Prod.fst) ++ cards12.map Prod.fst) ++ cards13.map Prod.fst) ++ cards14.map Prod.fst) ++ cards15.map Prod.fst) ++ cards16.map Prod.fst) ++ cards17.map Prod.fst) ++ cards18.map Prod.fst) ++ cards19.map Prod.fst) ++ cards20.map Prod.fst) ++ cards21.map Prod.fst) ++ cards22.map Prod.fst) ++ cards23.map Prod.fst) ++ cards24.map Prod.fst) ++ cards25.map Prod.fst) ++ cards26.map Prod.fst) ++ cards27.map Prod.fst) ++ cards28.map Prod.fst) ++ cards29.map Prod.fst)

theorem pass {l V : List Nat} (h : Wide 0 l V) : Avoid l labels :=
  join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (chapter h ok0) (chapter h ok1)) (chapter h ok2)) (chapter h ok3)) (chapter h ok4)) (chapter h ok5)) (chapter h ok6)) (chapter h ok7)) (chapter h ok8)) (chapter h ok9)) (chapter h ok10)) (chapter h ok11)) (chapter h ok12)) (chapter h ok13)) (chapter h ok14)) (chapter h ok15)) (chapter h ok16)) (chapter h ok17)) (chapter h ok18)) (chapter h ok19)) (chapter h ok20)) (chapter h ok21)) (chapter h ok22)) (chapter h ok23)) (chapter h ok24)) (chapter h ok25)) (chapter h ok26)) (chapter h ok27)) (chapter h ok28)) (chapter h ok29)

#print axioms pass

def pivots : List Nat := [134, 144]
def tables : List Groups := [[[134], [4, 19, 29, 64, 74, 84, 139], [9, 59, 94, 104, 129], [14, 34, 49, 54, 89, 99, 114, 144], [24, 39, 44, 69, 79, 109, 119, 124]], [[144], [4, 34, 49, 54, 89, 99, 114], [9, 14, 59, 94, 104, 129], [19, 29, 64, 74, 84, 139], [24, 39, 44, 69, 79, 109, 119, 124]], [[4, 89], [9, 59, 94, 104, 129], [14, 34, 49, 54, 99, 114], [19, 29, 64, 74, 84, 139], [24, 39, 44, 69, 79, 109, 119, 124]]]

theorem covers : certify 0 pivots tables labels=true := by decide +kernel

theorem bound : Limit 0 := guarded (by decide) covers pass

#print axioms covers
#print axioms bound
end Sextant.V0
