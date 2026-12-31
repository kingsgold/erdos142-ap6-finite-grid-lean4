import TrayRoute
import Tray2Part0
import Tray2Part1
import Tray2Part2
import Tray2Part3
import Tray2Part4
import Tray2Part5
import Tray2Part6
import Tray2Part7
import Tray2Part8
import Tray2Part9
import Tray2Part10
import Tray2Part11
import Tray2Part12
import Tray2Part13
import Tray2Part14
import Tray2Part15
import Tray2Part16
import Tray2Part17
import Tray2Part18
namespace Trays.V2
open Tiles
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

def colors : Groups := [[4, 34, 39, 69, 89, 114, 129], [9, 54, 64, 74, 79, 104, 134], [14, 19, 44, 84, 99, 124, 139], [24, 29, 49, 59, 94, 109, 119, 144]]
def labels : Groups := ((((((((((((((((((cards0.map Prod.fst ++ cards1.map Prod.fst) ++ cards2.map Prod.fst) ++ cards3.map Prod.fst) ++ cards4.map Prod.fst) ++ cards5.map Prod.fst) ++ cards6.map Prod.fst) ++ cards7.map Prod.fst) ++ cards8.map Prod.fst) ++ cards9.map Prod.fst) ++ cards10.map Prod.fst) ++ cards11.map Prod.fst) ++ cards12.map Prod.fst) ++ cards13.map Prod.fst) ++ cards14.map Prod.fst) ++ cards15.map Prod.fst) ++ cards16.map Prod.fst) ++ cards17.map Prod.fst) ++ cards18.map Prod.fst)

theorem partition : layout colors labels=true := by decide +kernel

theorem pass {l V : List Nat} (h : Wide 2 l V) : Avoid l labels :=
  join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (chapter h ok0) (chapter h ok1)) (chapter h ok2)) (chapter h ok3)) (chapter h ok4)) (chapter h ok5)) (chapter h ok6)) (chapter h ok7)) (chapter h ok8)) (chapter h ok9)) (chapter h ok10)) (chapter h ok11)) (chapter h ok12)) (chapter h ok13)) (chapter h ok14)) (chapter h ok15)) (chapter h ok16)) (chapter h ok17)) (chapter h ok18)

theorem bound : Limit 2 := four (by unfold Valid; decide) partition (by decide) pass

#print axioms partition
#print axioms pass
#print axioms bound
end Trays.V2
