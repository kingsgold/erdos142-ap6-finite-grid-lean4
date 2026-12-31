import TrayRoute
import Tray1Part0
import Tray1Part1
import Tray1Part2
import Tray1Part3
import Tray1Part4
import Tray1Part5
import Tray1Part6
import Tray1Part7
import Tray1Part8
import Tray1Part9
import Tray1Part10
import Tray1Part11
import Tray1Part12
import Tray1Part13
import Tray1Part14
import Tray1Part15
import Tray1Part16
import Tray1Part17
import Tray1Part18
import Tray1Part19
namespace Trays.V1
open Tiles
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

def colors : Groups := [[4, 34, 39, 59, 64, 89, 129], [9, 24, 29, 69, 79, 94, 124, 134], [14, 19, 54, 99, 104, 119, 139], [44, 49, 74, 84, 109, 114, 144]]
def labels : Groups := (((((((((((((((((((cards0.map Prod.fst ++ cards1.map Prod.fst) ++ cards2.map Prod.fst) ++ cards3.map Prod.fst) ++ cards4.map Prod.fst) ++ cards5.map Prod.fst) ++ cards6.map Prod.fst) ++ cards7.map Prod.fst) ++ cards8.map Prod.fst) ++ cards9.map Prod.fst) ++ cards10.map Prod.fst) ++ cards11.map Prod.fst) ++ cards12.map Prod.fst) ++ cards13.map Prod.fst) ++ cards14.map Prod.fst) ++ cards15.map Prod.fst) ++ cards16.map Prod.fst) ++ cards17.map Prod.fst) ++ cards18.map Prod.fst) ++ cards19.map Prod.fst)

theorem partition : layout colors labels=true := by decide +kernel

theorem pass {l V : List Nat} (h : Wide 1 l V) : Avoid l labels :=
  join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (chapter h ok0) (chapter h ok1)) (chapter h ok2)) (chapter h ok3)) (chapter h ok4)) (chapter h ok5)) (chapter h ok6)) (chapter h ok7)) (chapter h ok8)) (chapter h ok9)) (chapter h ok10)) (chapter h ok11)) (chapter h ok12)) (chapter h ok13)) (chapter h ok14)) (chapter h ok15)) (chapter h ok16)) (chapter h ok17)) (chapter h ok18)) (chapter h ok19)

theorem bound : Limit 1 := four (by unfold Valid; decide) partition (by decide) pass

#print axioms partition
#print axioms pass
#print axioms bound
end Trays.V1
