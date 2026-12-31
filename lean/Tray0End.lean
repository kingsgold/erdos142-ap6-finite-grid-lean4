import TrayRoute
import Tray0Part0
import Tray0Part1
import Tray0Part2
import Tray0Part3
import Tray0Part4
import Tray0Part5
import Tray0Part6
import Tray0Part7
import Tray0Part8
import Tray0Part9
import Tray0Part10
import Tray0Part11
import Tray0Part12
import Tray0Part13
import Tray0Part14
import Tray0Part15
import Tray0Part16
import Tray0Part17
import Tray0Part18
import Tray0Part19
namespace Trays.V0
open Tiles
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

def colors : Groups := [[4, 29, 59, 64, 69, 89], [9, 24, 34, 49, 104, 114, 144], [14, 39, 44, 74, 79, 109, 119, 139], [19, 54, 84, 94, 99, 124, 129, 134]]
def labels : Groups := (((((((((((((((((((cards0.map Prod.fst ++ cards1.map Prod.fst) ++ cards2.map Prod.fst) ++ cards3.map Prod.fst) ++ cards4.map Prod.fst) ++ cards5.map Prod.fst) ++ cards6.map Prod.fst) ++ cards7.map Prod.fst) ++ cards8.map Prod.fst) ++ cards9.map Prod.fst) ++ cards10.map Prod.fst) ++ cards11.map Prod.fst) ++ cards12.map Prod.fst) ++ cards13.map Prod.fst) ++ cards14.map Prod.fst) ++ cards15.map Prod.fst) ++ cards16.map Prod.fst) ++ cards17.map Prod.fst) ++ cards18.map Prod.fst) ++ cards19.map Prod.fst)

theorem partition : layout colors labels=true := by decide +kernel

theorem pass {l V : List Nat} (h : Wide 0 l V) : Avoid l labels :=
  join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (chapter h ok0) (chapter h ok1)) (chapter h ok2)) (chapter h ok3)) (chapter h ok4)) (chapter h ok5)) (chapter h ok6)) (chapter h ok7)) (chapter h ok8)) (chapter h ok9)) (chapter h ok10)) (chapter h ok11)) (chapter h ok12)) (chapter h ok13)) (chapter h ok14)) (chapter h ok15)) (chapter h ok16)) (chapter h ok17)) (chapter h ok18)) (chapter h ok19)

theorem bound : Limit 0 := four (by unfold Valid; decide) partition (by decide) pass

#print axioms partition
#print axioms pass
#print axioms bound
end Trays.V0
