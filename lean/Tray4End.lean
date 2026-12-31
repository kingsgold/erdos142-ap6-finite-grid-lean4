import TrayRoute
import Tray4Part0
import Tray4Part1
import Tray4Part2
import Tray4Part3
import Tray4Part4
import Tray4Part5
import Tray4Part6
import Tray4Part7
import Tray4Part8
import Tray4Part9
import Tray4Part10
import Tray4Part11
import Tray4Part12
import Tray4Part13
import Tray4Part14
import Tray4Part15
import Tray4Part16
import Tray4Part17
import Tray4Part18
import Tray4Part19
import Tray4Part20
import Tray4Part21
import Tray4Part22
import Tray4Part23
import Tray4Part24
import Tray4Part25
import Tray4Part26
import Tray4Part27
import Tray4Part28
namespace Trays.V4
open Tiles
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

def colors : Groups := [[4, 64, 69, 89, 94, 114], [9, 24, 49, 74, 99, 124, 129, 134], [14, 19, 34, 44, 79, 104, 119, 139], [29, 39, 54, 59, 84, 109, 144]]
def labels : Groups := ((((((((((((((((((((((((((((cards0.map Prod.fst ++ cards1.map Prod.fst) ++ cards2.map Prod.fst) ++ cards3.map Prod.fst) ++ cards4.map Prod.fst) ++ cards5.map Prod.fst) ++ cards6.map Prod.fst) ++ cards7.map Prod.fst) ++ cards8.map Prod.fst) ++ cards9.map Prod.fst) ++ cards10.map Prod.fst) ++ cards11.map Prod.fst) ++ cards12.map Prod.fst) ++ cards13.map Prod.fst) ++ cards14.map Prod.fst) ++ cards15.map Prod.fst) ++ cards16.map Prod.fst) ++ cards17.map Prod.fst) ++ cards18.map Prod.fst) ++ cards19.map Prod.fst) ++ cards20.map Prod.fst) ++ cards21.map Prod.fst) ++ cards22.map Prod.fst) ++ cards23.map Prod.fst) ++ cards24.map Prod.fst) ++ cards25.map Prod.fst) ++ cards26.map Prod.fst) ++ cards27.map Prod.fst) ++ cards28.map Prod.fst)

theorem partition : layout colors labels=true := by decide +kernel

theorem pass {l V : List Nat} (h : Wide 4 l V) : Avoid l labels :=
  join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (chapter h ok0) (chapter h ok1)) (chapter h ok2)) (chapter h ok3)) (chapter h ok4)) (chapter h ok5)) (chapter h ok6)) (chapter h ok7)) (chapter h ok8)) (chapter h ok9)) (chapter h ok10)) (chapter h ok11)) (chapter h ok12)) (chapter h ok13)) (chapter h ok14)) (chapter h ok15)) (chapter h ok16)) (chapter h ok17)) (chapter h ok18)) (chapter h ok19)) (chapter h ok20)) (chapter h ok21)) (chapter h ok22)) (chapter h ok23)) (chapter h ok24)) (chapter h ok25)) (chapter h ok26)) (chapter h ok27)) (chapter h ok28)

theorem bound : Limit 4 := four (by unfold Valid; decide) partition (by decide) pass

#print axioms partition
#print axioms pass
#print axioms bound
end Trays.V4
