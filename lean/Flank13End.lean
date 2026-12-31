import FlankRoute
import Flank13Part0
import Flank13Part1
import Flank13Part2
import Flank13Part3
import Flank13Part4
import Flank13Part5
import Flank13Part6
import Flank13Part7
import Flank13Part8
import Flank13Part9
import Flank13Part10
import Flank13Part11
import Flank13Part12
import Flank13Part13
import Flank13Part14
import Flank13Part15
import Flank13Part16
import Flank13Part17
import Flank13Part18
import Flank13Part19
import Flank13Part20
import Flank13Part21
import Flank13Part22
import Flank13Part23
import Flank13Part24
import Flank13Part25
import Flank13Part26
import Flank13Part27
import Flank13Part28
import Flank13Part29
import Flank13Part30
import Flank13Part31
import Flank13Part32
import Flank13Part33
import Flank13Part34
import Flank13Part35
namespace Flank.V13
open Tiles
set_option maxRecDepth 4096
set_option maxHeartbeats 6000000

def labels : Groups := (((((((((((((((((((((((((((((((((((cards0.map Prod.fst ++ cards1.map Prod.fst) ++ cards2.map Prod.fst) ++ cards3.map Prod.fst) ++ cards4.map Prod.fst) ++ cards5.map Prod.fst) ++ cards6.map Prod.fst) ++ cards7.map Prod.fst) ++ cards8.map Prod.fst) ++ cards9.map Prod.fst) ++ cards10.map Prod.fst) ++ cards11.map Prod.fst) ++ cards12.map Prod.fst) ++ cards13.map Prod.fst) ++ cards14.map Prod.fst) ++ cards15.map Prod.fst) ++ cards16.map Prod.fst) ++ cards17.map Prod.fst) ++ cards18.map Prod.fst) ++ cards19.map Prod.fst) ++ cards20.map Prod.fst) ++ cards21.map Prod.fst) ++ cards22.map Prod.fst) ++ cards23.map Prod.fst) ++ cards24.map Prod.fst) ++ cards25.map Prod.fst) ++ cards26.map Prod.fst) ++ cards27.map Prod.fst) ++ cards28.map Prod.fst) ++ cards29.map Prod.fst) ++ cards30.map Prod.fst) ++ cards31.map Prod.fst) ++ cards32.map Prod.fst) ++ cards33.map Prod.fst) ++ cards34.map Prod.fst) ++ cards35.map Prod.fst)

theorem pass {l V : List Nat} (h : Wide 13 l V) : Avoid l labels :=
  join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (chapter h ok0) (chapter h ok1)) (chapter h ok2)) (chapter h ok3)) (chapter h ok4)) (chapter h ok5)) (chapter h ok6)) (chapter h ok7)) (chapter h ok8)) (chapter h ok9)) (chapter h ok10)) (chapter h ok11)) (chapter h ok12)) (chapter h ok13)) (chapter h ok14)) (chapter h ok15)) (chapter h ok16)) (chapter h ok17)) (chapter h ok18)) (chapter h ok19)) (chapter h ok20)) (chapter h ok21)) (chapter h ok22)) (chapter h ok23)) (chapter h ok24)) (chapter h ok25)) (chapter h ok26)) (chapter h ok27)) (chapter h ok28)) (chapter h ok29)) (chapter h ok30)) (chapter h ok31)) (chapter h ok32)) (chapter h ok33)) (chapter h ok34)) (chapter h ok35)

#print axioms pass

def route : Eleven.Cases := (.split 7 (.leaf [[7], [2, 62], [12, 27, 37, 42, 92, 117, 122, 142], [17, 32, 52, 67, 77, 87, 97, 132], [22, 47, 57, 102, 107, 127, 137], [72, 82, 112, 147]]) (.split 137 (.leaf [[137], [2, 32, 67, 72, 77, 112], [12, 37, 42, 92, 117, 122, 142], [17, 52, 87, 97, 132], [22, 47, 57, 102, 107, 127], [27, 62, 82, 147]]) (.split 2 (.leaf [[2], [12, 37, 42, 92, 112, 117, 122], [17, 52, 67, 72, 77, 87, 97, 132], [22, 47, 57, 102, 107, 127], [27, 32, 62, 82, 142], [147]]) (.leaf [[12, 37, 42, 92, 117, 122], [17, 52, 87, 97, 132], [22, 47, 57, 102, 107, 127], [27, 62, 82, 142], [32, 67, 72, 77, 112], [147]]))))

theorem covers : Eleven.certify (shade 13) route labels=true := by decide +kernel

theorem bound : Limit 13 := guarded (by unfold Valid; decide) covers pass

#print axioms covers
#print axioms bound
end Flank.V13
