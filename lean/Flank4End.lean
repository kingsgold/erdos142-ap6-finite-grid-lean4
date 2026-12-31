import FlankRoute
import Flank4Part0
import Flank4Part1
import Flank4Part2
import Flank4Part3
import Flank4Part4
import Flank4Part5
import Flank4Part6
import Flank4Part7
import Flank4Part8
import Flank4Part9
import Flank4Part10
import Flank4Part11
import Flank4Part12
import Flank4Part13
import Flank4Part14
import Flank4Part15
import Flank4Part16
import Flank4Part17
import Flank4Part18
import Flank4Part19
import Flank4Part20
import Flank4Part21
import Flank4Part22
import Flank4Part23
import Flank4Part24
import Flank4Part25
import Flank4Part26
import Flank4Part27
import Flank4Part28
import Flank4Part29
import Flank4Part30
import Flank4Part31
namespace Flank.V4
open Tiles
set_option maxRecDepth 4096
set_option maxHeartbeats 6000000

def labels : Groups := (((((((((((((((((((((((((((((((cards0.map Prod.fst ++ cards1.map Prod.fst) ++ cards2.map Prod.fst) ++ cards3.map Prod.fst) ++ cards4.map Prod.fst) ++ cards5.map Prod.fst) ++ cards6.map Prod.fst) ++ cards7.map Prod.fst) ++ cards8.map Prod.fst) ++ cards9.map Prod.fst) ++ cards10.map Prod.fst) ++ cards11.map Prod.fst) ++ cards12.map Prod.fst) ++ cards13.map Prod.fst) ++ cards14.map Prod.fst) ++ cards15.map Prod.fst) ++ cards16.map Prod.fst) ++ cards17.map Prod.fst) ++ cards18.map Prod.fst) ++ cards19.map Prod.fst) ++ cards20.map Prod.fst) ++ cards21.map Prod.fst) ++ cards22.map Prod.fst) ++ cards23.map Prod.fst) ++ cards24.map Prod.fst) ++ cards25.map Prod.fst) ++ cards26.map Prod.fst) ++ cards27.map Prod.fst) ++ cards28.map Prod.fst) ++ cards29.map Prod.fst) ++ cards30.map Prod.fst) ++ cards31.map Prod.fst)

theorem pass {l V : List Nat} (h : Wide 4 l V) : Avoid l labels :=
  join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (chapter h ok0) (chapter h ok1)) (chapter h ok2)) (chapter h ok3)) (chapter h ok4)) (chapter h ok5)) (chapter h ok6)) (chapter h ok7)) (chapter h ok8)) (chapter h ok9)) (chapter h ok10)) (chapter h ok11)) (chapter h ok12)) (chapter h ok13)) (chapter h ok14)) (chapter h ok15)) (chapter h ok16)) (chapter h ok17)) (chapter h ok18)) (chapter h ok19)) (chapter h ok20)) (chapter h ok21)) (chapter h ok22)) (chapter h ok23)) (chapter h ok24)) (chapter h ok25)) (chapter h ok26)) (chapter h ok27)) (chapter h ok28)) (chapter h ok29)) (chapter h ok30)) (chapter h ok31)

#print axioms pass

def route : Eleven.Cases := (.split 6 (.leaf [[6], [1, 61, 91], [11, 56, 66, 81, 106, 131], [16, 41, 71, 86, 96, 111, 121, 141], [21, 26, 46, 76, 101, 136], [31, 36, 51, 116, 126, 146]]) (.split 146 (.leaf [[146], [1], [11, 56, 66, 81, 106, 131], [16, 36, 71, 86, 111, 121, 126], [21, 26, 46, 51, 76, 101, 116, 136], [31, 41, 61, 91, 96, 141]]) (.leaf [[1], [11, 56, 66, 81, 106, 131], [16, 71, 86, 111, 121], [21, 46, 76, 101, 136], [26, 31, 36, 51, 116, 126], [41, 61, 91, 96, 141]])))

theorem covers : Eleven.certify (shade 4) route labels=true := by decide +kernel

theorem bound : Limit 4 := guarded (by unfold Valid; decide) covers pass

#print axioms covers
#print axioms bound
end Flank.V4
