import FlankRoute
import Flank3Part0
import Flank3Part1
import Flank3Part2
import Flank3Part3
import Flank3Part4
import Flank3Part5
import Flank3Part6
import Flank3Part7
import Flank3Part8
import Flank3Part9
import Flank3Part10
import Flank3Part11
import Flank3Part12
import Flank3Part13
import Flank3Part14
import Flank3Part15
import Flank3Part16
import Flank3Part17
import Flank3Part18
import Flank3Part19
import Flank3Part20
import Flank3Part21
import Flank3Part22
import Flank3Part23
import Flank3Part24
import Flank3Part25
import Flank3Part26
import Flank3Part27
import Flank3Part28
import Flank3Part29
import Flank3Part30
import Flank3Part31
import Flank3Part32
import Flank3Part33
import Flank3Part34
import Flank3Part35
namespace Flank.V3
open Tiles
set_option maxRecDepth 4096
set_option maxHeartbeats 6000000

def labels : Groups := (((((((((((((((((((((((((((((((((((cards0.map Prod.fst ++ cards1.map Prod.fst) ++ cards2.map Prod.fst) ++ cards3.map Prod.fst) ++ cards4.map Prod.fst) ++ cards5.map Prod.fst) ++ cards6.map Prod.fst) ++ cards7.map Prod.fst) ++ cards8.map Prod.fst) ++ cards9.map Prod.fst) ++ cards10.map Prod.fst) ++ cards11.map Prod.fst) ++ cards12.map Prod.fst) ++ cards13.map Prod.fst) ++ cards14.map Prod.fst) ++ cards15.map Prod.fst) ++ cards16.map Prod.fst) ++ cards17.map Prod.fst) ++ cards18.map Prod.fst) ++ cards19.map Prod.fst) ++ cards20.map Prod.fst) ++ cards21.map Prod.fst) ++ cards22.map Prod.fst) ++ cards23.map Prod.fst) ++ cards24.map Prod.fst) ++ cards25.map Prod.fst) ++ cards26.map Prod.fst) ++ cards27.map Prod.fst) ++ cards28.map Prod.fst) ++ cards29.map Prod.fst) ++ cards30.map Prod.fst) ++ cards31.map Prod.fst) ++ cards32.map Prod.fst) ++ cards33.map Prod.fst) ++ cards34.map Prod.fst) ++ cards35.map Prod.fst)

theorem pass {l V : List Nat} (h : Wide 3 l V) : Avoid l labels :=
  join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (chapter h ok0) (chapter h ok1)) (chapter h ok2)) (chapter h ok3)) (chapter h ok4)) (chapter h ok5)) (chapter h ok6)) (chapter h ok7)) (chapter h ok8)) (chapter h ok9)) (chapter h ok10)) (chapter h ok11)) (chapter h ok12)) (chapter h ok13)) (chapter h ok14)) (chapter h ok15)) (chapter h ok16)) (chapter h ok17)) (chapter h ok18)) (chapter h ok19)) (chapter h ok20)) (chapter h ok21)) (chapter h ok22)) (chapter h ok23)) (chapter h ok24)) (chapter h ok25)) (chapter h ok26)) (chapter h ok27)) (chapter h ok28)) (chapter h ok29)) (chapter h ok30)) (chapter h ok31)) (chapter h ok32)) (chapter h ok33)) (chapter h ok34)) (chapter h ok35)

#print axioms pass

def route : Eleven.Cases := (.split 6 (.leaf [[6], [1, 61, 66], [11, 46, 86, 91, 101, 121, 131], [16, 36, 51, 106, 116, 141], [21, 26, 71, 76, 81, 111, 136], [31, 41, 56, 96, 126, 146]]) (.split 141 (.leaf [[141], [1, 46, 86, 91], [11, 21, 76, 81, 111, 121, 136], [16, 51, 56, 61, 66, 106, 131], [26, 31, 41, 71, 96, 101, 126], [36, 116, 146]]) (.split 101 (.leaf [[101], [1, 16, 56, 61, 66], [11, 46, 86, 91, 121], [21, 76, 81, 111, 136, 146], [26, 31, 41, 71, 96, 126], [36, 51, 106, 116, 131]]) (.split 146 (.leaf [[146], [1], [11, 36, 46, 86, 91, 106, 121], [16, 51, 56, 61, 66, 131], [21, 76, 81, 111, 116, 136], [26, 31, 41, 71, 96, 126]]) (.leaf [[1], [11, 46, 86, 91, 121], [16, 56, 61, 66, 131], [21, 76, 81, 111, 136], [26, 31, 41, 71, 96, 126], [36, 51, 106, 116]])))))

theorem covers : Eleven.certify (shade 3) route labels=true := by decide +kernel

theorem bound : Limit 3 := guarded (by unfold Valid; decide) covers pass

#print axioms covers
#print axioms bound
end Flank.V3
