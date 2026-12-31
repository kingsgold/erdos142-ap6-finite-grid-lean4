import TenRoute
import Dec4Part0
import Dec4Part1
import Dec4Part2
import Dec4Part3
import Dec4Part4
import Dec4Part5
import Dec4Part6
import Dec4Part7
import Dec4Part8
import Dec4Part9
import Dec4Part10
import Dec4Part11
import Dec4Part12
import Dec4Part13
import Dec4Part14
import Dec4Part15
import Dec4Part16
import Dec4Part17
import Dec4Part18
import Dec4Part19
import Dec4Part20
import Dec4Part21
namespace Decade.V4
open Tiles
set_option maxRecDepth 4096
set_option maxHeartbeats 6000000

def labels : Groups := (((((((((((((((((((((cards0.map Prod.fst ++ cards1.map Prod.fst) ++ cards2.map Prod.fst) ++ cards3.map Prod.fst) ++ cards4.map Prod.fst) ++ cards5.map Prod.fst) ++ cards6.map Prod.fst) ++ cards7.map Prod.fst) ++ cards8.map Prod.fst) ++ cards9.map Prod.fst) ++ cards10.map Prod.fst) ++ cards11.map Prod.fst) ++ cards12.map Prod.fst) ++ cards13.map Prod.fst) ++ cards14.map Prod.fst) ++ cards15.map Prod.fst) ++ cards16.map Prod.fst) ++ cards17.map Prod.fst) ++ cards18.map Prod.fst) ++ cards19.map Prod.fst) ++ cards20.map Prod.fst) ++ cards21.map Prod.fst)

theorem pass {l V : List Nat} (h : Wide 4 l V) : Avoid l labels :=
  join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (chapter h ok0) (chapter h ok1)) (chapter h ok2)) (chapter h ok3)) (chapter h ok4)) (chapter h ok5)) (chapter h ok6)) (chapter h ok7)) (chapter h ok8)) (chapter h ok9)) (chapter h ok10)) (chapter h ok11)) (chapter h ok12)) (chapter h ok13)) (chapter h ok14)) (chapter h ok15)) (chapter h ok16)) (chapter h ok17)) (chapter h ok18)) (chapter h ok19)) (chapter h ok20)) (chapter h ok21)

#print axioms pass

def colors : Groups := [[1, 61], [6, 66, 71, 76, 101, 111, 131], [11, 36, 46, 56, 81, 106, 141], [16, 21, 26, 51, 96, 121, 126, 136], [31, 41, 86, 91, 116, 146]]

theorem partition : layout 4 colors labels=true := by decide +kernel

theorem bound : Limit 4 := five (by unfold Valid; decide) partition (by decide) pass

#print axioms partition
#print axioms bound
end Decade.V4
