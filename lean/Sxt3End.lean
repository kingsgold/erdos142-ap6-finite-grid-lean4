import Guards
import Sxt3Part0
import Sxt3Part1
import Sxt3Part2
import Sxt3Part3
import Sxt3Part4
import Sxt3Part5
import Sxt3Part6
import Sxt3Part7
import Sxt3Part8
import Sxt3Part9
import Sxt3Part10
import Sxt3Part11
import Sxt3Part12
import Sxt3Part13
import Sxt3Part14
import Sxt3Part15
import Sxt3Part16
import Sxt3Part17
import Sxt3Part18
import Sxt3Part19
import Sxt3Part20
namespace Sextant.V3
open Tiles
set_option maxRecDepth 4096
set_option maxHeartbeats 6000000

def labels : Groups := ((((((((((((((((((((cards0.map Prod.fst ++ cards1.map Prod.fst) ++ cards2.map Prod.fst) ++ cards3.map Prod.fst) ++ cards4.map Prod.fst) ++ cards5.map Prod.fst) ++ cards6.map Prod.fst) ++ cards7.map Prod.fst) ++ cards8.map Prod.fst) ++ cards9.map Prod.fst) ++ cards10.map Prod.fst) ++ cards11.map Prod.fst) ++ cards12.map Prod.fst) ++ cards13.map Prod.fst) ++ cards14.map Prod.fst) ++ cards15.map Prod.fst) ++ cards16.map Prod.fst) ++ cards17.map Prod.fst) ++ cards18.map Prod.fst) ++ cards19.map Prod.fst) ++ cards20.map Prod.fst)

theorem pass {l V : List Nat} (h : Wide 3 l V) : Avoid l labels :=
  join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (chapter h ok0) (chapter h ok1)) (chapter h ok2)) (chapter h ok3)) (chapter h ok4)) (chapter h ok5)) (chapter h ok6)) (chapter h ok7)) (chapter h ok8)) (chapter h ok9)) (chapter h ok10)) (chapter h ok11)) (chapter h ok12)) (chapter h ok13)) (chapter h ok14)) (chapter h ok15)) (chapter h ok16)) (chapter h ok17)) (chapter h ok18)) (chapter h ok19)) (chapter h ok20)

#print axioms pass

def pivots : List Nat := []
def tables : List Groups := [[[2, 117], [7, 22, 57, 67, 72, 107, 112, 137], [12, 27, 37, 52, 77, 82, 97, 142], [17, 32, 42, 47, 87, 102, 122, 127, 132], [62, 92, 147]]]

theorem covers : certify 3 pivots tables labels=true := by decide +kernel

theorem bound : Limit 3 := guarded (by decide) covers pass

#print axioms covers
#print axioms bound
end Sextant.V3
