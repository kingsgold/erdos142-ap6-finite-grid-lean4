import MidRoute
import Plank0
import Plank1
import Plank2
import Plank3
import Plank4
import Plank5
import Plank6
import Plank7
import Plank8
import Plank9
import Plank10
import Plank11
import Plank12
import Plank13
import Plank14
import Plank15
import Plank16
import Plank17
import Plank18
import Plank19
import Plank20
import Plank21
import Plank22
import Plank23
import Plank24
import Plank25
import Plank26
import Plank27
import Plank28
import Plank29
import Plank30
import Plank31
namespace MidShort
open Columns Saturation PairCut Tiles
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

def colors : Groups := [[2, 27, 37, 67], [22, 32, 52, 102, 107, 112, 147], [7, 12, 17, 42, 47, 72, 77, 97, 122, 127, 132, 142], [137]]
def labels : Groups := (((((((((((((((((((((((((((((((bundle0.map Prod.fst ++ bundle1.map Prod.fst) ++ bundle2.map Prod.fst) ++ bundle3.map Prod.fst) ++ bundle4.map Prod.fst) ++ bundle5.map Prod.fst) ++ bundle6.map Prod.fst) ++ bundle7.map Prod.fst) ++ bundle8.map Prod.fst) ++ bundle9.map Prod.fst) ++ bundle10.map Prod.fst) ++ bundle11.map Prod.fst) ++ bundle12.map Prod.fst) ++ bundle13.map Prod.fst) ++ bundle14.map Prod.fst) ++ bundle15.map Prod.fst) ++ bundle16.map Prod.fst) ++ bundle17.map Prod.fst) ++ bundle18.map Prod.fst) ++ bundle19.map Prod.fst) ++ bundle20.map Prod.fst) ++ bundle21.map Prod.fst) ++ bundle22.map Prod.fst) ++ bundle23.map Prod.fst) ++ bundle24.map Prod.fst) ++ bundle25.map Prod.fst) ++ bundle26.map Prod.fst) ++ bundle27.map Prod.fst) ++ bundle28.map Prod.fst) ++ bundle29.map Prod.fst) ++ bundle30.map Prod.fst) ++ bundle31.map Prod.fst)

theorem layout : Middle.layout colors labels=true := by decide +kernel

theorem pass {l V : List Nat} (h : Wide l V) : Avoid l labels :=
  join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (MidShort.chapter h ok0) (MidShort.chapter h ok1)) (MidShort.chapter h ok2)) (MidShort.chapter h ok3)) (MidShort.chapter h ok4)) (MidShort.chapter h ok5)) (MidShort.chapter h ok6)) (MidShort.chapter h ok7)) (MidShort.chapter h ok8)) (MidShort.chapter h ok9)) (MidShort.chapter h ok10)) (MidShort.chapter h ok11)) (MidShort.chapter h ok12)) (MidShort.chapter h ok13)) (MidShort.chapter h ok14)) (MidShort.chapter h ok15)) (MidShort.chapter h ok16)) (MidShort.chapter h ok17)) (MidShort.chapter h ok18)) (MidShort.chapter h ok19)) (MidShort.chapter h ok20)) (MidShort.chapter h ok21)) (MidShort.chapter h ok22)) (MidShort.chapter h ok23)) (MidShort.chapter h ok24)) (MidShort.chapter h ok25)) (MidShort.chapter h ok26)) (MidShort.chapter h ok27)) (MidShort.chapter h ok28)) (MidShort.chapter h ok29)) (MidShort.chapter h ok30)) (MidShort.chapter h ok31)

theorem limit : Middle.Limit 3 4 := Middle.four layout (by decide) pass

#print axioms layout
#print axioms pass
#print axioms limit
end MidShort
