import MidRoute
import Canvas0
import Canvas1
import Canvas2
import Canvas3
import Canvas4
import Canvas5
import Canvas6
import Canvas7
import Canvas8
import Canvas9
import Canvas10
import Canvas11
import Canvas12
import Canvas13
import Canvas14
import Canvas15
import Canvas16
import Canvas17
import Canvas18
import Canvas19
import Canvas20
import Canvas21
namespace MidLong
open Columns Saturation PairCut Tiles
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

def colors : Groups := [[2, 67, 97, 107, 122], [17, 82, 137, 147], [7, 12, 22, 27, 72, 77, 102, 127, 142]]
def labels : Groups := (((((((((((((((((((((bundle0.map Prod.fst ++ bundle1.map Prod.fst) ++ bundle2.map Prod.fst) ++ bundle3.map Prod.fst) ++ bundle4.map Prod.fst) ++ bundle5.map Prod.fst) ++ bundle6.map Prod.fst) ++ bundle7.map Prod.fst) ++ bundle8.map Prod.fst) ++ bundle9.map Prod.fst) ++ bundle10.map Prod.fst) ++ bundle11.map Prod.fst) ++ bundle12.map Prod.fst) ++ bundle13.map Prod.fst) ++ bundle14.map Prod.fst) ++ bundle15.map Prod.fst) ++ bundle16.map Prod.fst) ++ bundle17.map Prod.fst) ++ bundle18.map Prod.fst) ++ bundle19.map Prod.fst) ++ bundle20.map Prod.fst) ++ bundle21.map Prod.fst)

theorem layout : Middle.layout colors labels=true := by decide +kernel

theorem pass {l V : List Nat} (h : Wide l V) : Avoid l labels :=
  join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (MidLong.chapter h ok0) (MidLong.chapter h ok1)) (MidLong.chapter h ok2)) (MidLong.chapter h ok3)) (MidLong.chapter h ok4)) (MidLong.chapter h ok5)) (MidLong.chapter h ok6)) (MidLong.chapter h ok7)) (MidLong.chapter h ok8)) (MidLong.chapter h ok9)) (MidLong.chapter h ok10)) (MidLong.chapter h ok11)) (MidLong.chapter h ok12)) (MidLong.chapter h ok13)) (MidLong.chapter h ok14)) (MidLong.chapter h ok15)) (MidLong.chapter h ok16)) (MidLong.chapter h ok17)) (MidLong.chapter h ok18)) (MidLong.chapter h ok19)) (MidLong.chapter h ok20)) (MidLong.chapter h ok21)

theorem limit : Middle.Limit 0 3 := Middle.long layout (by decide) pass

#print axioms layout
#print axioms pass
#print axioms limit
end MidLong
