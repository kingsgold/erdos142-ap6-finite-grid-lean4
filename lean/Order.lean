import Route
import Sector0
import Sector1
import Sector2
import Sector3
import Sector4
import Sector5
import Sector6
import Sector7
import Sector8
import Sector9
import Sector10
import Sector11
import Sector12
import Sector13
import Sector14
import Sector15
import Sector16
import Sector17
import Sector18
import Sector19
namespace Near
open Columns Saturation Tiles
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

def colors : Groups := [[1, 31, 56, 66, 86, 91, 96], [16, 26, 41, 46, 81, 111, 146], [6, 51, 76, 101, 126, 131, 136], [11, 21, 71, 106, 121, 141]]
def labels : Groups := (((((((((((((((((((bundle0.map Prod.fst ++ bundle1.map Prod.fst) ++ bundle2.map Prod.fst) ++ bundle3.map Prod.fst) ++ bundle4.map Prod.fst) ++ bundle5.map Prod.fst) ++ bundle6.map Prod.fst) ++ bundle7.map Prod.fst) ++ bundle8.map Prod.fst) ++ bundle9.map Prod.fst) ++ bundle10.map Prod.fst) ++ bundle11.map Prod.fst) ++ bundle12.map Prod.fst) ++ bundle13.map Prod.fst) ++ bundle14.map Prod.fst) ++ bundle15.map Prod.fst) ++ bundle16.map Prod.fst) ++ bundle17.map Prod.fst) ++ bundle18.map Prod.fst) ++ bundle19.map Prod.fst)

theorem checks : Near.layout colors Near.labels=true := by decide +kernel

theorem pass {l V : List Nat} (h : Wide l V) : Avoid l Near.labels :=
  join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (Near.chapter h ok0) (Near.chapter h ok1)) (Near.chapter h ok2)) (Near.chapter h ok3)) (Near.chapter h ok4)) (Near.chapter h ok5)) (Near.chapter h ok6)) (Near.chapter h ok7)) (Near.chapter h ok8)) (Near.chapter h ok9)) (Near.chapter h ok10)) (Near.chapter h ok11)) (Near.chapter h ok12)) (Near.chapter h ok13)) (Near.chapter h ok14)) (Near.chapter h ok15)) (Near.chapter h ok16)) (Near.chapter h ok17)) (Near.chapter h ok18)) (Near.chapter h ok19)

theorem four_sites : Near.Bound := Near.four checks (by decide) pass

theorem reduce (rem : Near.Left) : Zero.Missing := Near.back Near.four_sites rem

theorem remaining (rem : Near.Left) : ResidualCheck := Zero.remaining (Near.reduce rem)

#print axioms checks
#print axioms pass
#print axioms four_sites
#print axioms reduce
#print axioms remaining
end Near
