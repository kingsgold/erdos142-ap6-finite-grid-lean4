import ShortRoute
import Sheaf0
import Sheaf1
import Sheaf2
import Sheaf3
import Sheaf4
import Sheaf5
import Sheaf6
import Sheaf7
import Sheaf8
import Sheaf9
import Sheaf10
import Sheaf11
import Sheaf12
import Sheaf13
import Sheaf14
import Sheaf15
import Sheaf16
import Sheaf17
import Sheaf18
import Sheaf19
import Sheaf20
import Sheaf21
import Sheaf22
import Sheaf23
import Sheaf24
import Sheaf25
import Sheaf26
import Sheaf27
import Sheaf28
import Sheaf29
import Sheaf30
import Sheaf31
import Sheaf32
import Sheaf33
import Sheaf34
import Sheaf35
namespace Short
open Columns Saturation Tiles PairCut
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

def colors : Groups := [[1], [11, 16, 21, 41, 46, 66, 81, 101, 111, 126, 146], [6, 26, 51, 71, 76, 96, 106, 121, 131, 136, 141]]
def labels : Groups := (((((((((((((((((((((((((((((((((((bundle0.map Prod.fst ++ bundle1.map Prod.fst) ++ bundle2.map Prod.fst) ++ bundle3.map Prod.fst) ++ bundle4.map Prod.fst) ++ bundle5.map Prod.fst) ++ bundle6.map Prod.fst) ++ bundle7.map Prod.fst) ++ bundle8.map Prod.fst) ++ bundle9.map Prod.fst) ++ bundle10.map Prod.fst) ++ bundle11.map Prod.fst) ++ bundle12.map Prod.fst) ++ bundle13.map Prod.fst) ++ bundle14.map Prod.fst) ++ bundle15.map Prod.fst) ++ bundle16.map Prod.fst) ++ bundle17.map Prod.fst) ++ bundle18.map Prod.fst) ++ bundle19.map Prod.fst) ++ bundle20.map Prod.fst) ++ bundle21.map Prod.fst) ++ bundle22.map Prod.fst) ++ bundle23.map Prod.fst) ++ bundle24.map Prod.fst) ++ bundle25.map Prod.fst) ++ bundle26.map Prod.fst) ++ bundle27.map Prod.fst) ++ bundle28.map Prod.fst) ++ bundle29.map Prod.fst) ++ bundle30.map Prod.fst) ++ bundle31.map Prod.fst) ++ bundle32.map Prod.fst) ++ bundle33.map Prod.fst) ++ bundle34.map Prod.fst) ++ bundle35.map Prod.fst)

theorem layout : Near.layout colors labels=true := by decide +kernel

theorem pass {l V : List Nat} (h : Wide l V) : Avoid l labels :=
  join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (Short.chapter h ok0) (Short.chapter h ok1)) (Short.chapter h ok2)) (Short.chapter h ok3)) (Short.chapter h ok4)) (Short.chapter h ok5)) (Short.chapter h ok6)) (Short.chapter h ok7)) (Short.chapter h ok8)) (Short.chapter h ok9)) (Short.chapter h ok10)) (Short.chapter h ok11)) (Short.chapter h ok12)) (Short.chapter h ok13)) (Short.chapter h ok14)) (Short.chapter h ok15)) (Short.chapter h ok16)) (Short.chapter h ok17)) (Short.chapter h ok18)) (Short.chapter h ok19)) (Short.chapter h ok20)) (Short.chapter h ok21)) (Short.chapter h ok22)) (Short.chapter h ok23)) (Short.chapter h ok24)) (Short.chapter h ok25)) (Short.chapter h ok26)) (Short.chapter h ok27)) (Short.chapter h ok28)) (Short.chapter h ok29)) (Short.chapter h ok30)) (Short.chapter h ok31)) (Short.chapter h ok32)) (Short.chapter h ok33)) (Short.chapter h ok34)) (Short.chapter h ok35)

theorem three_sites : Limit := three layout (by decide) pass

theorem reduce (rem : Rest) : Strip.Rest := back three_sites rem

theorem remaining (rem : Rest) : ResidualCheck := Strip.remaining (reduce rem)

#print axioms layout
#print axioms pass
#print axioms three_sites
#print axioms reduce
#print axioms remaining
end Short
