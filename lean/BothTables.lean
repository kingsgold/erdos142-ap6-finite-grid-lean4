import Partition
import Ink0
import Ink1
import Ink2
import Ink3
import Ink4
import Ink5
import Ink6
import Ink7
import Ink8
import Ink9
import Ink10
import Ink11
import Ink12
import Ink13
import Ink14
import Ink15
import Ink16
import Ink17
import Ink18
import Ink19
import Ink20
import Ink21
import Ink22
import Ink23
import Ink24
import Ink25
import Ink26
import Ink27
import Ink28
import Ink29
import Ink30
import Ink31
import Ink32
import Ink33
import Ink34
import Ink35
import Ink36
import Ink37
import Ink38
import Ink39
namespace Strip
open Columns Saturation Tiles PairCut
set_option maxHeartbeats 5500000
set_option maxRecDepth 4096

def fiveColors : Groups := [[1, 61], [16, 36, 56, 106, 116, 146], [6, 81, 96, 101, 111, 121, 126, 131], [11, 26, 51, 71, 86, 136], [21, 31, 41, 46, 66, 76, 91, 141]]
def many : Groups := (((((((((((((((((((((((bundle0.map Prod.fst ++ bundle1.map Prod.fst) ++ bundle2.map Prod.fst) ++ bundle3.map Prod.fst) ++ bundle4.map Prod.fst) ++ bundle5.map Prod.fst) ++ bundle6.map Prod.fst) ++ bundle7.map Prod.fst) ++ bundle8.map Prod.fst) ++ bundle9.map Prod.fst) ++ bundle10.map Prod.fst) ++ bundle11.map Prod.fst) ++ bundle12.map Prod.fst) ++ bundle13.map Prod.fst) ++ bundle14.map Prod.fst) ++ bundle15.map Prod.fst) ++ bundle16.map Prod.fst) ++ bundle17.map Prod.fst) ++ bundle18.map Prod.fst) ++ bundle19.map Prod.fst) ++ bundle20.map Prod.fst) ++ bundle21.map Prod.fst) ++ bundle22.map Prod.fst) ++ bundle23.map Prod.fst)
def few : Groups := (((((((((((((((bundle24.map Prod.fst ++ bundle25.map Prod.fst) ++ bundle26.map Prod.fst) ++ bundle27.map Prod.fst) ++ bundle28.map Prod.fst) ++ bundle29.map Prod.fst) ++ bundle30.map Prod.fst) ++ bundle31.map Prod.fst) ++ bundle32.map Prod.fst) ++ bundle33.map Prod.fst) ++ bundle34.map Prod.fst) ++ bundle35.map Prod.fst) ++ bundle36.map Prod.fst) ++ bundle37.map Prod.fst) ++ bundle38.map Prod.fst) ++ bundle39.map Prod.fst)
def banned := many ++ Near.labels ++ few

theorem valid : Near.layout fiveColors many=true := by decide +kernel

theorem broad {l V : List Nat} (h : Wide l V) : Avoid l many :=
  join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (Strip.chapter h ok0) (Strip.chapter h ok1)) (Strip.chapter h ok2)) (Strip.chapter h ok3)) (Strip.chapter h ok4)) (Strip.chapter h ok5)) (Strip.chapter h ok6)) (Strip.chapter h ok7)) (Strip.chapter h ok8)) (Strip.chapter h ok9)) (Strip.chapter h ok10)) (Strip.chapter h ok11)) (Strip.chapter h ok12)) (Strip.chapter h ok13)) (Strip.chapter h ok14)) (Strip.chapter h ok15)) (Strip.chapter h ok16)) (Strip.chapter h ok17)) (Strip.chapter h ok18)) (Strip.chapter h ok19)) (Strip.chapter h ok20)) (Strip.chapter h ok21)) (Strip.chapter h ok22)) (Strip.chapter h ok23)

theorem narrow {l V : List Nat} (h : Near.Wide l V) : Avoid l banned := by
  have z : Avoid l few :=
    join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (Near.chapter h ok24) (Near.chapter h ok25)) (Near.chapter h ok26)) (Near.chapter h ok27)) (Near.chapter h ok28)) (Near.chapter h ok29)) (Near.chapter h ok30)) (Near.chapter h ok31)) (Near.chapter h ok32)) (Near.chapter h ok33)) (Near.chapter h ok34)) (Near.chapter h ok35)) (Near.chapter h ok36)) (Near.chapter h ok37)) (Near.chapter h ok38)) (Near.chapter h ok39)
  have w : Wide l V := ⟨h.free,h.fixed,h.sub,h.hit,Nat.le_trans h.limit (by decide)⟩
  exact join (join (broad w) (Near.pass h)) z

theorem obstruction : core∈banned := by decide +kernel

theorem noQuad {l V : List Nat} (h : Near.Wide l V) : ¬ [1,136,141,146] ⊆ l :=
  narrow h _ obstruction

theorem five_sites : Limit 21 5 := five valid (by decide) broad

theorem reduce (rem : Rest) : Near.Left := back five_sites rem

theorem remaining (rem : Rest) : ResidualCheck := Near.remaining (reduce rem)

#print axioms valid
#print axioms broad
#print axioms narrow
#print axioms noQuad
#print axioms five_sites
#print axioms reduce
#print axioms remaining
end Strip
