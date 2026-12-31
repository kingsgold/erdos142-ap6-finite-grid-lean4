import ThirdRoute
import Band0
import Band1
import Band2
import Band3
import Band4
import Band5
import Band6
import Band7
import Band8
import Band9
import Band10
import Band11
import Band12
import Band13
import Band14
import Band15
import Band16
import Band17
import Band18
import Band19
import Band20
import Band21
import Band22
import Band23
import Band24
import Band25
import Band26
namespace Third
open Columns Saturation Tiles PairCut
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

def colors : Groups := [[1, 66], [6, 21, 71, 101, 141], [26, 31, 41, 46, 56, 76, 81, 111, 126, 146], [11, 16, 51, 96, 106, 131, 136]]
def labels : Groups := ((((((((((((((((((((((((((bundle0.map Prod.fst ++ bundle1.map Prod.fst) ++ bundle2.map Prod.fst) ++ bundle3.map Prod.fst) ++ bundle4.map Prod.fst) ++ bundle5.map Prod.fst) ++ bundle6.map Prod.fst) ++ bundle7.map Prod.fst) ++ bundle8.map Prod.fst) ++ bundle9.map Prod.fst) ++ bundle10.map Prod.fst) ++ bundle11.map Prod.fst) ++ bundle12.map Prod.fst) ++ bundle13.map Prod.fst) ++ bundle14.map Prod.fst) ++ bundle15.map Prod.fst) ++ bundle16.map Prod.fst) ++ bundle17.map Prod.fst) ++ bundle18.map Prod.fst) ++ bundle19.map Prod.fst) ++ bundle20.map Prod.fst) ++ bundle21.map Prod.fst) ++ bundle22.map Prod.fst) ++ bundle23.map Prod.fst) ++ bundle24.map Prod.fst) ++ bundle25.map Prod.fst) ++ bundle26.map Prod.fst)

theorem layout : Near.layout colors labels=true := by decide +kernel

theorem pass {l V : List Nat} (h : Wide l V) : Avoid l labels :=
  join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (Third.chapter h ok0) (Third.chapter h ok1)) (Third.chapter h ok2)) (Third.chapter h ok3)) (Third.chapter h ok4)) (Third.chapter h ok5)) (Third.chapter h ok6)) (Third.chapter h ok7)) (Third.chapter h ok8)) (Third.chapter h ok9)) (Third.chapter h ok10)) (Third.chapter h ok11)) (Third.chapter h ok12)) (Third.chapter h ok13)) (Third.chapter h ok14)) (Third.chapter h ok15)) (Third.chapter h ok16)) (Third.chapter h ok17)) (Third.chapter h ok18)) (Third.chapter h ok19)) (Third.chapter h ok20)) (Third.chapter h ok21)) (Third.chapter h ok22)) (Third.chapter h ok23)) (Third.chapter h ok24)) (Third.chapter h ok25)) (Third.chapter h ok26)

theorem four_sites : Limit 4 := four layout (by decide) pass

theorem reduce (rem : Rest) : Short.Rest := back four_sites rem

theorem remaining (rem : Rest) : ResidualCheck := Short.remaining (reduce rem)

/-- The four ordered partners of the zero column, with no anchor condition. -/
theorem partners {l U V : List Nat} {v : Nat} (lo : 1≤v) (hi : v<5)
    (f : Free l) (fx : Rim.Fixed l v) (su : U ⊆ l) (sv : V ⊆ l)
    (du : U.Nodup) (dv : V.Nodup) (lu : Loc U 0) (lv : Loc V v) (n : 22≤V.length) :
    U.length≤4 := by
  have : v=1 ∨ v=2 ∨ v=3 ∨ v=4 := by omega
  rcases this with rfl|rfl|rfl|rfl
  · exact Nat.le_trans (Strip.three_sites f fx su sv du dv lu lv n) (by decide)
  · exact Tiles.four_sites f fx su sv du dv lu lv n
  · exact four_sites f fx su sv du dv lu lv n
  · exact Nat.le_trans (Short.three_sites f fx su sv du dv lu lv n) (by decide)

#print axioms layout
#print axioms pass
#print axioms four_sites
#print axioms reduce
#print axioms remaining
#print axioms partners
end Third
