import Catalog
import Batch0
import Batch1
import Batch2
import Batch3
import Batch4
import Batch5
import Batch6
import Batch7
import Batch8
import Batch9
import Batch10
import Batch11
import Batch12
import Batch13
import Batch14
import Batch15
import Batch16
import Batch17
import Batch18
import Batch19
import Batch20
import Batch21
import Batch22
import Batch23
import Batch24
import Batch25
import Batch26
import Batch27
import Batch28
import Batch29
namespace Zero
open Tiles PairCut Saturation Columns
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

def colors : Groups := [[1], [21, 31, 41, 56, 61, 111, 146], [6, 36, 66, 76, 81, 106, 116], [11, 26, 51, 86, 101, 121], [16, 46, 71, 91, 96, 126]]
def inside : Groups := (((((((((((((((((((((bundle0.map Prod.fst ++ bundle1.map Prod.fst) ++ bundle2.map Prod.fst) ++ bundle3.map Prod.fst) ++ bundle4.map Prod.fst) ++ bundle5.map Prod.fst) ++ bundle6.map Prod.fst) ++ bundle7.map Prod.fst) ++ bundle8.map Prod.fst) ++ bundle9.map Prod.fst) ++ bundle10.map Prod.fst) ++ bundle11.map Prod.fst) ++ bundle12.map Prod.fst) ++ bundle13.map Prod.fst) ++ bundle14.map Prod.fst) ++ bundle15.map Prod.fst) ++ bundle16.map Prod.fst) ++ bundle17.map Prod.fst) ++ bundle18.map Prod.fst) ++ bundle19.map Prod.fst) ++ bundle20.map Prod.fst) ++ bundle21.map Prod.fst)
def across : Groups := (((((((bundle22.map Prod.fst ++ bundle23.map Prod.fst) ++ bundle24.map Prod.fst) ++ bundle25.map Prod.fst) ++ bundle26.map Prod.fst) ++ bundle27.map Prod.fst) ++ bundle28.map Prod.fst) ++ bundle29.map Prod.fst)
def cuts : Groups := [[56, 146], [21, 56], [56, 111], [16, 96], [36, 66], [36, 81], [46, 96], [66, 76], [66, 106], [76, 81], [81, 106], [11, 26], [11, 51], [11, 101], [26, 121], [51, 121], [101, 121], [16, 71], [16, 126], [46, 71], [46, 126], [71, 96], [96, 126], [6, 36], [6, 76], [6, 106], [6, 66], [6, 81], [21, 146], [111, 146], [56, 96], [11, 56], [16, 66], [16, 81], [46, 66], [46, 81], [56, 121], [11, 111], [21, 121], [36, 96], [66, 146], [76, 96], [81, 146], [96, 106], [111, 121], [11, 71], [11, 126], [71, 121], [121, 126], [6, 121], [11, 46], [11, 36], [11, 76], [11, 106], [26, 96], [51, 96], [6, 11, 146], [1, 6, 96, 146], [1, 11, 16, 21], [1, 96, 101, 146]]

theorem checks : Zero.layout colors inside=true := by decide +kernel

theorem fivePass {s V : List Nat} (h : Tens.Wide s V) : Avoid s inside :=
  join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (Tens.chapter h ok0) (Tens.chapter h ok1)) (Tens.chapter h ok2)) (Tens.chapter h ok3)) (Tens.chapter h ok4)) (Tens.chapter h ok5)) (Tens.chapter h ok6)) (Tens.chapter h ok7)) (Tens.chapter h ok8)) (Tens.chapter h ok9)) (Tens.chapter h ok10)) (Tens.chapter h ok11)) (Tens.chapter h ok12)) (Tens.chapter h ok13)) (Tens.chapter h ok14)) (Tens.chapter h ok15)) (Tens.chapter h ok16)) (Tens.chapter h ok17)) (Tens.chapter h ok18)) (Tens.chapter h ok19)) (Tens.chapter h ok20)) (Tens.chapter h ok21)

theorem five_sites : Zero.Bound := five checks (by decide) fivePass

theorem sharp : (∀ s, Large s → s.length≤95) ∧ (∃ s, Large s ∧ s.length=95) :=
  sharp_if five_sites

theorem reduce (rem : Missing) : Tens.Rest := back five_sites rem

theorem remaining (rem : Missing) : ResidualCheck := Tens.remaining (reduce rem)

theorem fourPass {s V : List Nat} (h : Tiles.Case s V) : Avoid s cuts := by
  have extra : Avoid s across :=
    join (join (join (join (join (join (join (Tiles.ban h ok22) (Tiles.ban h ok23)) (Tiles.ban h ok24)) (Tiles.ban h ok25)) (Tiles.ban h ok26)) (Tiles.ban h ok27)) (Tiles.ban h ok28)) (Tiles.ban h ok29)
  have wide : Tens.Wide s V := ⟨h.free,h.fixed,h.sub,h.hit,Nat.le_trans h.limit (by decide)⟩
  have use := join (fivePass wide) extra
  have key : cuts.all (fun p => (inside ++ across).contains p)=true := by decide +kernel
  exact fun r hr => use r (List.contains_iff_mem.mp (List.all_eq_true.mp key r hr))

theorem forbidFake {s V : List Nat} (h : Tiles.Case s V) : ¬ [1,6,11,146] ⊆ s :=
  negative h (fourPass h) (by decide +kernel)

theorem sparse : NoPinShape :=
  restrict4 (A:=[1, 56]) (B:=[6, 21, 26, 51, 71, 101, 111, 126]) (C:=[11, 66, 81, 96, 121]) (D:=[16, 36, 46, 76, 106, 146])
    (by decide +kernel) (by decide +kernel) fourPass

theorem rigid {s : List Nat} (w : Unmarked s) :
    (∀ x, x∈openCol s 0 ↔ x∈[1,6,11,16]) ∧
    (∀ i, i∈holes s 2 ↔ i∈gaps) := shape sparse w

theorem supports {s : List Nat} (w : Wins22 s) :
    (∀ x, x∈openCol s 0 ↔ x∈[1,6,11,16]) ∨
    (∀ x, x∈openCol s 0 ↔ x∈[1,131,141,146]) := supports_if sparse w

theorem twentyFour : Exact first 24 Unmarked := twentyFour_if sparse

theorem thirtySeven : Exact allPhotos 37 Wins22 := thirtySeven_if sparse

#print axioms checks
#print axioms fivePass
#print axioms five_sites
#print axioms sharp
#print axioms reduce
#print axioms remaining
#print axioms fourPass
#print axioms forbidFake
#print axioms sparse
#print axioms rigid
#print axioms supports
#print axioms twentyFour
#print axioms thirtySeven
end Zero
