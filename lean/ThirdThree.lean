import ThirdFour
import Band27
import Band28
import Band29
import Band30
import Band31
import Band32
import Band33
import Band34
import Band35
import Band36
import Band37
import Band38
import Band39
import Band40
namespace Third
open Columns Saturation Tiles PairCut
set_option maxHeartbeats 5500000
set_option maxRecDepth 4096

def extra : Groups := (((((((((((((bundle27.map Prod.fst ++ bundle28.map Prod.fst) ++ bundle29.map Prod.fst) ++ bundle30.map Prod.fst) ++ bundle31.map Prod.fst) ++ bundle32.map Prod.fst) ++ bundle33.map Prod.fst) ++ bundle34.map Prod.fst) ++ bundle35.map Prod.fst) ++ bundle36.map Prod.fst) ++ bundle37.map Prod.fst) ++ bundle38.map Prod.fst) ++ bundle39.map Prod.fst) ++ bundle40.map Prod.fst)
def cuts : Groups := labels ++ extra
def omit6 : Groups := [[1, 66], [11, 16, 21, 51, 71, 96, 101, 106, 131, 136, 141], [26, 31, 41, 46, 56, 76, 81, 111, 126, 146]]
def omit11 : Groups := [[1, 66], [6, 16, 21, 51, 71, 96, 101, 106, 131, 136, 141], [26, 31, 41, 46, 56, 76, 81, 111, 126, 146]]
def omit146 : Groups := [[1, 66], [6, 16, 21, 51, 71, 96, 101, 106, 131, 136, 141], [11, 26, 31, 41, 46, 56, 76, 81, 111, 126]]

theorem clear {l V : List Nat} (h : Wide l V) : Avoid l cuts :=
  join (pass h) (join (join (join (join (join (join (join (join (join (join (join (join (join (Third.chapter h ok27) (Third.chapter h ok28)) (Third.chapter h ok29)) (Third.chapter h ok30)) (Third.chapter h ok31)) (Third.chapter h ok32)) (Third.chapter h ok33)) (Third.chapter h ok34)) (Third.chapter h ok35)) (Third.chapter h ok36)) (Third.chapter h ok37)) (Third.chapter h ok38)) (Third.chapter h ok39)) (Third.chapter h ok40))

theorem forbidden : triangle∈cuts := by decide +kernel

theorem no_triangle {l V : List Nat} (h : Wide l V) : ¬ [6,11,146] ⊆ l :=
  clear h _ forbidden

theorem no_quad {l V : List Nat} (h : Wide l V) : ¬ [1,6,11,146] ⊆ l :=
  fun sub => no_triangle h (fun _ m => sub (List.mem_cons_of_mem 1 m))

theorem palettes : ∀ t∈triangle, ∃ b, b.length=3 ∧ Near.layout b ([t]::cuts)=true := by
  intro t ht
  simp [triangle] at ht
  rcases ht with rfl|rfl|rfl
  · exact ⟨omit6,by decide,by decide +kernel⟩
  · exact ⟨omit11,by decide,by decide +kernel⟩
  · exact ⟨omit146,by decide,by decide +kernel⟩

theorem three_sites : Limit 3 := three clear forbidden palettes

#print axioms clear
#print axioms forbidden
#print axioms no_triangle
#print axioms no_quad
#print axioms palettes
#print axioms three_sites
end Third
