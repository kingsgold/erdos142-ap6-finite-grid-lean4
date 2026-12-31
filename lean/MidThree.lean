import MidFour
import Plank32
import Plank33
import Plank34
import Plank35
namespace MidShort
open Columns Saturation PairCut Tiles
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

def extra : Groups := (((bundle32.map Prod.fst ++ bundle33.map Prod.fst) ++ bundle34.map Prod.fst) ++ bundle35.map Prod.fst)
def cuts : Groups := labels ++ extra
def omit2 : Groups := [[27, 37, 67, 137], [22, 32, 52, 102, 107, 112, 147], [7, 12, 17, 42, 47, 72, 77, 97, 122, 127, 132, 142]]
def omit137 : Groups := [[2, 27, 37, 67], [22, 32, 52, 102, 107, 112, 147], [7, 12, 17, 42, 47, 72, 77, 97, 122, 127, 132, 142]]
def omit142 : Groups := [[2, 27, 37, 67], [22, 32, 52, 102, 107, 112, 147], [7, 12, 17, 42, 47, 72, 77, 97, 122, 127, 132, 137]]

theorem clear {l V : List Nat} (h : Wide l V) : Avoid l cuts :=
  join (pass h) (join (join (join (MidShort.chapter h ok32) (MidShort.chapter h ok33)) (MidShort.chapter h ok34)) (MidShort.chapter h ok35))

theorem forbidden : Middle.triangle∈cuts := by decide +kernel

theorem no_triangle {l V : List Nat} (h : Wide l V) : ¬ [2,137,142] ⊆ l :=
  clear h _ forbidden

theorem no_quad {l V : List Nat} (h : Wide l V) : ¬ [2,137,142,147] ⊆ l := by
  intro sub
  exact no_triangle h (List.Subset.trans (by decide : [2,137,142] ⊆ [2,137,142,147]) sub)

theorem palettes : ∀ t∈Middle.triangle, ∃ b, b.length=3 ∧ Middle.layout b ([t]::cuts)=true := by
  intro t ht
  simp [Middle.triangle] at ht
  rcases ht with rfl|rfl|rfl
  · exact ⟨omit2,by decide,by decide +kernel⟩
  · exact ⟨omit137,by decide,by decide +kernel⟩
  · exact ⟨omit142,by decide,by decide +kernel⟩

theorem three_sites : Middle.Limit 3 3 := Middle.three clear forbidden palettes

#print axioms clear
#print axioms forbidden
#print axioms no_triangle
#print axioms no_quad
#print axioms palettes
#print axioms three_sites
end MidShort
