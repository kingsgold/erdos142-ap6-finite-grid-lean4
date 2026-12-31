import Anchored
import Deck0
import Deck1
import Deck2
import Deck3
import Deck4
import Deck5
import Deck6
import Deck7
import Deck8
import Deck9
import Deck10
import Deck11
import Deck12
import Deck13
import Deck14
import Deck15
import Deck16
import Deck17
import Deck18
import Deck19
namespace Tens
open Tiles Saturation PairCut
set_option maxHeartbeats 4500000
set_option maxRecDepth 4096

def palette131 : Groups := [[1], [6, 126, 146], [131, 136, 141]]
def palette136 : Groups := [[1], [126, 146], [131, 136, 141]]
def palette141 : Groups := [[1], [146], [131, 136, 141]]
def labels : Groups := (((((((((((((((((((deck0.map Prod.fst ++ deck1.map Prod.fst) ++ deck2.map Prod.fst) ++ deck3.map Prod.fst) ++ deck4.map Prod.fst) ++ deck5.map Prod.fst) ++ deck6.map Prod.fst) ++ deck7.map Prod.fst) ++ deck8.map Prod.fst) ++ deck9.map Prod.fst) ++ deck10.map Prod.fst) ++ deck11.map Prod.fst) ++ deck12.map Prod.fst) ++ deck13.map Prod.fst) ++ deck14.map Prod.fst) ++ deck15.map Prod.fst) ++ deck16.map Prod.fst) ++ deck17.map Prod.fst) ++ deck18.map Prod.fst) ++ deck19.map Prod.fst)

theorem validColors : ∀ p∈[131,136,141], ∃ bags, patternFor p bags labels=true := by
  intro p hp
  simp at hp
  rcases hp with rfl|rfl|rfl
  · exact ⟨palette131,by decide +kernel⟩
  · exact ⟨palette136,by decide +kernel⟩
  · exact ⟨palette141,by decide +kernel⟩

theorem blocks {l V : List Nat} (h : Wide l V) : Avoid l labels :=
  join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (chapter h valid0) (chapter h valid1)) (chapter h valid2)) (chapter h valid3)) (chapter h valid4)) (chapter h valid5)) (chapter h valid6)) (chapter h valid7)) (chapter h valid8)) (chapter h valid9)) (chapter h valid10)) (chapter h valid11)) (chapter h valid12)) (chapter h valid13)) (chapter h valid14)) (chapter h valid15)) (chapter h valid16)) (chapter h valid17)) (chapter h valid18)) (chapter h valid19)

theorem limit : Limit := Tens.combine blocks validColors
theorem single_limit : Strict := tighter blocks validColors

theorem single_sharp : (∀ s, Single s → s.length≤94) ∧ (∃ s, Single s ∧ s.length=94) :=
  ⟨fun _ => upper_one single_limit,exemplar,attains⟩

/-- The same thirteen membership classes exhaust the larger one-or-more
    anchor family. This does not count the zero-anchor class. -/
theorem thirteen_more :
    album.Nodup ∧ album.length=13 ∧
    (∀ m ∈ album, Family (photo m) ∧ (photo m).length=95) ∧
    (∀ a ∈ album, ∀ b ∈ album, Same (photo a) (photo b) → a=b) ∧
    (∀ s, Family s → s.length=95 → ∃ m ∈ album, Same s (photo m)) := by
  obtain ⟨nd,n,each,inj,exh⟩ := PairCut.thirteen
  exact ⟨nd,n,fun m hm => (equivalent single_limit).mpr (each m hm),inj,
    fun s h sz => exh s ((equivalent single_limit).mp ⟨h,sz⟩)⟩

theorem sharp : (∀ s, Family s → s.length≤95) ∧ (∃ s, Family s ∧ s.length=95) :=
  sharp_if limit

theorem reduce (rem : Rest) : Tiles.Left := back limit rem

theorem remaining (rem : Rest) : ResidualCheck := Tiles.remaining (reduce rem)

#print axioms validColors
#print axioms blocks
#print axioms limit
#print axioms single_limit
#print axioms single_sharp
#print axioms thirteen_more
#print axioms sharp
#print axioms reduce
#print axioms remaining
end Tens
