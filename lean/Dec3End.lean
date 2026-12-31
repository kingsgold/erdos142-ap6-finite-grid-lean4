import TenRoute
import Dec3Part0
import Dec3Part1
import Dec3Part2
import Dec3Part3
import Dec3Part4
import Dec3Part5
import Dec3Part6
import Dec3Part7
import Dec3Part8
import Dec3Part9
import Dec3Part10
import Dec3Part11
import Dec3Part12
import Dec3Part13
import Dec3Part14
import Dec3Part15
import Dec3Part16
import Dec3Part17
import Dec3Part18
import Dec3Part19
import Dec3Part20
import Dec3Part21
import Dec3Part22
import Dec3Part23
import Dec3Part24
import Dec3Part25
import Dec3Part26
import Dec3Part27
namespace Decade.V3
open Tiles
set_option maxRecDepth 4096
set_option maxHeartbeats 6000000

def labels : Groups := (((((((((((((((((((((((((((cards0.map Prod.fst ++ cards1.map Prod.fst) ++ cards2.map Prod.fst) ++ cards3.map Prod.fst) ++ cards4.map Prod.fst) ++ cards5.map Prod.fst) ++ cards6.map Prod.fst) ++ cards7.map Prod.fst) ++ cards8.map Prod.fst) ++ cards9.map Prod.fst) ++ cards10.map Prod.fst) ++ cards11.map Prod.fst) ++ cards12.map Prod.fst) ++ cards13.map Prod.fst) ++ cards14.map Prod.fst) ++ cards15.map Prod.fst) ++ cards16.map Prod.fst) ++ cards17.map Prod.fst) ++ cards18.map Prod.fst) ++ cards19.map Prod.fst) ++ cards20.map Prod.fst) ++ cards21.map Prod.fst) ++ cards22.map Prod.fst) ++ cards23.map Prod.fst) ++ cards24.map Prod.fst) ++ cards25.map Prod.fst) ++ cards26.map Prod.fst) ++ cards27.map Prod.fst)

theorem pass {l V : List Nat} (h : Wide 3 l V) : Avoid l labels :=
  join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (chapter h ok0) (chapter h ok1)) (chapter h ok2)) (chapter h ok3)) (chapter h ok4)) (chapter h ok5)) (chapter h ok6)) (chapter h ok7)) (chapter h ok8)) (chapter h ok9)) (chapter h ok10)) (chapter h ok11)) (chapter h ok12)) (chapter h ok13)) (chapter h ok14)) (chapter h ok15)) (chapter h ok16)) (chapter h ok17)) (chapter h ok18)) (chapter h ok19)) (chapter h ok20)) (chapter h ok21)) (chapter h ok22)) (chapter h ok23)) (chapter h ok24)) (chapter h ok25)) (chapter h ok26)) (chapter h ok27)

#print axioms pass

def core : List Nat := [6, 71, 141]
def omit6 : Groups := [[1], [11, 46, 51, 81, 106, 116, 121, 131], [16, 21, 26, 66, 76, 101, 111, 141], [31, 36, 41, 71, 96, 126, 136], [56, 61, 86, 91, 146]]
def omit71 : Groups := [[1], [6, 31, 36, 41, 96, 126, 136], [11, 46, 51, 81, 106, 116, 121, 131], [16, 21, 26, 66, 76, 101, 111, 141], [56, 61, 86, 91, 146]]
def omit141 : Groups := [[1], [6, 31, 36, 41, 96, 126, 136], [11, 46, 51, 81, 106, 116, 121, 131], [16, 21, 26, 66, 71, 76, 101, 111], [56, 61, 86, 91, 146]]

theorem cut : core∈labels := by decide +kernel

theorem no_triple {l V : List Nat} (h : Wide 3 l V) : ¬ core ⊆ l := pass h _ cut

theorem no_six {l V : List Nat} (h : Wide 3 l V) : ¬ [1, 6, 11, 71, 141, 146] ⊆ l := by
  intro sub
  exact no_triple h (List.Subset.trans (by decide : core ⊆ [1, 6, 11, 71, 141, 146]) sub)

theorem partitions : ∀ t∈core, ∃ b, b.length=5 ∧ layout 3 b ([t]::labels)=true := by
  intro t ht
  simp [core] at ht
  rcases ht with rfl|rfl|rfl
  · exact ⟨omit6,by decide,by decide +kernel⟩
  · exact ⟨omit71,by decide,by decide +kernel⟩
  · exact ⟨omit141,by decide,by decide +kernel⟩

theorem bound : Limit 3 := conditional (by unfold Valid; decide) pass cut partitions

#print axioms cut
#print axioms no_triple
#print axioms no_six
#print axioms partitions
#print axioms bound
end Decade.V3
