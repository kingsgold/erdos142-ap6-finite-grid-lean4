import TenRoute
import Dec0Part0
import Dec0Part1
import Dec0Part2
import Dec0Part3
import Dec0Part4
import Dec0Part5
import Dec0Part6
import Dec0Part7
import Dec0Part8
import Dec0Part9
import Dec0Part10
import Dec0Part11
import Dec0Part12
namespace Decade.V0
open Tiles
set_option maxRecDepth 4096
set_option maxHeartbeats 6000000

def labels : Groups := ((((((((((((cards0.map Prod.fst ++ cards1.map Prod.fst) ++ cards2.map Prod.fst) ++ cards3.map Prod.fst) ++ cards4.map Prod.fst) ++ cards5.map Prod.fst) ++ cards6.map Prod.fst) ++ cards7.map Prod.fst) ++ cards8.map Prod.fst) ++ cards9.map Prod.fst) ++ cards10.map Prod.fst) ++ cards11.map Prod.fst) ++ cards12.map Prod.fst)

theorem pass {l V : List Nat} (h : Wide 0 l V) : Avoid l labels :=
  join (join (join (join (join (join (join (join (join (join (join (join (chapter h ok0) (chapter h ok1)) (chapter h ok2)) (chapter h ok3)) (chapter h ok4)) (chapter h ok5)) (chapter h ok6)) (chapter h ok7)) (chapter h ok8)) (chapter h ok9)) (chapter h ok10)) (chapter h ok11)) (chapter h ok12)

#print axioms pass

def core : List Nat := [12, 22, 147]
def omit12 : Groups := [[2, 57, 87, 92], [7, 47, 72, 77, 102, 132, 137], [17, 37, 52, 97, 107, 142], [22, 27, 42, 67, 82, 122, 127], [32, 112, 117, 147]]
def omit22 : Groups := [[2, 57, 87, 92], [7, 47, 72, 77, 102, 132, 137], [12, 27, 42, 67, 82, 122, 127], [17, 37, 52, 97, 107, 142], [32, 112, 117, 147]]
def omit147 : Groups := [[2, 57, 87, 92], [7, 47, 72, 77, 102, 132, 137], [12, 27, 42, 67, 82, 122, 127], [17, 37, 52, 97, 107, 142], [22, 32, 112, 117]]

theorem cut : core∈labels := by decide +kernel

theorem no_triple {l V : List Nat} (h : Wide 0 l V) : ¬ core ⊆ l := pass h _ cut

theorem no_six {l V : List Nat} (h : Wide 0 l V) : ¬ [2, 7, 12, 17, 22, 147] ⊆ l := by
  intro sub
  exact no_triple h (List.Subset.trans (by decide : core ⊆ [2, 7, 12, 17, 22, 147]) sub)

theorem partitions : ∀ t∈core, ∃ b, b.length=5 ∧ layout 0 b ([t]::labels)=true := by
  intro t ht
  simp [core] at ht
  rcases ht with rfl|rfl|rfl
  · exact ⟨omit12,by decide,by decide +kernel⟩
  · exact ⟨omit22,by decide,by decide +kernel⟩
  · exact ⟨omit147,by decide,by decide +kernel⟩

theorem bound : Limit 0 := conditional (by unfold Valid; decide) pass cut partitions

#print axioms cut
#print axioms no_triple
#print axioms no_six
#print axioms partitions
#print axioms bound
end Decade.V0
