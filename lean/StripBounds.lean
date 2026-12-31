import Examples10
import Choice1
import Choice136
import Choice141
import Choice146
namespace Strip
open Columns Saturation Tiles
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

theorem palettes : ∀ t∈core, ∃ bags, bags.length=3 ∧ Near.layout bags ([t]::banned)=true := by
  intro t ht
  simp [core] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact ⟨choice1,by decide,option1⟩
  · exact ⟨choice136,by decide,option136⟩
  · exact ⟨choice141,by decide,option141⟩
  · exact ⟨choice146,by decide,option146⟩

theorem three_sites : Limit 22 3 := three narrow obstruction palettes

theorem sharp94 : (∀ s, Dense 22 s → s.length≤94) ∧ (∃ s, Dense 22 s ∧ s.length=94) :=
  sharp_if three_sites

theorem sharp95 : (∀ s, Dense 21 s → s.length≤95) ∧ (∃ s, Dense 21 s ∧ s.length=95) :=
  ⟨fun _ h => (upper_if five_sites three_sites h).1,large,large_ok.1,large_ok.2.1⟩

theorem profile95 {s : List Nat} (h : Dense 21 s) (sz : s.length=95) :
    profile s=[5,21,23,23,23] := by
  obtain ⟨u,v⟩ := (upper_if five_sites three_sites h).2 sz
  obtain ⟨_,a,b,c,_⟩ := h
  simp [profile,u,v,a,b,c]

#print axioms palettes
#print axioms three_sites
#print axioms sharp94
#print axioms sharp95
#print axioms profile95
end Strip
