import MidLift
import MidEdges
import MidLeft
import MidThree

namespace Middle
open Columns Saturation PairCut
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

theorem reduce (rem : Rest) : Third.Rest := back MidLong.limit MidShort.limit rem

theorem remaining (rem : Rest) : ResidualCheck := Third.remaining (reduce rem)

theorem partners {v : Nat} (hv : v<5) (ne : v≠1) : At v :=
  partners_if MidLong.limit MidShort.three_sites hv ne

/-- The reflected partners 2 and 4 are covered even for the original list interface. -/
theorem three_sites {v : Nat} (hv : v<5) (ne : v≠1) : Limit v 3 :=
  lift hv (partners hv ne)

theorem edges : (∃ s, Dense 3 s ∧ s.length=93 ∧ [2,137] ⊆ s) ∧
    (∃ s, Dense 3 s ∧ s.length=94 ∧ [2,142,147] ⊆ s) ∧
    (∃ s, Dense 3 s ∧ s.length=94 ∧ [137,142,147] ⊆ s) :=
  ⟨⟨example5,good5.1,good5.2.1,good5.2.2.2⟩,⟨example2,good2.1,good2.2.1,good2.2.2.2⟩,
    ⟨example4,good4.1,good4.2.1,good4.2.2.2⟩⟩

theorem sharp {v : Nat} (hv : v<5) (ne : v≠1) :
    (∀ s, Dense v s → s.length≤94) ∧ (∃ s, Dense v s ∧ s.length=94 ∧ column s v=22) := by
  refine ⟨fun s h => (partners hv ne s h).2,?_⟩
  have : v=0 ∨ v=2 ∨ v=3 ∨ v=4 := by omega
  rcases this with rfl|rfl|rfl|rfl
  · exact ⟨example0,good0.1,good0.2.1,good0.2.2.1⟩
  · exact ⟨example1,good1.1,good1.2.1,good1.2.2.1⟩
  · exact ⟨example2,good2.1,good2.2.1,good2.2.2.1⟩
  · exact ⟨example3,good3.1,good3.2.1,good3.2.2.1⟩

/-- Unlike columns 0 and 2 this floor already applies at 95, with no full-column hypothesis. -/
theorem floor {s : List Nat} (g : Good s) (n : 95≤s.length) : s.length ≤ column s 1 + 90 :=
  floor_if MidLong.limit MidShort.three_sites g n

theorem thin_sharp : (∀ s, Good s → column s 1≤4 → s.length≤94) ∧
    (∃ s, Good s ∧ column s 1≤4 ∧ s.length=94) := by
  constructor
  · intro s g thin
    by_cases n : 95≤s.length
    · have := floor g n
      omega
    omega
  · exact ⟨example0,good0.1.1,by decide,good0.2.1⟩

theorem long_floors {s : List Nat} (g : Good s) (n : 96≤s.length) :
    ∀ c, c<3 → s.length ≤ column s c + 90 := by
  obtain ⟨a,b⟩ := Third.floors g n
  intro c hc
  have : c=0 ∨ c=1 ∨ c=2 := by omega
  rcases this with rfl|rfl|rfl
  · exact a
  · exact floor g (by omega)
  · exact b

def Thin (s : List Nat) := Good s ∧ s.length=95 ∧ ∃ c, c<3 ∧ column s c≤4

theorem equivalence {s : List Nat} : Thin s ↔ Third.Border s := by
  constructor
  · rintro ⟨g,n,c,hc,thin⟩
    refine ⟨g,n,?_⟩
    have : c=0 ∨ c=1 ∨ c=2 := by omega
    rcases this with rfl|rfl|rfl
    · exact .inl thin
    · have := thin_sharp.1 _ g thin
      omega
    · exact .inr thin
  · rintro ⟨g,n,a|b⟩
    · exact ⟨g,n,0,by decide,a⟩
    · exact ⟨g,n,2,by decide,b⟩

/-- Same tickets as r12, now exhaustive for *any* of the three long columns. -/
theorem seventyFour : Third.tickets.Nodup ∧ Third.tickets.length=74 ∧
    (∀ p∈Third.tickets, Thin (Third.showSet p)) ∧
    (∀ p∈Third.tickets, ∀ q∈Third.tickets, Same (Third.showSet p) (Third.showSet q) → p=q) ∧
    (∀ s, Thin s → ∃ p∈Third.tickets, Same s (Third.showSet p)) := by
  obtain ⟨nd,len,each,inj,all⟩ := Third.seventyFour
  exact ⟨nd,len,fun p h => equivalence.mpr (each p h),inj,fun s h => all s (equivalence.mp h)⟩

#print axioms reduce
#print axioms remaining
#print axioms partners
#print axioms three_sites
#print axioms edges
#print axioms sharp
#print axioms floor
#print axioms thin_sharp
#print axioms long_floors
#print axioms equivalence
#print axioms seventyFour
end Middle
