import TenMargin
namespace Decade.V3
open Columns Saturation PairCut
set_option maxHeartbeats 4200000
set_option maxRecDepth 4096

def sample0 := photo 155385769766434737856874989329758726981089214

theorem good0 : Dense 3 sample0 ∧ sample0.length=95 ∧
    column sample0 3=21 ∧ [1, 131, 136, 141, 146] ⊆ sample0 := by
  have g : Good sample0 := check 148 155385769766434737856874989329758726981089214 (by decide) (by decide +kernel)
  refine ⟨⟨g,by decide,?_⟩,by decide,by decide,by decide⟩
  intro z hi ne nv
  change z≠0 at ne
  have : z=1 ∨ z=2 ∨ z=4 := by omega
  rcases this with rfl|rfl|rfl <;> decide
#print axioms good0

def sample1 := photo 155385769766415089271985878312708242998753214

theorem good1 : Dense 3 sample1 ∧ sample1.length=95 ∧
    column sample1 3=21 ∧ [1, 131, 136, 141, 146] ⊆ sample1 := by
  have g : Good sample1 := check 148 155385769766415089271985878312708242998753214 (by decide) (by decide +kernel)
  refine ⟨⟨g,by decide,?_⟩,by decide,by decide,by decide⟩
  intro z hi ne nv
  change z≠0 at ne
  have : z=1 ∨ z=2 ∨ z=4 := by omega
  rcases this with rfl|rfl|rfl <;> decide
#print axioms good1

def sample2 := photo 155385769771627029768636326641543456288077758

theorem good2 : Dense 3 sample2 ∧ sample2.length=95 ∧
    column sample2 3=21 ∧ [1, 131, 136, 141, 146] ⊆ sample2 := by
  have g : Good sample2 := check 148 155385769771627029768636326641543456288077758 (by decide) (by decide +kernel)
  refine ⟨⟨g,by decide,?_⟩,by decide,by decide,by decide⟩
  intro z hi ne nv
  change z≠0 at ne
  have : z=1 ∨ z=2 ∨ z=4 := by omega
  rcases this with rfl|rfl|rfl <;> decide
#print axioms good2

def sample3 := photo 155385769771607381183747215624492972305741758

theorem good3 : Dense 3 sample3 ∧ sample3.length=95 ∧
    column sample3 3=21 ∧ [1, 131, 136, 141, 146] ⊆ sample3 := by
  have g : Good sample3 := check 148 155385769771607381183747215624492972305741758 (by decide) (by decide +kernel)
  refine ⟨⟨g,by decide,?_⟩,by decide,by decide,by decide⟩
  intro z hi ne nv
  change z≠0 at ne
  have : z=1 ∨ z=2 ∨ z=4 := by omega
  rcases this with rfl|rfl|rfl <;> decide
#print axioms good3

def sample4 := photo 333791726042960031761258581207502107214542782

theorem good4 : Dense 3 sample4 ∧ sample4.length=95 ∧
    column sample4 3=21 ∧ [1, 131, 136, 141, 146] ⊆ sample4 := by
  have g : Good sample4 := check 148 333791726042960031761258581207502107214542782 (by decide) (by decide +kernel)
  refine ⟨⟨g,by decide,?_⟩,by decide,by decide,by decide⟩
  intro z hi ne nv
  change z≠0 at ne
  have : z=1 ∨ z=2 ∨ z=4 := by omega
  rcases this with rfl|rfl|rfl <;> decide
#print axioms good4

def sample5 := photo 333791726042940383176369470190451623232206782

theorem good5 : Dense 3 sample5 ∧ sample5.length=95 ∧
    column sample5 3=21 ∧ [1, 131, 136, 141, 146] ⊆ sample5 := by
  have g : Good sample5 := check 148 333791726042940383176369470190451623232206782 (by decide) (by decide +kernel)
  refine ⟨⟨g,by decide,?_⟩,by decide,by decide,by decide⟩
  intro z hi ne nv
  change z≠0 at ne
  have : z=1 ∨ z=2 ∨ z=4 := by omega
  rcases this with rfl|rfl|rfl <;> decide
#print axioms good5

def sample6 := photo 510039282216335997038277790295913877552938478

theorem good6 : Dense 3 sample6 ∧ sample6.length=94 ∧
    column sample6 3=21 ∧ [1, 6, 11, 146] ⊆ sample6 := by
  have g : Good sample6 := check 148 510039282216335997038277790295913877552938478 (by decide) (by decide +kernel)
  refine ⟨⟨g,by decide,?_⟩,by decide,by decide,by decide⟩
  intro z hi ne nv
  change z≠0 at ne
  have : z=1 ∨ z=2 ∨ z=4 := by omega
  rcases this with rfl|rfl|rfl <;> decide
#print axioms good6

def sample7 := photo 690525383984289843603458003219911324861396926

theorem good7 : Dense 3 sample7 ∧ sample7.length=94 ∧
    column sample7 3=21 ∧ [1, 71, 141, 146] ⊆ sample7 := by
  have g : Good sample7 := check 148 690525383984289843603458003219911324861396926 (by decide) (by decide +kernel)
  refine ⟨⟨g,by decide,?_⟩,by decide,by decide,by decide⟩
  intro z hi ne nv
  change z≠0 at ne
  have : z=1 ∨ z=2 ∨ z=4 := by omega
  rcases this with rfl|rfl|rfl <;> decide
#print axioms good7

def sample8 := photo 674506937965085121847709863913051746318859710

theorem good8 : Dense 3 sample8 ∧ sample8.length=94 ∧
    column sample8 3=21 ∧ [1, 11, 141, 146] ⊆ sample8 := by
  have g : Good sample8 := check 148 674506937965085121847709863913051746318859710 (by decide) (by decide +kernel)
  refine ⟨⟨g,by decide,?_⟩,by decide,by decide,by decide⟩
  intro z hi ne nv
  change z≠0 at ne
  have : z=1 ∨ z=2 ∨ z=4 := by omega
  rcases this with rfl|rfl|rfl <;> decide
#print axioms good8

def sample9 := photo 690362043592721550090415556928872940018660846

theorem good9 : Dense 3 sample9 ∧ sample9.length=94 ∧
    column sample9 3=21 ∧ [1, 6, 141, 146] ⊆ sample9 := by
  have g : Good sample9 := check 148 690362043592721550090415556928872940018660846 (by decide) (by decide +kernel)
  refine ⟨⟨g,by decide,?_⟩,by decide,by decide,by decide⟩
  intro z hi ne nv
  change z≠0 at ne
  have : z=1 ∨ z=2 ∨ z=4 := by omega
  rcases this with rfl|rfl|rfl <;> decide
#print axioms good9

def sample10 := photo 688445238519147273857133175409990495069191614

theorem good10 : Dense 3 sample10 ∧ sample10.length=94 ∧
    column sample10 3=21 ∧ [1, 11, 71, 146] ⊆ sample10 := by
  have g : Good sample10 := check 148 688445238519147273857133175409990495069191614 (by decide) (by decide +kernel)
  refine ⟨⟨g,by decide,?_⟩,by decide,by decide,by decide⟩
  intro z hi ne nv
  change z≠0 at ne
  have : z=1 ∨ z=2 ∨ z=4 := by omega
  rcases this with rfl|rfl|rfl <;> decide
#print axioms good10

def sample11 := photo 599242257725024781290990302319397049582138860

theorem good11 : Dense 3 sample11 ∧ sample11.length=92 ∧
    column sample11 3=21 ∧ [6, 71] ⊆ sample11 := by
  have g : Good sample11 := check 148 599242257725024781290990302319397049582138860 (by decide) (by decide +kernel)
  refine ⟨⟨g,by decide,?_⟩,by decide,by decide,by decide⟩
  intro z hi ne nv
  change z≠0 at ne
  have : z=1 ∨ z=2 ∨ z=4 := by omega
  rcases this with rfl|rfl|rfl <;> decide
#print axioms good11
end Decade.V3
