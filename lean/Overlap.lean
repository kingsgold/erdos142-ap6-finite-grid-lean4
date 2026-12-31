import Palette

/- A row may satisfy several demands. Instead of counting it twice, fix
   six different missing rows, allow three arbitrary further holes, and
   intersect all column APs and residual clauses in that same lane. -/
namespace Tens
open Columns Rim Packed Tiles
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

def width3 := 27000

def lane (D : List Nat) (i : Nat) := if i∈D then low width3 else
  stripe 10 1 30 i ||| stripe 5 30 30 i ||| stripe 0 900 30 i

def runs (D : List Nat) := both [1,2,3,4,5] (fun d =>
  both (List.range (30-5*d)) (fun a => lane D a ||| lane D (a+d) ||| lane D (a+2*d) |||
      lane D (a+3*d) ||| lane D (a+4*d) ||| lane D (a+5*d)) (low width3)) (low width3)

def closed (D : List Nat) (rest : Groups) := decide D.Nodup &&
  (both rest (fun G => anyOf G (lane D)) (runs D) == 0)

def tight : Groups → Bool
  | [a]::[b]::[c]::[d]::X::Y::more =>
    X.all fun x => Y.all fun y => closed [a,b,c,d,x,y] more
  | _ => false

private theorem extras {D H : List Nat} (nd : D.Nodup) (len : D.length=6) (sub : D ⊆ H)
    (sz : H.length≤9) (bound : ∀ i∈H, i<30) :
    ∃ a<30, ∃ b<30, ∃ c<30, H ⊆ c::b::a::D := by
  by_cases e : ∀ i∈H, i∈D
  · exact ⟨0,by decide,0,by decide,0,by decide,fun x h => by simp [e x h]⟩
  obtain ⟨a,h⟩ := Classical.not_forall.mp e
  obtain ⟨ma,na⟩ := Decidable.not_imp_iff_and_not.mp h
  refine ⟨a,bound a ma,?_⟩
  have da := List.nodup_cons.mpr ⟨na,nd⟩
  have sa : a::D ⊆ H := by simp [List.cons_subset,ma,sub]
  by_cases e1 : ∀ i∈H, i∈a::D
  · exact ⟨0,by decide,0,by decide,fun x m => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (e1 x m))⟩
  obtain ⟨b,hb⟩ := Classical.not_forall.mp e1
  obtain ⟨mb,nb⟩ := Decidable.not_imp_iff_and_not.mp hb
  refine ⟨b,bound b mb,?_⟩
  have db := List.nodup_cons.mpr ⟨nb,da⟩
  by_cases e2 : ∀ i∈H, i∈b::a::D
  · exact ⟨0,by decide,fun x m => List.mem_cons_of_mem _ (e2 x m)⟩
  obtain ⟨c,hc⟩ := Classical.not_forall.mp e2
  obtain ⟨mc,nc⟩ := Decidable.not_imp_iff_and_not.mp hc
  refine ⟨c,bound c mc,exact_holes (List.nodup_cons.mpr ⟨nc,db⟩) ?_ (by simp [len]; omega)⟩
  simp [List.cons_subset,ma,mb,mc,sub]

private theorem modDiv {j i m w : Nat} (r q : Nat) (e : j=r+m*w*q)
    (h : r<m*w) (lo : i*w≤r) (hi : r<(i+1)*w) : j%(m*w)/w=i := by
  rw [e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]
  exact Nat.div_eq_of_lt_le lo hi

private theorem realize {D H : List Nat} (nd : D.Nodup) (len : D.length=6) (sub : D ⊆ H)
    (sz : H.length≤9) (bound : ∀ i∈H, i<30) :
    ∃ j<width3, ∀ i∈H, (lane D i).testBit j=true := by
  obtain ⟨a,ha,b,hb,c,hc,all⟩ := extras nd len sub sz bound
  let j := a+30*b+900*c
  have hj : j<width3 := by unfold width3 j; omega
  refine ⟨j,hj,?_⟩
  intro i hi
  have lt := bound i hi
  unfold lane
  split
  · rw [low_bit,decide_eq_true hj]
  rename_i outside
  simp only [Nat.testBit_or,Bool.or_eq_true]
  have pos := all hi
  simp only [List.mem_cons] at pos
  rcases pos with rfl|rfl|rfl|m
  · right
    rw [stripe_bit (by decide) lt (Nat.lt_of_lt_of_le hj (by decide)),decide_eq_true_eq]
    apply modDiv j 0 <;> unfold j <;> omega
  · left; right
    rw [stripe_bit (by decide) lt (Nat.lt_of_lt_of_le hj (by decide)),decide_eq_true_eq]
    apply modDiv (a+30*i) c <;> first | (unfold j; omega) | omega
  · left; left
    rw [stripe_bit (by decide) lt (Nat.lt_of_lt_of_le hj (by decide)),decide_eq_true_eq]
    apply modDiv i (b+30*c) <;> first | (unfold j; omega) | omega
  · contradiction

theorem closed_sound {H D : List Nat} {rest : Groups} (ok : closed D rest=true)
    (len : D.length=6) (sub : D ⊆ H) (meet : ∀ G∈rest, ∃ i∈G, i∈H)
    (hit : hits H) (sz : H.length≤9) (bound : ∀ i∈H, i<30) : False := by
  simp only [closed,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  obtain ⟨j,hj,each⟩ := realize ok.1 len sub sz bound
  have init : (low width3).testBit j=true := by rw [low_bit,decide_eq_true hj]
  have sat : (runs D).testBit j=true := by
    refine (both_bit ..).mpr ⟨init,fun d hd => (both_bit ..).mpr ⟨init,fun x hx => ?_⟩⟩
    simp at hd
    have := List.mem_range.mp hx
    simp only [Nat.testBit_or,Bool.or_eq_true]
    rcases hit d (by omega) (by omega) x (by omega) with h|h|h|h|h|h <;> simp [each _ h]
  have live : (both rest (fun G => anyOf G (lane D)) (runs D)).testBit j=true := by
    refine (both_bit ..).mpr ⟨sat,?_⟩
    intro G hG
    obtain ⟨i,mi,hi⟩ := meet G hG
    exact (anyOf_bit ..).mpr ⟨i,mi,each i hi⟩
  simp [ok.2] at live

theorem tight_sound {H : List Nat} {gs : Groups} (ok : tight gs=true)
    (meet : ∀ G∈gs, ∃ i∈G, i∈H) (hit : hits H) (sz : H.length≤9)
    (bound : ∀ i∈H, i<30) : False := by
  unfold tight at ok
  split at ok
  · rename_i a b c d X Y tail
    have ma := meet [a] (by simp)
    have mb := meet [b] (by simp)
    have mc := meet [c] (by simp)
    have md := meet [d] (by simp)
    simp at ma mb mc md
    obtain ⟨x,mx,hx⟩ := meet X (by simp)
    obtain ⟨y,myy,hy⟩ := meet Y (by simp)
    have t := List.all_eq_true.mp (List.all_eq_true.mp ok x mx) y myy
    apply closed_sound t rfl _ _ hit sz bound
    · simp [List.cons_subset,ma,mb,mc,md,hx,hy]
    · exact fun G m => meet G (by simp [m])
  · contradiction

#print axioms closed_sound
#print axioms tight_sound
end Tens
