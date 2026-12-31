import Ten
namespace Tens
open Columns Rim PairCut Saturation Tiles
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

/-- Sparse sites of a color cannot coexist with the given anchor. -/
def patternFor (p : Nat) (colors labels : Groups) :=
  colors.length == 3 && (List.range 30).all (fun i =>
    colors.flatten.contains (point 0 i) || labels.contains [p,point 0 i]) &&
  colors.all fun g => g.all fun x => g.all fun y =>
    decide (y≤x) || anchors x y || labels.contains [p,x,y]

private theorem double {U : List Nat} {x y : Nat} (hx : x∈U) (hy : y∈U)
    (lt : x<y) (eq : anchors x y=true) : Two U := by
  simp [anchors] at eq
  have opts : (x=131 ∧ y=136) ∨ (x=131 ∧ y=141) ∨ (x=136 ∧ y=141) := by omega
  rcases opts with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [Two,hx,hy]

theorem color {p : Nat} {l U : List Nat} (pin : p∈l) {colors labels : Groups}
    (cert : patternFor p colors labels=true) (ok : Avoid l labels)
    (sub : U ⊆ l) (nd : U.Nodup) (loc : Loc U 0) (one : ¬ Two U) : U.length≤3 := by
  simp only [patternFor,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq,
    List.all_eq_true,List.contains_iff_mem] at cert
  have covered : U ⊆ colors.flatten := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (loc x hx).1
    apply (cert.1.2 _ hi).resolve_right
    exact fun bad => ok _ bad (by simp [List.cons_subset,pin,sub hx])
  have no (g) (hg : g∈colors) (x) (mx : x∈g) (y) (myy : y∈g)
      (hx : x∈U) (hy : y∈U) (lt : x<y) : False := by
    rcases cert.2 g hg x mx y myy with (le|a)|b
    · omega
    · exact one (double hx hy lt a)
    · exact ok _ b (by simp [List.cons_subset,pin,sub hx,sub hy])
  have same : ∀ g∈colors, ∀ x∈g, ∀ y∈g, x∈U → y∈U → x=y := by
    intro g hg x mx y myy hx hy
    exact Nat.le_antisymm (Nat.le_of_not_gt (no _ hg y myy x mx hy hx))
      (Nat.le_of_not_gt (no _ hg x mx y myy hx hy))
  obtain ⟨D,len,all⟩ := representatives same
  have bound := nd.length_le_of_subset (l₂:=D) (fun x hx => all x hx (covered hx))
  rw [len,cert.1.1] at bound
  exact bound


def Anchored (U : List Nat) := ∃ p ∈ [131,136,141], p ∈ U

def Limit : Prop := ∀ {l U V : List Nat}, Free l → Fixed l 2 → U ⊆ l → V ⊆ l →
  U.Nodup → V.Nodup → Loc U 0 → Loc V 2 → 21≤V.length → Anchored U → U.length≤4

theorem combine {labels : Groups} (accept : ∀ {l V}, Wide l V → Avoid l labels)
    (palette : ∀ p∈[131,136,141], ∃ bags, patternFor p bags labels=true) : Limit := by
  intro l U V f fx su sv du dv lu lv large pin
  by_cases two : Two U
  · have yes : Two l := by
      rcases two with h|h|h
      · exact .inl ⟨su h.1,su h.2⟩
      · exact .inr (.inl ⟨su h.1,su h.2⟩)
      · exact .inr (.inr ⟨su h.1,su h.2⟩)
    exact Nat.le_trans (at_most_four f fx yes su sv du dv lu lv large) (by decide)
  obtain ⟨p,hp,m⟩ := pin
  obtain ⟨bags,ok⟩ := palette p hp
  exact Nat.le_trans (color (su m) ok (accept (wide f fx sv dv lv large)) su du lu two) (by decide)

def Strict : Prop := ∀ {l U V : List Nat}, Free l → Fixed l 2 → U ⊆ l → V ⊆ l →
  U.Nodup → V.Nodup → Loc U 0 → Loc V 2 → 21≤V.length → Anchored U → ¬ Two U → U.length≤3

theorem tighter {labels : Groups} (accept : ∀ {l V}, Wide l V → Avoid l labels)
    (palette : ∀ p∈[131,136,141], ∃ bags, patternFor p bags labels=true) : Strict := by
  intro l U V f fx su sv du dv lu lv large pin one
  obtain ⟨p,hp,m⟩ := pin
  obtain ⟨bags,ok⟩ := palette p hp
  exact color (su m) ok (accept (wide f fx sv dv lv large)) su du lu one

#print axioms tighter
#print axioms color
#print axioms combine
end Tens
