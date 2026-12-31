import Demands
namespace Tiles
open Columns Rim PairCut Saturation
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

abbrev Groups := List (List Nat)

def anchors (x y : Nat) := [131,136,141].contains x && [131,136,141].contains y

def layout (colors labels : Groups) :=
  colors.length == 4 && (List.range 30).all (fun i =>
    colors.flatten.contains (point 0 i) || labels.contains [point 0 i]) &&
  colors.all fun g => g.all fun x => g.all fun y =>
    decide (y≤x) || anchors x y || labels.contains [x,y]

def Avoid (l : List Nat) (labels : Groups) := ∀ t∈labels, ¬ t ⊆ l

theorem ban {l V : List Nat} (h : Case l V) {rs : List Rule} (check : rs.all accepts = true) :
    Avoid l (rs.map Prod.fst) := by
  intro t ht
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ht
  exact rule h (List.all_eq_true.mp check _ hr)

theorem join {l : List Nat} {a b : Groups} (x : Avoid l a) (y : Avoid l b) : Avoid l (a++b) := by
  intro t ht
  rcases List.mem_append.mp ht with m|m
  · exact x _ m
  · exact y _ m

/-- One representative per color, allowing empty colors. -/
theorem representatives {groups : Groups} {U : List Nat}
    (same : ∀ g∈groups, ∀ x∈g, ∀ y∈g, x∈U → y∈U → x=y) :
    ∃ D : List Nat, D.length=groups.length ∧ ∀ x∈U, x∈groups.flatten → x∈D := by
  induction groups with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons g gs ih =>
    obtain ⟨D,len,get⟩ := ih (fun t ht => same t (List.mem_cons_of_mem _ ht))
    have pick : ∃ a, ∀ x∈U, x∈g → x=a := by
      by_cases e : ∃ a∈g, a∈U
      · obtain ⟨a,ag,au⟩ := e
        exact ⟨a,fun x xu xg => same g (by simp) x xg a ag xu au⟩
      exact ⟨0,fun x xu xg => False.elim (e ⟨x,xg,xu⟩)⟩
    obtain ⟨a,agree⟩ := pick
    refine ⟨a::D,by simp [len],?_⟩
    intro x xu m
    rw [List.flatten_cons,List.mem_append] at m
    exact List.mem_cons.mpr (m.imp (agree x xu) (get x xu))

private theorem double {U : List Nat} {x y : Nat} (hx : x∈U) (hy : y∈U)
    (lt : x<y) (eq : anchors x y=true) : Two U := by
  simp [anchors] at eq
  have opts : (x=131 ∧ y=136) ∨ (x=131 ∧ y=141) ∨ (x=136 ∧ y=141) := by omega
  rcases opts with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [Two,hx,hy]

theorem paint {l U : List Nat} {colors labels : Groups}
    (cert : layout colors labels=true) (ok : Avoid l labels)
    (sub : U ⊆ l) (nd : U.Nodup) (loc : Loc U 0) (one : ¬ Two U) : U.length≤4 := by
  simp only [layout,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq,
    List.all_eq_true,List.contains_iff_mem] at cert
  have covered : U ⊆ colors.flatten := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (loc x hx).1
    apply (cert.1.2 _ hi).resolve_right
    exact fun bad => ok _ bad (by simp [List.cons_subset,sub hx])
  have no (g) (hg : g∈colors) (x) (mx : x∈g) (y) (myy : y∈g)
      (hx : x∈U) (hy : y∈U) (lt : x<y) : False := by
    rcases cert.2 g hg x mx y myy with (le|a)|b
    · omega
    · exact one (double hx hy lt a)
    · exact ok _ b (by simp [List.cons_subset,sub hx,sub hy])
  have same : ∀ g∈colors, ∀ x∈g, ∀ y∈g, x∈U → y∈U → x=y := by
    intro g hg x mx y myy hx hy
    exact Nat.le_antisymm (Nat.le_of_not_gt (no _ hg y myy x mx hy hx))
      (Nat.le_of_not_gt (no _ hg x mx y myy hx hy))
  obtain ⟨D,len,all⟩ := representatives same
  have bound := nd.length_le_of_subset (l₂:=D) (fun x hx => all x hx (covered hx))
  rw [len,cert.1.1] at bound
  exact bound

/-- In contrast to r05, no anchor is required. This theorem is only
    instantiated with an independently checked coloring and its labels. -/
theorem combine {colors labels : Groups} (cert : layout colors labels=true)
    (accept : ∀ {l V}, Case l V → Avoid l labels)
    {l U V : List Nat} (f : Free l) (fixed : Fixed l 2) (su : U ⊆ l) (sv : V ⊆ l)
    (du : U.Nodup) (dv : V.Nodup) (lu : Loc U 0) (lv : Loc V 2)
    (large : 22≤V.length) : U.length≤4 := by
  by_cases two : Two U
  · have pin : Two l := by
      rcases two with h|h|h
      · exact .inl ⟨su h.1,su h.2⟩
      · exact .inr (.inl ⟨su h.1,su h.2⟩)
      · exact .inr (.inr ⟨su h.1,su h.2⟩)
    exact at_most_four f fixed pin su sv du dv lu lv (by omega)
  obtain ⟨hit,sz⟩ := account f sv dv lv
  have h : Case l V := ⟨f,fixed,sv,hit,by omega⟩
  exact paint cert (accept h) su du lu two

#print axioms representatives
#print axioms paint
#print axioms combine
end Tiles
