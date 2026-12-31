import FiveHoles
import Matrix

namespace PairCut
open Columns Rim Packed Saturation
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

structure Plan where
  pins : List Nat
  groups : List (List Nat)
  bans : Bans
  keys : List Nat
  seed : Lines
  extra : List Lines

def rows (m : Nat) := (List.range 30).filter m.testBit

def fits (keys G : List Nat) :=
    if G=targets 2 then
      (Sieve.live 2 &&& Sieve.trigger 2 (keys.map rows)) == Sieve.live 2
    else decide (G.Nodup ∧ G.length=5) && G.all (fun i => decide (18≤i)) &&
      ((Rows.live G &&& Rows.trigger G (keys.map rows)) == Rows.live G)

def scheme (p : Plan) := p.groups.all (fun G => G.all (fun y => decide (y<30)) && fits p.keys G)

def solid (p : Plan) := LinesAt (value p.keys p.pins) p.seed

def blocked (p : Plan) (i : Nat) := solid p |||
    LinesAt (value p.keys (point 0 (i+1)::p.pins)) (p.extra[i]?.getD [])

def shuts (p : Plan) := (List.range 25).all fun i => blocked p i == low N

/-- The column need not be ordered. -/
def Loc (V : List Nat) (v : Nat) :=
  ∀ x ∈ V, x ∈ (List.range 30).map (point v) ∧ x ≤ 148

theorem account {l V : List Nat} (f : Free l) (sub : V ⊆ l) (nd : V.Nodup) (loc : Loc V 2) :
    hits (holes V 2) ∧ V.length+(holes V 2).length ≤ 30 := by
  have bound (x : Nat) (m : x ∈ V) : 1 ≤ x ∧ x ≤ 148 ∧ (x-1)%5=2 := by
    obtain ⟨h,b⟩ := loc x m
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    unfold point at *; omega
  have ok : Good V := by
    refine ⟨nd,fun x m => ⟨(bound x m).1,(bound x m).2.1⟩,?_⟩
    intro a d hd h0 h1 h2 h3 h4 h5
    exact f a d hd (sub h0) (sub h1) (sub h2) (sub h3) (sub h4) (sub h5)
  have eq : column V 2 = V.length := by
    unfold column
    rw [List.filter_eq_self.mpr (fun x hx => beq_iff_eq.mpr (bound x hx).2.2)]
  have len := Columns.count V ok 2
  exact ⟨hits_col V ok 2,by omega⟩

private theorem fit_sound {keys G V : List Nat} (h : fits keys G = true)
    (hit : hits (holes V 2)) (bound : (holes V 2).length ≤ 9) (hs : G ⊆ holes V 2) :
    ∃ m ∈ keys, sites 2 m ⊆ V := by
  have limits : ∀ key ∈ keys.map rows, ∀ i ∈ key, i<30 := by
    intro key hk i hi
    obtain ⟨m,_,rfl⟩ := List.mem_map.mp hk
    exact List.mem_range.mp (List.mem_filter.mp hi).1
  have pick : ∃ key ∈ keys.map rows, ∀ i ∈ key, point 2 i ∈ V := by
    unfold fits at h
    split at h
    · rename_i eq
      subst G
      exact Sieve.obtain_key (beq_iff_eq.mp h) limits hit bound hs
    · simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,beq_iff_eq] at h
      exact Rows.obtain_key h.2 limits h.1.1.1 h.1.1.2 h.1.2 hit bound hs
  obtain ⟨key,hk,all⟩ := pick
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hk
  refine ⟨m,hm,?_⟩
  intro x hx
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  exact all i hi

structure Scenario (p : Plan) (l V : List Nat) : Prop where
  free : Free l
  fixed : Fixed l 2
  pin : p.pins ⊆ l
  sub : V ⊆ l
  nd : V.Nodup
  loc : Loc V 2
  large : 21 ≤ V.length

structure Certified (p : Plan) : Prop where
  complete : PairCut.complete p.pins p.bans p.groups
  valid : scheme p = true
  narrow : p.keys.length ≤ 34

theorem tag {l V : List Nat} {p : Plan} (h : Scenario p l V) (ok : Certified p) :
    ∃ j<N, Known l p.keys j := by
  have sc := ok.valid
  simp only [scheme,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq] at sc
  obtain ⟨G,hg,hs⟩ := omissions h.free h.fixed h.sub h.pin (fun g m => (sc g m).1) ok.complete
  obtain ⟨hit,budget⟩ := account h.free h.sub h.nd h.loc
  have large := h.large
  obtain ⟨m,hm,sub⟩ := fit_sound (sc G hg).2 hit (by omega) hs
  exact select h.fixed ok.narrow ⟨m,hm,fun _ hx => h.sub (sub hx)⟩

theorem no_seed {l V : List Nat} {p : Plan} (h : Scenario p l V) (ok : Certified p)
    (dead : solid p = low N) : False := by
  obtain ⟨j,hj,z⟩ := tag h ok
  have bit : (solid p).testBit j = true := by rw [dead,low_bit,decide_eq_true hj]
  exact falsify h.free (actual hj z h.pin) bit

/-- At least 21 points in V and the specified pin pair exclude every
    sparse-column position strictly between 1 and 131. -/
theorem no_interior {l V : List Nat} {p : Plan} (h : Scenario p l V) (ok : Certified p)
    (cut : shuts p = true) (i : Nat) (hi : i<25) : point 0 (i+1) ∉ l := by
  intro hx
  obtain ⟨j,hj,z⟩ := tag h ok
  have eq := beq_iff_eq.mp (List.all_eq_true.mp cut i (List.mem_range.mpr hi))
  have bit : (blocked p i).testBit j = true := by rw [eq,low_bit,decide_eq_true hj]
  simp only [blocked,Nat.testBit_or,Bool.or_eq_true] at bit
  rcases bit with a|b
  · exact falsify h.free (actual hj z h.pin) a
  · have present : point 0 (i+1)::p.pins ⊆ l := by
      intro x m
      rcases List.mem_cons.mp m with rfl|m
      · exact hx
      · exact h.pin m
    exact falsify h.free (actual hj z present) b

#print axioms account
#print axioms tag
#print axioms no_seed
#print axioms no_interior
end PairCut
