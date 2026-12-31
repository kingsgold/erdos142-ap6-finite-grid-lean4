import Bridge

/- Close the domain part of the old transfer and separate all residual instances
   by three actual row masks. The short columns must miss row 29. -/
namespace Columns
open Saturation
set_option maxHeartbeats 1500000

def shortBank := [524188639, 528207775]

def allowed (r : Nat) := if 3 ≤ r then shortBank else bank

theorem restrict (cert : Slices) (s : List Nat) (g : Good s) (r : Nat)
    (c : column s r = 23) : ∃ m ∈ allowed r, Represents s r m := by
  obtain ⟨m,hm,rep⟩ := (hot cert s g r (Nat.le_of_eq c.symm)).2
  refine ⟨m,?_,rep⟩
  unfold allowed
  split
  · have limit : bank.all (fun n => n.testBit 29 || shortBank.contains n) = true := by decide
    have b := List.all_eq_true.mp limit m hm
    have h : m.testBit 29 ≠ true := by
      intro hy
      have hh := g.2.1 _ ((rep 29 (by decide)).mp hy)
      unfold point at hh
      omega
    simp [h] at b
    exact b
  · exact hm

/-- A residual branch only asks about actual rows, not arbitrary lists of
    integers. The two unknown columns are reduced to subsets with exactly
    k and 27-k elements. -/
def sites (r m : Nat) := ((List.range 30).filter m.testBit).map (point r)

def openCol (s : List Nat) (r : Nat) := s.filter fun x => (x-1)%5 == r

def Free (l : List Nat) := ∀ a d : Nat, 0 < d → a ∈ l → a+d ∈ l → a+2*d ∈ l →
    a+3*d ∈ l → a+4*d ∈ l → a+5*d ∈ l → False

def Branch (a b c u v : Nat) : Prop :=
  ∀ A ∈ allowed a, ∀ B ∈ allowed b, ∀ C ∈ allowed c,
  ∀ k, 4 ≤ k → k ≤ 13 →
  ∀ U V : List Nat, U.Nodup → V.Nodup → U.length = k → V.length = 27-k →
  (∀ x ∈ U, x ∈ (List.range 30).map (point u) ∧ x ≤ 148) →
  (∀ x ∈ V, x ∈ (List.range 30).map (point v) ∧ x ≤ 148) →
  ¬ Free (sites a A ++ sites b B ++ sites c C ++ U ++ V)

def Branches : Prop := ∀ a b c u v, [a,b,c,u,v].Perm [0,1,2,3,4] →
    a < b → b < c → Branch a b c u v

private theorem bound_open (s : List Nat) (g : Good s) (r n : Nat) (x : Nat)
    (hx : x ∈ (openCol s r).take n) : x ∈ (List.range 30).map (point r) ∧ x ≤ 148 := by
  obtain ⟨m, h⟩ := List.mem_filter.mp (List.mem_of_mem_take hx)
  have eq := beq_iff_eq.mp h
  have size := g.2.1 _ m
  exact ⟨List.mem_map.mpr ⟨(x-1)/5,List.mem_range.mpr (by omega), by unfold point; omega⟩,size.2⟩

private theorem included {s : List Nat} {r m : Nat} (h : Represents s r m) : sites r m ⊆ s := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  obtain ⟨bound,bit⟩ := List.mem_filter.mp hi
  exact (h i (List.mem_range.mp bound)).mp bit

theorem branch_cut (cert : Slices) (s : List Nat) (g : Good s) (a b c u v : Nat)
    (ha : column s a = 23) (hb : column s b = 23) (hc : column s c = 23)
    (k : Nat) (lo : 4 ≤ k) (hi : k ≤ 13) (hu : k ≤ column s u) (hv : 27 ≤ k + column s v)
    (cut : Branch a b c u v) : False := by
  obtain ⟨A,mA,repA⟩ := restrict cert s g a ha
  obtain ⟨B,mB,repB⟩ := restrict cert s g b hb
  obtain ⟨C,mC,repC⟩ := restrict cert s g c hc
  let U := (openCol s u).take k
  let V := (openCol s v).take (27-k)
  have su : U ⊆ s := fun _ h => (List.mem_filter.mp (List.mem_of_mem_take h)).1
  have sv : V ⊆ s := fun _ h => (List.mem_filter.mp (List.mem_of_mem_take h)).1
  have sub : (sites a A ++ sites b B ++ sites c C ++ U ++ V) ⊆ s := by
    intro x hx
    simp only [List.mem_append] at hx
    rcases hx with (((h|h)|h)|h)|h
    · exact included repA h
    · exact included repB h
    · exact included repC h
    · exact su h
    · exact sv h
  apply cut A mA B mB C mC k lo hi U V
  · exact (List.take_sublist ..).nodup (List.filter_sublist.nodup g.1)
  · exact (List.take_sublist ..).nodup (List.filter_sublist.nodup g.1)
  · exact (List.length_take.trans (Nat.min_eq_left hu))
  · have le : 27-k ≤ column s v := by omega
    exact (List.length_take.trans (Nat.min_eq_left le))
  · exact bound_open s g u k
  · exact bound_open s g v (27-k)
  · intro x d hd h0 h1 h2 h3 h4 h5
    exact g.2.2 x d hd (sub h0) (sub h1) (sub h2) (sub h3) (sub h4) (sub h5)

private theorem lift_perm (f : Nat → Nat) (r l : List Nat) (p : r.Perm (l.map f)) :
    ∃ t : List Nat, t.Perm l ∧ t.map f = r := by
  induction r generalizing l with
  | nil =>
    exact ⟨l, .refl l, List.eq_nil_of_length_eq_zero p.length_eq.symm⟩
  | cons x r ih =>
    have h := p.mem_iff.mp (List.mem_cons.mpr (Or.inl rfl))
    obtain ⟨a,ha,eq⟩ := List.mem_map.mp h
    have pa := List.perm_cons_erase ha
    have q := p.trans (pa.map f)
    rw [List.map_cons,eq] at q
    obtain ⟨t,pt,et⟩ := ih (l.erase a) q.cons_inv
    exact ⟨a::t, (List.Perm.cons a pt).trans pa.symm, by simp [eq,et]⟩

private theorem order (s : List Nat) (a b c u v : Nat)
    (ha : column s a = 23) (hb : column s b = 23) (hc : column s c = 23)
    (p : [a,b,c,u,v].Perm [0,1,2,3,4]) :
    ∃ i j k, [i,j,k,u,v].Perm [0,1,2,3,4] ∧ i<j ∧ j<k ∧
      column s i = 23 ∧ column s j = 23 ∧ column s k = 23 := by
  have nd := p.symm.nodup (by decide)
  simp only [List.nodup_cons, List.mem_cons, not_or] at nd
  have ab : [b,a,c,u,v].Perm [0,1,2,3,4] := (List.Perm.swap a b _).trans p
  have bc : [a,c,b,u,v].Perm [0,1,2,3,4] := (List.Perm.cons a (.swap b c _)).trans p
  have ca : [c,a,b,u,v].Perm [0,1,2,3,4] := (List.Perm.swap a c _).trans bc
  have ac : [b,c,a,u,v].Perm [0,1,2,3,4] := (List.Perm.cons b (.swap a c _)).trans ab
  have cb : [c,b,a,u,v].Perm [0,1,2,3,4] := (List.Perm.swap b c _).trans ac
  by_cases h : a < b
  · by_cases k : b < c
    · exact ⟨a,b,c,p,h,k,ha,hb,hc⟩
    by_cases t : a < c
    · exact ⟨a,c,b,bc,t,by omega,ha,hc,hb⟩
    · exact ⟨c,a,b,ca,by omega,h,hc,ha,hb⟩
  · by_cases k : a < c
    · exact ⟨b,a,c,ab,by omega,k,hb,ha,hc⟩
    by_cases t : b < c
    · exact ⟨b,c,a,ac,t,by omega,hb,hc,ha⟩
    · exact ⟨c,b,a,cb,by omega,by omega,hc,hb,ha⟩

theorem residual_of (cert : Slices) (checks : Branches) : ResidualCheck := by
  intro s g x y p k lo hi hu hv
  obtain ⟨t,pt,eq⟩ := lift_perm (column s) [23,23,23,x,y] [0,1,2,3,4] p.symm
  have l := pt.length_eq
  match t with
  | [a,b,c,u,v] =>
    simp only [List.map_cons,List.map_nil,List.cons.injEq] at eq
    obtain ⟨ha,hb,hc,rfl,rfl,_⟩ := eq
    obtain ⟨i,j,r,pr,ij,jr,ii,jj,rr⟩ := order s a b c u v ha hb hc pt
    exact branch_cut cert s g i j r u v ii jj rr k lo hi hu hv (checks i j r u v pr ij jr)
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | _::_::_::_::_::_::_ => simp at l

end Columns
