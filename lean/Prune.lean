import Columns

/- Connect the closed pinned case to the actual residual input format.
   Thanks to clipping, the external checker need never consider k = 4
   unless a hot column uses a top site (146, 147 or 148). -/
namespace Columns
open Saturation
set_option maxHeartbeats 900000

/-- The only remaining branches. Keep precisely the original U,V interface
    except for the additional disjunction before the final clause. -/
def PendingAt (a b c u v : Nat) : Prop :=
  ∀ A ∈ allowed a, ∀ B ∈ allowed b, ∀ C ∈ allowed c,
  ∀ k, 4 ≤ k → k ≤ 13 →
  ∀ U V : List Nat, U.Nodup → V.Nodup → U.length = k → V.length = 27-k →
  (∀ x ∈ U, x ∈ (List.range 30).map (point u) ∧ x ≤ 148) →
  (∀ x ∈ V, x ∈ (List.range 30).map (point v) ∧ x ≤ 148) →
  (5 ≤ k ∨ A.testBit 29 = true ∨ B.testBit 29 = true ∨ C.testBit 29 = true ∨ point v 29 ∈ V) →
  ¬ Free (sites a A ++ sites b B ++ sites c C ++ U ++ V)

def Pending : Prop := ∀ a b c u v, [a,b,c,u,v].Perm [0,1,2,3,4] → a < b → b < c →
    PendingAt a b c u v

private def clip (u : Nat) (l : List Nat) :=
  (List.range 149).filter (fun x => decide (0 < x ∧ x ∈ l ∧ (x ≤ 145 ∨ (x-1)%5 = u)))

private theorem cmem {u x : Nat} {l : List Nat} : x ∈ clip u l ↔
    x < 149 ∧ 0 < x ∧ x ∈ l ∧ (x ≤ 145 ∨ (x-1)%5 = u) := by simp [clip]

private theorem cg {l : List Nat} (h : Free l) (u : Nat) : Good (clip u l) := by
  have sub : clip u l ⊆ l := fun _ m => (cmem.mp m).2.2.1
  refine ⟨List.filter_sublist.nodup List.nodup_range,?_,?_⟩
  · intro x hx
    have := cmem.mp hx
    omega
  · intro a d hd h0 h1 h2 h3 h4 h5
    exact h a d hd (sub h0) (sub h1) (sub h2) (sub h3) (sub h4) (sub h5)

private theorem off (u r : Nat) (l : List Nat) (hr : r < 5) (ne : r ≠ u) :
    point r 29 ∉ clip u l := by
  intro hx
  have h := cmem.mp hx
  unfold point at h
  omega

private theorem mapped {l : List Nat} (r : Nat) (h : l.Nodup) : (l.map (point r)).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    obtain ⟨absent,nd⟩ := List.nodup_cons.mp h
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_, ih nd⟩
    intro bad
    obtain ⟨z,hz,e⟩ := List.mem_map.mp bad
    unfold point at e
    have eq : z=a := by omega
    exact absent (eq ▸ hz)

private theorem fixed_cap {u r m : Nat} {l : List Nat} (hr : r < 5)
    (hm : m ∈ allowed r) (notop : m.testBit 29 ≠ true) (sub : sites r m ⊆ l) :
    23 ≤ column (clip u l) r := by
  have check : bank.all (fun b => ((List.range 30).filter b.testBit).length == 23) = true := by decide
  have ok : m ∈ bank := by
    unfold allowed at hm
    split at hm
    · simp [shortBank] at hm
      rcases hm with rfl|rfl <;> decide
    · exact hm
  have sz : (sites r m).length = 23 := by
    rw [sites,List.length_map]
    exact beq_iff_eq.mp (List.all_eq_true.mp check m ok)
  have nd : (sites r m).Nodup := mapped _ (List.filter_sublist.nodup List.nodup_range)
  rw [← sz]
  apply nd.length_le_of_subset (l₂ := openCol (clip u l) r)
  intro x hx
  have ml := sub hx
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  obtain ⟨ir,hb⟩ := List.mem_filter.mp hi
  have lt := List.mem_range.mp ir
  have ni : i ≠ 29 := fun e => notop (e ▸ hb)
  rw [openCol,List.mem_filter,cmem,beq_iff_eq]
  unfold point at *
  exact ⟨⟨by omega,by omega,ml,.inl (by omega)⟩,by omega⟩

private theorem flexible_cap {u r : Nat} {l w : List Nat} (hr : r < 5) (nd : w.Nodup)
    (loc : ∀ x ∈ w, x ∈ (List.range 30).map (point r) ∧ x ≤ 148)
    (keep : r=u ∨ point r 29 ∉ w) (sub : w ⊆ l) : w.length ≤ column (clip u l) r := by
  apply nd.length_le_of_subset (l₂ := openCol (clip u l) r)
  intro x hx
  have ml := sub hx
  obtain ⟨mem,lim⟩ := loc x hx
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
  have lt := List.mem_range.mp hi
  have choice : r=u ∨ i ≠ 29 := keep.imp_right fun h e => h (e ▸ hx)
  rw [openCol,List.mem_filter,cmem,beq_iff_eq]
  unfold point at *
  exact ⟨⟨by omega,by omega,ml,by omega⟩,by omega⟩

/-- No assumption on the row enumeration except the explicitly smaller Pending. -/
theorem restoreAt {a b c u v : Nat} (p : [a,b,c,u,v].Perm [0,1,2,3,4])
    (rem : PendingAt a b c u v) : Branch a b c u v := by
  intro A ma B mb C mc k lo hi U V du dv su sv lu lv
  by_cases ready : 5 ≤ k ∨ A.testBit 29 = true ∨ B.testBit 29 = true ∨ C.testBit 29 = true ∨ point v 29 ∈ V
  · exact rem A ma B mb C mc k lo hi U V du dv su sv lu lv ready
  simp only [not_or] at ready
  obtain ⟨small,na,nb,nc,nv⟩ := ready
  have bounds : ∀ x ∈ [a,b,c,u,v], x < 5 := by
    intro x hx
    have z := p.mem_iff.mp hx
    simp at z
    omega
  have ra := bounds a (by simp)
  have rb := bounds b (by simp)
  have rc := bounds c (by simp)
  have ru := bounds u (by simp)
  have rv := bounds v (by simp)
  let l := sites a A ++ sites b B ++ sites c C ++ U ++ V
  intro free
  have g : Good (clip u l) := cg free u
  have f1 : 23 ≤ column (clip u l) a := fixed_cap ra ma na (by intro x h; simp [l,h])
  have f2 : 23 ≤ column (clip u l) b := fixed_cap rb mb nb (by intro x h; simp [l,h])
  have f3 : 23 ≤ column (clip u l) c := fixed_cap rc mc nc (by intro x h; simp [l,h])
  have f4 : V.length ≤ column (clip u l) v := flexible_cap rv dv lv (.inr nv) (by intro x h; simp [l,h])
  have f5 : U.length ≤ column (clip u l) u := flexible_cap ru du lu (.inl rfl) (by intro x h; simp [l,h])
  have hpin : Pinned (clip u l) u := by
    intro z hz ne
    refine ⟨Nat.le_antisymm (cap allSlices _ g z) ?_,off u z l hz ne⟩
    have hz' : z ∈ [0,1,2,3,4] := by simp; omega
    have pos := p.mem_iff.mpr hz'
    simp at pos
    rcases pos with rfl|rfl|rfl|rfl|rfl
    · exact f1
    · exact f2
    · exact f3
    · contradiction
    · omega
  have := Pin.sparse allSlices _ g u ru hpin
  omega

theorem restore (rem : Pending) : Branches := by
  intro a b c u v p ab bc
  exact restoreAt p (rem a b c u v p ab bc)

theorem pruned (h : Pending) : ResidualCheck := residual (restore h)

/-- An oriented pair is lexicographically smaller than its mirror.
    Residue 1 is the only fixed residue, so it never fixes a pair. -/
def mirror (x : Nat) := 149-x
def mc (r : Nat) := (147-r)%5
def oriented (u v : Nat) := u < mc u ∨ (u = mc u ∧ v < mc v)
def Half : Prop := ∀ a b c u v, [a,b,c,u,v].Perm [0,1,2,3,4] → a<b → b<c →
    oriented u v → PendingAt a b c u v

private theorem reflect_nd (l : List Nat) (h : l.Nodup) (b : ∀ x ∈ l, 1 ≤ x ∧ x ≤ 148) :
    (l.map mirror).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x l ih =>
    obtain ⟨miss,nd⟩ := List.nodup_cons.mp h
    rw [List.map_cons,List.nodup_cons]
    have tail := fun y (hy : y ∈ l) => b y (by simp [hy])
    refine ⟨?_,ih nd tail⟩
    intro bad
    obtain ⟨y,hy,eq⟩ := List.mem_map.mp bad
    have hx := b x (by simp)
    have hb := tail y hy
    unfold mirror at eq
    have : y=x := by omega
    exact miss (this ▸ hy)

theorem reflect_good {s : List Nat} (h : Good s) : Good (s.map mirror) := by
  have inv (x : Nat) (m : x ∈ s.map mirror) : 1 ≤ x ∧ x ≤ 148 ∧ 149-x ∈ s := by
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp m
    have := h.2.1 _ hy
    unfold mirror
    rw [show 149-(149-y)=y by omega]
    exact ⟨by omega,by omega,hy⟩
  refine ⟨reflect_nd s h.1 h.2.1,fun x hx => ⟨(inv x hx).1,(inv x hx).2.1⟩,?_⟩
  intro a d hd h0 h1 h2 h3 h4 h5
  have hi := inv _ h5
  apply h.2.2 (149-(a+5*d)) d hd hi.2.2
  · rw [show 149-(a+5*d)+d=149-(a+4*d) by omega]; exact (inv _ h4).2.2
  · rw [show 149-(a+5*d)+2*d=149-(a+3*d) by omega]; exact (inv _ h3).2.2
  · rw [show 149-(a+5*d)+3*d=149-(a+2*d) by omega]; exact (inv _ h2).2.2
  · rw [show 149-(a+5*d)+4*d=149-(a+d) by omega]; exact (inv _ h1).2.2
  · rw [show 149-(a+5*d)+5*d=149-a by omega]; exact (inv _ h0).2.2

theorem reflect_col {s : List Nat} (h : ∀ x ∈ s, 1 ≤ x ∧ x ≤ 148)
    (r : Nat) (hr : r<5) : column (s.map mirror) (mc r) = column s r := by
  induction s with
  | nil => rfl
  | cons x l ih =>
    have hx := h x (by simp)
    have eq : ((mirror x-1)%5 == mc r) = ((x-1)%5 == r) := by
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq,mirror,mc]; omega
    have tail := ih (fun y hy => h y (by simp [hy]))
    unfold column at *
    simp only [List.map_cons,List.filter_cons,eq]
    split <;> simp only [List.length_cons,tail]

/- Local copies of the two private permutation lemmas from Residual.
   They permit orienting the open pair before applying any k=4 pruning. -/
private theorem reorder_map (f : Nat → Nat) (r l : List Nat) (p : r.Perm (l.map f)) :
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

private theorem order_hot (s : List Nat) (a b c u v : Nat)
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


private theorem fixed_direction (checks : Half) (s : List Nat) (g : Good s)
    (a b c u v : Nat) (p : [a,b,c,u,v].Perm [0,1,2,3,4]) (side : oriented u v)
    (ha : column s a = 23) (hb : column s b = 23) (hc : column s c = 23)
    (k : Nat) (lo : 4 ≤ k) (hi : k ≤ 13) (hu : k ≤ column s u) (hv : 27 ≤ k+column s v) :
    False := by
  obtain ⟨i,j,r,pr,ij,jr,ii,jj,rr⟩ := order_hot s a b c u v ha hb hc p
  exact branch_cut allSlices s g i j r u v ii jj rr k lo hi hu hv
    (restoreAt pr (checks i j r u v pr ij jr side))

private theorem either_side {u v : Nat} (hu : u<5) (hv : v<5) (ne : u≠v) :
    oriented u v ∨ oriented (mc u) (mc v) := by
  have chk : (List.range 5).all (fun x => (List.range 5).all (fun y =>
    decide (x=y ∨ x < mc x ∨ (x = mc x ∧ y < mc y) ∨
      mc x < mc (mc x) ∨ (mc x = mc (mc x) ∧ mc y < mc (mc y))))) = true := by decide
  have row := List.all_eq_true.mp chk u (List.mem_range.mpr hu)
  have z := of_decide_eq_true (List.all_eq_true.mp row v (List.mem_range.mpr hv))
  simpa only [ne,false_or,or_assoc,oriented] using z

theorem by_half (checks : Half) : ResidualCheck := by
  intro s g x y p k lo hi hu hv
  obtain ⟨t,pt,eq⟩ := reorder_map (column s) [23,23,23,x,y] [0,1,2,3,4] p.symm
  have l := pt.length_eq
  match t with
  | [a,b,c,u,v] =>
    simp only [List.map_cons,List.map_nil,List.cons.injEq] at eq
    obtain ⟨ha,hb,hc,rfl,rfl,_⟩ := eq
    have bounds : ∀ w ∈ [a,b,c,u,v], w < 5 := by
      intro w hw
      have z := pt.mem_iff.mp hw
      simp at z
      omega
    have nd := pt.symm.nodup (by decide)
    simp only [List.nodup_cons, List.mem_cons, not_or] at nd
    have ru := bounds u (by simp)
    have rv := bounds v (by simp)
    rcases either_side ru rv (by omega) with side|side
    · exact fixed_direction checks s g a b c u v pt side ha hb hc k lo hi hu hv
    · have perm : [mc a,mc b,mc c,mc u,mc v].Perm [0,1,2,3,4] :=
        (pt.map mc).trans (by decide)
      refine fixed_direction checks (s.map mirror) (reflect_good g) _ _ _ _ _ perm side
        ?_ ?_ ?_ k lo hi ?_ ?_
      · rw [reflect_col g.2.1 _ (bounds a (by simp))]; exact ha
      · rw [reflect_col g.2.1 _ (bounds b (by simp))]; exact hb
      · rw [reflect_col g.2.1 _ (bounds c (by simp))]; exact hc
      · rw [reflect_col g.2.1 _ ru]; exact hu
      · rw [reflect_col g.2.1 _ rv]; exact hv
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | _::_::_::_::_::_::_ => simp at l

theorem half_cut (checks : Half) (s : List Nat) (g : Good s) (sz : 96 ≤ s.length) :
    (profile s).count 23 ≤ 2 ∧ ∀ x ∈ profile s, 6 ≤ x :=
  transfer domain (by_half checks) s g sz

#print axioms restore
#print axioms pruned
#print axioms by_half
#print axioms half_cut
end Columns
