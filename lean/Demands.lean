import Corner

/- A certificate for ruling out a set of sparse sites. Each obligation
   offers several six-term lines; all its dense rows may not be occupied
   at once. Nine disjoint obligations need nine different holes. -/
namespace Tiles
open Columns Rim Packed PairCut
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

abbrev Atom := List Nat × Lines
abbrev Rule := List Nat × List Atom × List (List Nat)

def fetch (library : List Atom) (i : Nat) : Atom := library[i]?.getD ([],[])

def form (groups : List (List Nat)) :=
  (groups == [[1],[2],[3],[27,29]]) ||
    (groups.length == 9 && decide groups.flatten.Nodup)

def test (p : List Nat) (a : Atom) :=
  if a.1.all (· < 30) then
    LinesAt (cell 2 (a.1.map (point 2) ++ p)) a.2
  else 0

def weight (p : List Nat) (atoms : List Atom) :=
  if form (atoms.map Prod.fst) then both atoms (test p) (low N) else 0

def accepts (r : Rule) := (anyOf r.2.2 fun pick =>
  weight r.1 (pick.map (fetch r.2.1))) == low N

theorem distinct {gs : List (List Nat)} {H : List Nat} (sep : gs.flatten.Nodup)
    (meet : ∀ g∈gs, ∃ i∈g, i∈H) :
    ∃ D : List Nat, D.length=gs.length ∧ D.Nodup ∧ D ⊆ H ∧ D ⊆ gs.flatten := by
  induction gs with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons g tail ih =>
    rw [List.flatten_cons,List.nodup_append] at sep
    obtain ⟨i,inG,inH⟩ := meet g (by simp)
    obtain ⟨D,len,nd,sub,take⟩ := ih sep.2.1 (fun u hu => meet u (List.mem_cons_of_mem g hu))
    have new : i ∉ D := by
      intro m
      exact sep.2.2 i inG i (take m) rfl
    refine ⟨i::D,by simp [len],List.nodup_cons.mpr ⟨new,nd⟩,?_,?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl|m
      · exact inH
      · exact sub m
    · intro x hx
      rw [List.flatten_cons,List.mem_append]
      rcases List.mem_cons.mp hx with rfl|m
      · exact .inl inG
      · exact .inr (take m)

theorem too_many {gs : List (List Nat)} {H : List Nat} (shape : form gs=true)
    (meet : ∀ g∈gs, ∃ i∈g, i∈H) (g : hits H) (sz : H.length≤8) (bound : ∀ i∈H, i<30) : False := by
  simp only [form,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at shape
  rcases shape with rfl|⟨len,nd⟩
  · have a := meet [1] (by simp)
    have b := meet [2] (by simp)
    have c := meet [3] (by simp)
    have d := meet [27,29] (by simp)
    simp at a b c
    obtain ⟨i,m,h⟩ := d
    apply corner g sz bound a b c
    simp at m
    rcases m with rfl|rfl <;> simp [h]
  · obtain ⟨D,n,u,s,_⟩ := distinct nd meet
    have := u.length_le_of_subset s
    omega

-- Same local table interpretation as the private lemma in r04 Panels.
private theorem sound {l t : List Nat} {v j x : Nat} (hj : j<N) (h : View l v j) (ht : t ⊆ l)
    (bit : (cell v t x).testBit j = true) : x ∈ l := by
  unfold cell at bit
  split at bit
  · exact ht (by assumption)
  split at bit
  · simp at bit
  rename_i ok
  have lim : x < 149 := by omega
  have atx : table[x]?.getD 0 = panel x := by simp [table,lim]
  rw [atx] at bit
  let c := (x-1)%5
  have hc : 1≤c ∧ c<5 := by unfold c; omega
  have range : 0 < base c ∧ N ≤ width c * base c * 2^times c := by
    have : c=1 ∨ c=2 ∨ c=3 ∨ c=4 := by omega
    rcases this with eq|eq|eq|eq <;> rw [eq] <;> decide
  obtain ⟨a,mem,test⟩ := (anyOf_bit ..).mp bit
  obtain ⟨ma,present⟩ := List.mem_filter.mp mem
  have idx : index c j = a := of_decide_eq_true ((stripe_bit range.1
    (List.mem_range.mp ma) (Nat.lt_of_lt_of_le hj range.2)).symm.trans test)
  have sub := h c hc.1 hc.2 (by unfold c; omega)
  rw [idx] at sub
  exact sub (List.mem_map.mpr ⟨(x-1)/5,List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),present⟩,
    by unfold point c; omega⟩)

structure Case (l V : List Nat) : Prop where
  free : Free l
  fixed : Fixed l 2
  sub : V ⊆ l
  hit : hits (holes V 2)
  limit : (holes V 2).length≤8

theorem demands {j : Nat} {l V pins : List Nat} (hj : j<N) (view : View l 2 j)
    (h : Case l V) (sub : pins ⊆ l) (a : Atom) (ok : (test pins a).testBit j=true) :
    ∃ i∈a.1, i∈holes V 2 := by
  unfold test at ok
  split at ok
  · rename_i lim
    apply Classical.byContradiction
    intro no
    have known : a.1.map (point 2) ++ pins ⊆ l := by
      intro x hx
      rcases List.mem_append.mp hx with m|m
      · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp m
        apply h.sub
        exact Classical.byContradiction fun miss => no ⟨i,hi,(hmem ..).mpr
          ⟨of_decide_eq_true (List.all_eq_true.mp lim i hi),miss⟩⟩
      exact sub m
    exact falsify h.free (fun _ e => sound hj view known e) ok
  · simp at ok

theorem rule {r : Rule} {l V : List Nat} (h : Case l V) (pass : accepts r=true) : ¬ r.1 ⊆ l := by
  intro sub
  obtain ⟨j,hj,view⟩ := choose h.fixed
  have b := congrArg (fun n : Nat => n.testBit j) (beq_iff_eq.mp pass)
  rw [low_bit,decide_eq_true hj] at b
  obtain ⟨pick,_,ok⟩ := (anyOf_bit ..).mp b
  unfold weight at ok
  split at ok
  · rename_i shape
    apply too_many shape _ h.hit h.limit (fun _ m => ((hmem ..).mp m).1)
    intro G mem
    obtain ⟨a,ma,rfl⟩ := List.mem_map.mp mem
    exact demands hj view h sub a (((both_bit ..).mp ok).2 _ ma)
  · simp at ok

#print axioms distinct
#print axioms too_many
#print axioms demands
#print axioms rule
end Tiles
