import Trim
namespace PairCut
open Columns Saturation Rim
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

/-- Five holes at or above 23 leave at most three for [0,22]. The rightmost
    runs would then make the three holes 5,11,17, missing an even run. -/
theorem five_late {H G : List Nat} (g : hits H) (sz : H.length ≤ 8)
    (sub : G ⊆ H) (len : G.length=5) (nd : G.Nodup) (late : ∀ i∈G,23≤i) : False := by
  obtain ⟨a,ma,ha⟩ := blockHole g 0 (by decide)
  obtain ⟨b,mb,hb⟩ := blockHole g 6 (by decide)
  obtain ⟨c,mc,hc⟩ := blockHole g 12 (by decide)
  have cover : H ⊆ a::b::c::G := by
    apply exact_holes _ _ (by simp only [List.length_cons,len]; omega)
    · have miss (i : Nat) (hi : i<23) : i ∉ G := fun m => by have := late i m; omega
      simp [nd,miss a (by omega),miss b (by omega),miss c (by omega)]; omega
    · intro i hi
      simp only [List.mem_cons] at hi
      rcases hi with rfl|rfl|rfl|m <;> first | assumption | exact sub m
  have pos {z : Nat} (hz : z∈H) : z=a ∨ z=b ∨ z=c ∨ 23≤z := by
    have m := cover hz
    simp only [List.mem_cons] at m
    exact m.imp_right (fun h => h.imp_right (fun t => t.imp_right (late z)))
  have end1 : c=17 := by
    obtain ⟨z,hz,r⟩ := blockHole g 17 (by decide)
    have := pos hz; omega
  have end2 : b=11 := by
    obtain ⟨z,hz,r⟩ := blockHole g 11 (by decide)
    have := pos hz; omega
  have end3 : a=5 := by
    obtain ⟨z,hz,r⟩ := blockHole g 5 (by decide)
    have := pos hz; omega
  rcases g 2 (by decide) (by decide) 0 (by decide) with h|h|h|h|h|h <;> have := pos h <;> omega

-- Local copy of the private two-block argument in r04 Density.

/-- In adjacent blocks of six with only one hole each, the distance
    between the holes is at most five: stride two rules out distance six. -/
private theorem gap {H : List Nat} (g : hits H) (t x y : Nat) (room : t+11<30)
    (a : t ≤ x ∧ x<t+6) (b : t+6 ≤ y ∧ y<t+12)
    (only : ∀ z ∈ H, t ≤ z → z<t+12 → z=x ∨ z=y) : y ≤ x+5 := by
  obtain ⟨u,h,lo,hi⟩ := blockHole g (x+1) (by omega)
  have d := only u h (by omega) (by omega)
  have k : y ≤ x+6 := by omega
  by_cases e : y=x+6
  · let z := t+1-((x-t)%2)
    have a0 : t ≤ z ∧ z ≤ t+1 := by unfold z; omega
    have ne : z%2 ≠ x%2 := by unfold z; omega
    have miss {w : Nat} (hw : w ∈ H) (lo : t ≤ w) (hi : w<t+12) (step : w%2=z%2) : False := by
      have := only w hw lo hi
      omega
    rcases g 2 (by decide) (by decide) z (by omega) with m|m|m|m|m|m <;>
      exact False.elim (miss m (by omega) (by omega) (by omega))
  · omega

def missingRows := [4,9,14,19,25,26,27,28]

/-- Upgrade the r04 rigidity conclusion to the exact hole set. -/
theorem locked {H : List Nat} (g : hits H) (sz : H.length≤8) (sub : targets 2 ⊆ H) :
    ∀ i, i ∈ H ↔ i ∈ missingRows := by
  obtain ⟨a,ma,ha⟩ := blockHole g 0 (by decide)
  obtain ⟨b,mb,hb⟩ := blockHole g 6 (by decide)
  obtain ⟨c,mc,hc⟩ := blockHole g 12 (by decide)
  obtain ⟨d,md,hd⟩ := blockHole g 18 (by decide)
  have take : [a,b,c,d,25,26,27,28] ⊆ H := by
    intro i hi
    change i ∈ a::b::c::d::targets 2 at hi
    simp only [List.mem_cons] at hi
    rcases hi with rfl|rfl|rfl|rfl|m <;> first | assumption | exact sub m
  have cover := exact_holes (by simp; omega) take sz
  have pos {z : Nat} (hz : z∈H) :
      z=a ∨ z=b ∨ z=c ∨ z=d ∨ z=25 ∨ z=26 ∨ z=27 ∨ z=28 := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using cover hz
  have ab := gap g 0 a b (by decide) ha hb (by intro z hz lo hi; have := pos hz; omega)
  have bc := gap g 6 b c (by decide) hb hc (by intro z hz lo hi; have := pos hz; omega)
  have cd := gap g 12 c d (by decide) hc hd (by intro z hz lo hi; have := pos hz; omega)
  have last : d=19 := by
    obtain ⟨z,hz,r⟩ := blockHole g 19 (by decide)
    have := pos hz
    have ne : d≠20 := fun eq => (rigid g sz sub).2.1 (eq ▸ md)
    omega
  have e3 : c=14 := by
    rcases g 2 (by decide) (by decide) 12 (by decide) with m|m|m|m|m|m <;> have := pos m <;> omega
  have e2 : b=9 := by
    rcases g 2 (by decide) (by decide) 7 (by decide) with m|m|m|m|m|m <;> have := pos m <;> omega
  have e1 : a=4 := by
    rcases g 2 (by decide) (by decide) 0 (by decide) with m|m|m|m|m|m <;> have := pos m <;> omega
  subst a b c d
  exact fun _ => ⟨fun m => cover m,fun m => take m⟩

theorem lock_pair {s : List Nat} (g : Good s) (fx : Fixed s 2) (pin : Two s)
    (size : 22 ≤ column s 2) :
    131 ∈ s ∧ 141 ∈ s ∧ ∀ i, i ∈ holes s 2 ↔ i ∈ missingRows := by
  have n := Columns.count s g 2
  have sz : (holes s 2).length≤8 := by omega
  have hit := hits_col s g 2
  have use (p : Plan) (ok : Certified p) (t : p.pins ⊆ s) :
      ∃ G ∈ p.groups, G ⊆ holes s 2 := by
    have sc := ok.valid
    simp only [scheme,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq] at sc
    exact omissions g.2.2 fx (fun _ m => m) t (fun a h => (sc a h).1) ok.complete
  have bad (a : 136 ∈ s) (b : 141 ∈ s) : False := by
    obtain ⟨G,mem,sub⟩ := use p131 ok131 (by
      intro x m; change x ∈ [136,141] at m; simp at m; rcases m with rfl|rfl <;> assumption)
    have test : p131.groups.all (fun G => decide (G.length=5 ∧ G.Nodup) &&
        G.all (fun i => decide (23≤i))) = true := by decide
    have w := List.all_eq_true.mp test G mem
    simp only [List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq] at w
    exact five_late hit sz sub w.1.1 w.1.2 w.2
  have ab : 131 ∈ s ∧ 141 ∈ s := by
    rcases pin with h|h|h
    · have sv : openCol s 2 ⊆ s := fun _ m => (List.mem_filter.mp m).1
      have sc : Scenario p141 s (openCol s 2) := by
        refine ⟨g.2.2,fx,?_,sv,List.filter_sublist.nodup g.1,?_,Nat.le_trans (by decide) size⟩
        · intro x m; change x ∈ [131,136] at m; simp at m
          rcases m with rfl|rfl
          · exact h.1
          · exact h.2
        · intro x hx
          have b := g.2.1 _ (sv hx)
          have e := beq_iff_eq.mp (List.mem_filter.mp hx).2
          exact ⟨List.mem_map.mpr ⟨(x-1)/5,List.mem_range.mpr (by omega),by unfold point; omega⟩,b.2⟩
      exact False.elim (no_seed sc ok141 final141)
    · exact h
    · exact False.elim (bad h.1 h.2)
  obtain ⟨G,mem,sub⟩ := use p136 ok136 (by
    intro x m; change x ∈ [131,141] at m; simp at m
    rcases m with rfl|rfl
    · exact ab.1
    · exact ab.2)
  change G ∈ [targets 2] at mem
  rw [List.mem_singleton.mp mem] at sub
  exact ⟨ab.1,ab.2,locked hit sz sub⟩

#print axioms five_late
#print axioms locked
#print axioms lock_pair
end PairCut
