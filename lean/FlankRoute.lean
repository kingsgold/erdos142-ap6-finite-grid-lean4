import FlankMeter

namespace Flank
open Columns PairCut Tiles
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

def Limit (q : Nat) : Prop := ∀ {l U V : List Nat}, Free l → Frame q l → U ⊆ l → V ⊆ l →
  U.Nodup → V.Nodup → Loc U (sparse q) → Loc V (dense q) → 20≤V.length → U.length≤6

def Finish := ∀ q, Valid q → Limit q

theorem guarded {q : Nat} (hq : Valid q) {tree : Eleven.Cases} {labels : Groups}
    (ok : Eleven.certify (shade q) tree labels=true) (pass : ∀ {l V}, Wide q l V → Avoid l labels) : Limit q := by
  intro l U V f fx su sv du dv lu lv n
  exact Eleven.dispatch ok (pass (wide hq f fx sv dv lv n)) su du lu

#print axioms guarded
end Flank
