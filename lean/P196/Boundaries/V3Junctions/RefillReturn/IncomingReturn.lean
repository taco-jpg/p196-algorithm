import P196.Boundaries.V3Junctions.RefillReturn.Original

/-! The actual incoming family contains a literal U tile. Thus even an
arbitrary outer cut cannot evade the original terminal13 source obstruction.
This is a return exclusion for this exact family, not for the full gauge fibre. -/
namespace V3RefillReturn
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel V3RefillSources V3MovingRecharge.Ordinary
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem no_incoming_return_any_cuts (t r q x leftCut rightCut : Nat)
    (J P : List Nat) (ht : t%6=4) (hJ : ∀ v ∈ J, v≤18) :
    mwNextJ 10 (B t) (U t) J (V t) (C t) ≠
      rp (U (t+1)) leftCut ++
        (word ((U (t+1)++P)++[x]) (q+1) (refillPredecessor r) ++
          rp (V (t+1)) rightCut) := by
  intro h
  have hcomm : rp (U (t+1)) leftCut ++ U (t+1) =
      U (t+1) ++ rp (U (t+1)) leftCut := by
    rw [← rp_succ',rp_succ]
  apply no_original_terminal13_return t r rightCut J
    (rp (U (t+1)) leftCut ++ (P ++ ([x] ++ List.replicate (q+1) 9))) ht hJ
  have hh :
      rp (U (t+1)) leftCut ++
        (word ((U (t+1)++P)++[x]) (q+1) (refillPredecessor r) ++
          rp (V (t+1)) rightCut) =
      U (t+1) ++
        ((rp (U (t+1)) leftCut ++ (P ++ ([x] ++ List.replicate (q+1) 9))) ++
          (refillPredecessor r ++ rp (V (t+1)) rightCut)) := by
    calc
      _ = (rp (U (t+1)) leftCut ++ U (t+1)) ++
          (P ++ ([x] ++ (List.replicate (q+1) 9 ++
            (refillPredecessor r ++ rp (V (t+1)) rightCut)))) := by
          simp only [word,List.append_assoc]
      _ = _ := by rw [hcomm]; simp only [List.append_assoc]
  exact h.trans hh

#print axioms no_incoming_return_any_cuts
end V3RefillReturn
