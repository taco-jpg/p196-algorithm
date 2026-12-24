import P196.V3LateRefill.LeftPacket
import P196.V3LateRefill.RightRefund
import P196.V3SourceConnection.Regroup

/-! Complete original phase-nine refund with its actual LEFT-port premise.
The leading neutral coefficient is counted twice, once in each opposed
cap. The cap contributes one RIGHT tile and its actual port a second one.
No later physical edge or returning cycle is assumed or asserted. -/
namespace V3LateRefill.OriginalRefund
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel V3MovingRecharge.Ordinary
open V3ComplementBuffer.Transport V3ComplementBuffer.Buffer
open V3SourceConnection.Regroup
open V3LateRefill.RightRefund
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def outside (t c : Nat) (K : List Nat) : List Nat :=
  LeftPacket.nextPrefix t K c 1 ++ buffer (t+1)

def refunded (t c q : Nat) (K : List Nat) : List Nat :=
  correlated (outside t c K) (q+2) refundCap

private theorem append_bound (P Q : List Nat)
    (hP : ∀ z ∈ P,z≤18) (hQ : ∀ z ∈ Q,z≤18) :
    ∀ z ∈ P++Q,z≤18 := by
  intro z hz
  rcases List.mem_append.mp hz with hz | hz
  · exact hP z hz
  · exact hQ z hz

private theorem dual_bound (R : List Nat) : ∀ z ∈ dual R,z≤18 := by
  intro z hz
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hz
  omega

private theorem source_bounded (c q : Nat) (K : List Nat)
    (hc : c≤1) (hK : ∀ z ∈ K,z≤18) :
    ∀ z ∈ LeftPacket.source c q K sourceCap,z≤18 := by
  exact V3MovingRecharge.word_bound
    (LeftPacket.partialPrefix K c++dual sourceCap) sourceCap q
    (append_bound _ _ (LeftPacket.partial_bounded K c hc hK) (dual_bound _))
    RightRefund.bounds.1

/-- Literal whole-word equality. Removing the leading RIGHT nine adds
two central nines, while peeling its trailing V tile places the full
complementary tile in the outside prefix. The genuine port is separate. -/
theorem unit_target_regroup (t c q : Nat) (K : List Nat)
    (ht : t%6=3) :
    LeftPacket.target t c q K sourceCap =
      refunded t c q K ++ V (t+1) := by
  have hr := (actual_refund t ht).2.2.1
  change correlated (LeftPacket.nextPrefix t K c 1) q
    (capNext t sourceCap) = refunded t c q K ++ V (t+1)
  rw [hr]
  have h := neutral_tile_regroup (LeftPacket.nextPrefix t K c 1)
    refundCap (V (t+1)) q 1 1
  simpa only [refunded,outside,buffer,Nat.mul_one,rp_succ,rp_zero,
    List.append_nil,List.replicate_succ,List.replicate_zero] using h

/-- The exact original MovingWall edge trims two RIGHT tiles and refunds
two central neutral coefficients. The LEFT condition is the actual reverse
exit of the same finite prefix K; it is not a freely assigned carry. -/
theorem complete_refund (t c q : Nat) (K : List Nat)
    (ht : t%6=3) (hc : c≤1) (hK : ∀ z ∈ K,z≤18)
    (hleft : (norm 10 K.reverse 1).2=P8UniversalPump.highCarry (phase t)) :
    mwNextJ 10 (B t) (U t) (LeftPacket.source c q K sourceCap) (V t) (C t) =
      U (t+1) ++ (refunded t c q K ++ rp (V (t+1)) 2) ∧
    mwedgeOK 10 (trimEdge t 2 (LeftPacket.source c q K sourceCap)
      (refunded t c q K))=true := by
  have hright := actual_refund t ht
  have h := LeftPacket.complete_unit_edge t c q K sourceCap ht hc hK
    RightRefund.bounds.1 hright.2.2.2 hleft
  have hs : mwNextJ 10 (B t) (U t)
      (LeftPacket.source c q K sourceCap) (V t) (C t) =
      U (t+1) ++ (refunded t c q K ++ rp (V (t+1)) 2) := by
    rw [h.1,unit_target_regroup t c q K ht]
    simp only [rp_succ,rp_zero,List.append_nil,List.append_assoc]
  exact ⟨hs,(trim_edge_iff_junction t 2 _ _
    (source_bounded c q K hc hK)).mpr hs⟩

/-- The completed refund is an ordinary decimal reverse-and-add step.
For actual source counters at least two, the outer count is unchanged
and the inner count becomes k+pC(t). The source integer is nonpalindromic.
This one-edge statement does not supply an all-time invariant or cycle. -/
theorem ordinary_refund (t c q a k : Nat) (K : List Nat)
    (ht : t%6=3) (hc : c≤1) (hK : ∀ z ∈ K,z≤18)
    (hleft : (norm 10 K.reverse 1).2=P8UniversalPump.highCarry (phase t))
    (ha : 2≤a) (hk : 2≤k) :
    ¬ IsPal 10 (val 10 (mwtm (B t) (U t)
      (LeftPacket.source c q K sourceCap) (V t) (C t) a k)) ∧
    step 10 (val 10 (mwtm (B t) (U t)
      (LeftPacket.source c q K sourceCap) (V t) (C t) a k)) =
      val 10 (mwtm (B (t+1)) (U (t+1)) (refunded t c q K)
        (V (t+1)) (C (t+1)) a (k+pC t)) := by
  have h := mwedge_step (complete_refund t c q K ht hc hK hleft).2 a k ha hk
  have aa : a+1+1-2=a := by omega
  have kk : k+2+pC t-2=k+pC t := by omega
  simpa only [trimEdge,edge,aa,kk] using h

#print axioms unit_target_regroup
#print axioms complete_refund
#print axioms ordinary_refund
end V3LateRefill.OriginalRefund
