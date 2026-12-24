import P196.V3LateRefill.OriginalTerminal15
import P196.V3LateRefill.TerminalRoute

/-! Every attained original linked/carry-one source has the phase18
correlated absorption obstruction. The exact three outside operators
are retained. No intervening odd LEFT port is assumed implicitly, and
no obstruction to arbitrary ordinary continuation is asserted. -/
namespace V3LateRefill.OriginalBarrier
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel V3ComplementBuffer.Transport
open V3SourceConnection.Regroup V3PostRefillContinuation.LeftPacket
open V3LateRefill.AfterRefundPort V3LateRefill.PacketFourteen
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- The exact later outside operator of every attained original linked
source has terminal coefficient between1 and4. -/
theorem original_linked_range (s : Nat) (P : List Nat)
    (hs : s%6=0) (hP : ∀ z ∈ P,z≤18) (hU : (U s).IsPrefix P)
    (hbit : carriedBit s P=1)
    (hc : LinkedCarries (s+9) (remainder s P)) :
    ∃ M : List Nat,∃ x : Nat,1≤x ∧ x≤4 ∧
      TerminalRoute.afterThree (s+15) (finalStem (s+9) (remainder s P))=M++[x] ∧
      ∀ z ∈ M,z≤18 := by
  obtain ⟨Q,hQ⟩ := OriginalTerminal15.original_U_terminal_fifteen s P hs hP hU hbit hc
  have hQb : ∀ z ∈ Q,z≤18 := by
    intro z hz
    have hb : ∀ z ∈ finalStem (s+9) (remainder s P),z≤18 :=
      Recharge.leftPrefix_bounded _ _ _
    rw [hQ] at hb
    exact hb z (List.mem_append_left _ hz)
  rw [hQ]
  exact TerminalRoute.terminal_fifteen_range (s+15) Q hQb

/-- No original linked/carry-one source admits the complete phase18
zero-trim equation into the canonical absorbed correlated target.
This ranges over every replacement outside prefix and neutral stock. -/
theorem original_linked_phase18_barrier (s q : Nat) (P Q : List Nat)
    (hs : s%6=0) (hP : ∀ z ∈ P,z≤18) (hU : (U s).IsPrefix P)
    (hbit : carriedBit s P=1)
    (hc : LinkedCarries (s+9) (remainder s P)) :
    mwNextJ 10 (B (s+18)) (U (s+18))
      (correlated
        (TerminalRoute.afterThree (s+15) (finalStem (s+9) (remainder s P)))
        (q+1) EighteenBarrier.sourceCap) (V (s+18)) (C (s+18)) ≠
      U (s+19)++correlated Q q
        (capNext (s+18) EighteenBarrier.sourceCap++
          capPort (s+18) EighteenBarrier.sourceCap) := by
  obtain ⟨M,x,hx0,hx1,hM,hMb⟩ := original_linked_range s P hs hP hU hbit hc
  rw [hM]
  simpa only [Nat.add_assoc,Nat.reduceAdd] using
    EighteenBarrier.no_original_zero_trim_equation (s+18) q x M Q
      (by omega) hMb hx0 hx1

#print axioms original_linked_range
#print axioms original_linked_phase18_barrier
end V3LateRefill.OriginalBarrier
