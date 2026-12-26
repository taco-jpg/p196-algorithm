import P196.Boundaries.V3Junctions.RefillSupply.Supply
import P196.Boundaries.V3Junctions.RefillCompatibility.PostCarry

/-! The exact moving-cut supply relation for either actual buffered
refill output. The source form discharges the middle carry and all
outside-prefix bounds; no independent inlet is selected. -/
namespace V3RefillSupply.Reached
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel V3NineRefill
open V3ComplementBuffer.Transport V3ComplementBuffer.Buffer V3ComplementBuffer.Boundary
open V3RefillFibre.BufferedPair V3SourceConnection.WeakRefill
open V3SourceConnection.Regroup V3RefillCompatibility.PostRefill
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

/-- Every reached complete-buffer or one-cell-refill output obeys the
same exact two-cut supply law. The earlier finite prefix Q is arbitrary.
Only the two subsequent complete original splices and their physical
neutral/prefix ledgers are assumed. -/
theorem reached_pair_supply
    (s a n q1 q2 j0 p0 j1 p1 : Nat) (Q P P1 P2 R1 R2 : List Nat)
    (hs : s%6=0) (ha : a≤7)
    (hsource : P=returnedPrefix s Q ∨ P=leftOdd (s+1) (weakMiddle s Q) 1)
    (hq1 : q1=n+2*j0) (hq2 : q2=q1+2*j1)
    (hlen1 : P1.length+3=(P++buffer (s+2)).length+1+3*p0)
    (hlen2 : P2.length+3=P1.length+3*p1)
    (hstep0 : mwNextJ 10 (B (s+2)) (U (s+2))
      (correlated (P++buffer (s+2)) (n+1) (returned a)) (V (s+2)) (C (s+2))=
      U (s+3) ++ (correlated P1 q1 R1++rp (V (s+3)) p0))
    (hstep1 : mwNextJ 10 (B (s+3)) (U (s+3))
      (correlated P1 q1 R1) (V (s+3)) (C (s+3))=
      U (s+4) ++ (correlated P2 q2 R2++rp (V (s+4)) p1)) :
    j0=0 ∧ q1=n ∧ q2=n+2*j1 ∧ p0≤1 ∧
      j1≤1 ∧ (j1=1 → a=2) ∧ p0+p1≤2 ∧
      P1=middle (s+2) P++rp (buffer (s+3)) p0 ∧
      R2=(second a).drop j1++rp (V (s+4)) (2-p0-p1) ∧
      P2++rp (buffer (s+4)) (2-p0-p1)=advance (s+2) P++buffer (s+4) := by
  have hodd (t d : Nat) (R : List Nat) : ∀ z ∈ leftOdd t R d, z≤18 := by
    apply Agent2Exterior.zip_digit_bound
    · intro z hz
      have h := norm_digit_lt 10 (by decide) R (mwcU 10 (B t) (U t)) z hz
      omega
    · intro z hz
      have h := norm_digit_lt 10 (by decide) R.reverse d z (List.mem_reverse.mp hz)
      omega
  have hP : ∀ z ∈ P, z≤18 := by
    rcases hsource with hfull | hweak
    · rw [hfull]
      exact hodd _ _ _
    · rw [hweak]
      exact hodd _ _ _
  have hmid : lowCarry (s+3) (middle (s+2) P)=1 := by
    rcases hsource with hfull | hweak
    · rw [hfull]
      exact V3RefillCompatibility.PostCarry.refill_output_forces_middle s Q hs
    · rw [hweak]
      exact V3RefillCompatibility.PostCarry.weak_refill_output_forces_middle s Q hs
  have hh := V3RefillSupply.Supply.original_pair_supply
    (s+2) a n q1 q2 j0 p0 j1 p1 P P1 P2 R1 R2 (by omega) ha hP
    (by simpa only [Nat.add_assoc] using hmid) hq1 hq2 hlen1 hlen2
    (by simpa only [Nat.add_assoc] using hstep0)
    (by simpa only [Nat.add_assoc] using hstep1)
  simpa only [Nat.add_assoc] using hh

#print axioms reached_pair_supply
end V3RefillSupply.Reached
