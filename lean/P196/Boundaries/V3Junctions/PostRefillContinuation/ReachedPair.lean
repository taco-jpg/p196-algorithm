import P196.Boundaries.V3Junctions.PostRefillContinuation.OriginalPair

/-! Reach the actual nextCore from the charged fourteen-pair source, then
transfer the original pair to ordinary decimal steps with explicit counters.
No phase-six residue is substituted for the complete centre phase. -/
namespace V3PostRefillContinuation.ReachedPair
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel V3NineRefill V3MovingRecharge.Ordinary
open V3ComplementBuffer.Transport V3ComplementBuffer.Buffer V3ComplementBuffer.Boundary
open V3RefillFibre.BufferedPair V3SourceConnection.Regroup
open V3PostRefillContinuation.Core V3PostRefillContinuation.LeftPacket
open V3PostRefillContinuation.OriginalPair
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

def postPrefix (s : Nat) (P : List Nat) : List Nat :=
  advance (s+2) (returnedPrefix s (P++[14,14]))

private theorem post_bounded (s : Nat) (P : List Nat) :
    ∀ z ∈ postPrefix s P, z≤18 := by
  unfold postPrefix advance leftOdd
  apply Agent2Exterior.zip_digit_bound
  · intro z hz
    have h := norm_digit_lt 10 (by decide) _ _ z hz
    omega
  · intro z hz
    have h := norm_digit_lt 10 (by decide) _ _ z (List.mem_reverse.mp hz)
    omega

/-- The actual reached prefix discharges full-buffer restoration. Both
original checks use the same complete intermediate word. The final source
has the linked packet, with its computed carry and a real full buffer. -/
theorem reached_pair (s a q : Nat) (P : List Nat)
    (hs : s%6=0) (ha : a≤7) (hP : ∀ z ∈ P, z≤18)
    (hleft : leftPort (s+5)
      (norm 10 (middle (s+4) (postPrefix s P)++buffer (s+5)).reverse 1).2=U (s+6)) :
    mwedgeOK 10 (trimEdge (s+4) 1
      (start (s+4) a q (postPrefix s P))
      (intermediate (s+4) a q (postPrefix s P)))=true ∧
    mwedgeOK 10 (trimEdge (s+5) 1
      (intermediate (s+4) a q (postPrefix s P))
      (finish (s+4) a q (postPrefix s P)))=true ∧
    finish (s+4) a q (postPrefix s P)=
      correlated ((carriedPrefix s P++[9*(1-carriedBit s P),13+carriedBit s P,8,8])++
        buffer (s+6)) q (nextCore a) := by
  have hp := canonical_source_packet s P hs hP
  have hm : lowCarry (s+4+1) (middle (s+4) (postPrefix s P))=1 := by
    simpa only [postPrefix,Nat.add_assoc] using hp.2.1
  have he := accepted_pair (s+4) a q (postPrefix s P) (by omega) ha
    (post_bounded s P) hm (by simpa only [Nat.add_assoc] using hleft)
  refine ⟨he.1,?_,?_⟩
  · simpa only [Nat.add_assoc] using he.2
  · change correlated (nextPrefix s P++buffer (s+4+2)) q (nextCore a)=_
    rw [hp.2.2]

/-- Ordinary soundness for the two genuine original edges. Both literal
inner-counter equations are retained, including the actual pC values.
Neutral count drops q+1 to q; no return or sustainable reserve is inferred. -/
theorem ordinary_pair (t a q outer k k1 k2 : Nat) (P : List Nat)
    (ht : t%6=4) (ha : a≤7) (hP : ∀ z ∈ P, z≤18)
    (hmid : lowCarry (t+1) (middle t P)=1)
    (hleft : leftPort (t+1)
      (norm 10 (middle t P++buffer (t+1)).reverse 1).2=U (t+2))
    (hout : 2≤outer) (hk : 2≤k) (hk1 : 2≤k1)
    (hcounter0 : k1+2=k+1+pC t)
    (hcounter1 : k2+2=k1+1+pC (t+1)) :
    ¬ IsPal 10 (val 10 (mwtm (B t) (U t) (start t a q P) (V t) (C t) outer k)) ∧
    ¬ IsPal 10 (val 10 (mwtm (B (t+1)) (U (t+1))
      (intermediate t a q P) (V (t+1)) (C (t+1)) outer k1)) ∧
    step 10 (step 10 (val 10 (mwtm (B t) (U t) (start t a q P) (V t) (C t) outer k)))=
      val 10 (mwtm (B (t+2)) (U (t+2)) (finish t a q P) (V (t+2)) (C (t+2)) outer k2) := by
  have hs := accepted_pair t a q P ht ha hP hmid hleft
  have h0 := mwedge_step hs.1 outer k hout hk
  have h1 := mwedge_step hs.2 outer k1 hout hk1
  have ho : outer+1+1-2=outer := by omega
  have hcount0 : k+(1+pC t)-2=k1 := by omega
  have hcount1 : k1+(1+pC (t+1))-2=k2 := by omega
  simp only [trimEdge,edge,ho,Nat.add_assoc] at h0 h1
  rw [hcount0] at h0
  rw [hcount1] at h1
  refine ⟨h0.1,h1.1,?_⟩
  rw [h0.2,h1.2]

#print axioms reached_pair
#print axioms ordinary_pair
end V3PostRefillContinuation.ReachedPair
