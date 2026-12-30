import P196.Boundaries.V3Junctions.PostRefillContinuation.ReachedPair
import P196.Boundaries.V3Junctions.PostRefillContinuation.Absorption
import P196.Boundaries.V3Junctions.PostRefillContinuation.PhaseOne

/-! Reached canonical pair and absorption with identical full intermediates. -/
namespace V3PostRefillContinuation.Joined
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel V3NineRefill V3MovingRecharge.Ordinary
open V3ComplementBuffer.Transport V3ComplementBuffer.Buffer V3ComplementBuffer.Boundary
open V3SourceConnection.Regroup V3PostRefillContinuation.Core
open V3PostRefillContinuation.LeftPacket V3PostRefillContinuation.OriginalPair
open V3PostRefillContinuation.ReachedPair
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

def packetStem (s : Nat) (P : List Nat) : List Nat :=
  carriedPrefix s P++[9*(1-carriedBit s P),13+carriedBit s P,8]
def target (s a q : Nat) (P : List Nat) : List Nat :=
  correlated (middle (s+6) (nextPrefix s P)) q (PhaseOne.absorbed a)

/-- Three connected original checks, neutral q+2,q+1,q+1,q. The next
actual opposition/RIGHT port are derived; its odd LEFT port remains open. -/
theorem reached_three_edges (s a q : Nat) (P : List Nat)
    (hs : s%6=0) (ha : a≤7) (hP : ∀ z ∈ P, z≤18)
    (hleft : leftPort (s+5)
      (norm 10 (middle (s+4) (postPrefix s P)++buffer (s+5)).reverse 1).2=U (s+6)) :
    mwedgeOK 10 (trimEdge (s+4) 1
      (start (s+4) a (q+1) (postPrefix s P))
      (intermediate (s+4) a (q+1) (postPrefix s P)))=true ∧
    mwedgeOK 10 (trimEdge (s+5) 1
      (intermediate (s+4) a (q+1) (postPrefix s P))
      (finish (s+4) a (q+1) (postPrefix s P)))=true ∧
    mwedgeOK 10 (trimEdge (s+6) 0
      (finish (s+4) a (q+1) (postPrefix s P)) (target s a q P))=true ∧
    lowCarry (s+7) (middle (s+6) (nextPrefix s P))=1 ∧
    lowCarry (s+7) (middle (s+6) (nextPrefix s P)++dual (PhaseOne.absorbed a))+
      highCarry (s+7) (PhaseOne.absorbed a)=1 ∧
    capPort (s+7) (PhaseOne.absorbed a)=V (s+8) := by
  have hpacket := canonical_source_packet s P hs hP
  have hr := reached_pair s a (q+1) P hs ha hP hleft
  have hcore := next_core_data a ha
  have hshape : nextCore a=prefix0 a++[12+tailCarry a] := by
    simp [nextCore,prefix0,List.append_assoc]
  have hS : ∀ z ∈ prefix0 a, z≤18 := by
    intro z hz
    exact hcore.1 z (by rw [hshape];exact List.mem_append_left _ hz)
  have hcar : ∀ z ∈ carriedPrefix s P, z≤18 := by
    unfold carriedPrefix leftOdd
    apply Agent2Exterior.zip_digit_bound
    · intro z hz
      have h := norm_digit_lt 10 (by decide) _ _ z hz
      omega
    · intro z hz
      have h := norm_digit_lt 10 (by decide) _ _ z (List.mem_reverse.mp hz)
      omega
  have hA : ∀ z ∈ packetStem s P, z≤18 := by
    intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · exact hcar z hz
    · have hc := hpacket.1
      simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hz
      omega
  have hword : packetStem s P++[8]=nextPrefix s P := by
    rw [hpacket.2.2]
    simp only [packetStem,List.append_assoc,List.cons_append,List.nil_append]
  have ht0 : (s+6)%6=0 := by omega
  have habs := Absorption.terminal_eight_absorption (s+6) (tailCarry a) q
    (packetStem s P) (prefix0 a) ht0 hcore.2.2.2 hA hS
  have hactual := phase0_forward (s+6) a ht0 ha
  have hcap : Absorption.absorbed (s+6) (tailCarry a) (prefix0 a)=PhaseOne.absorbed a := by
    unfold Absorption.absorbed
    rw [←hshape,hactual.2.2.1,hactual.2.2.2]
    rfl
  have hsource : finish (s+4) a (q+1) (postPrefix s P)=
      Absorption.source (s+6) (tailCarry a) q (packetStem s P) (prefix0 a) := by
    change correlated (nextPrefix s P++buffer (s+4+2)) (q+1) (nextCore a)=_
    rw [←hword,hshape]
    rfl
  have htarget : Absorption.target (s+6) (tailCarry a) q (packetStem s P) (prefix0 a)=
      target s a q P := by
    unfold Absorption.target
    rw [hword,hcap]
    rfl
  refine ⟨hr.1,hr.2.1,?_,?_,?_,?_⟩
  · rw [hsource]
    simpa only [htarget] using habs.2.1
  · simpa only [hword,Nat.add_assoc] using habs.2.2.1
  · simpa only [hword,hcap,Nat.add_assoc] using habs.2.2.2.1
  · simpa only [hcap,Nat.add_assoc] using habs.2.2.2.2

#print axioms reached_three_edges
end V3PostRefillContinuation.Joined
