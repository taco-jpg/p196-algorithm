import P196.Boundaries.V3Junctions.PostRefillContinuation.Joined
import P196.Boundaries.V3Junctions.PostRefillContinuation.OuterPort
import P196.Boundaries.V3Junctions.PostRefillContinuation.NextTrim

/-! Complete physical phase1/2 continuation from the actual absorbed cap.
The previous prefix and the next tail10 source are the same complete words.
The finite U-source contract supplies the actual odd LEFT port only here. -/
namespace V3PostRefillContinuation.AbsorbedPair
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel V3NineRefill V3RefillSources V3MovingRecharge.Ordinary
open V3ComplementBuffer.Transport V3ComplementBuffer.Buffer V3ComplementBuffer.Boundary
open V3SourceConnection.Regroup V3PostRefillContinuation.Core
open V3PostRefillContinuation.PhaseOne V3PostRefillContinuation.LeftPacket
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

def cap2 (a : Nat) : List Nat := core1 a++actualTail1 a
def capStem2 (a : Nat) : List Nat := core1 a++[8+2*tailCarry a+exit1 a,4]
def prefixStem2 (s : Nat) (P : List Nat) : List Nat :=
  PacketForward.pairPrefix (s+6) (carriedPrefix s P) (carriedBit s P)++
    [PacketForward.pairHead (s+6) (carriedPrefix s P) (carriedBit s P)]
def phase2Word (s a q : Nat) (P : List Nat) : List Nat :=
  correlated (advance (s+6) (nextPrefix s P)) (q+1) (cap2 a)
def phase3Word (s a q : Nat) (P : List Nat) : List Nat :=
  NextTrim.target (s+8) (carriedBit s P) q (prefixStem2 s P) (capStem2 a)

private theorem append_bound (P Q : List Nat)
    (hP : ∀ z ∈ P,z≤18) (hQ : ∀ z ∈ Q,z≤18) : ∀ z ∈ P++Q,z≤18 := by
  intro z hz
  rcases List.mem_append.mp hz with hz | hz
  · exact hP z hz
  · exact hQ z hz
private theorem dual_bound (R : List Nat) : ∀ z ∈ dual R,z≤18 := by
  intro z hz
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hz
  omega
private theorem odd_bound (t d : Nat) (P : List Nat) : ∀ z ∈ leftOdd t P d,z≤18 := by
  apply Agent2Exterior.zip_digit_bound
  · intro z hz
    have h := norm_digit_lt 10 (by decide) P _ z hz
    omega
  · intro z hz
    have h := norm_digit_lt 10 (by decide) P.reverse d z (List.mem_reverse.mp hz)
    omega

-- Reuse the digit-bound argument from published FixedBarrier/Absorption.
-- These private generic bounds are not new mathematical findings.
private theorem forward_bound (a : Nat) (ha : a≤7) : ∀ z ∈ forward0 a,z≤18 := by
  rw [←(phase0_forward 0 a (by decide) ha).2.2.1,even_cap_whole 0 _ (by decide)]
  apply Agent2Exterior.zip_digit_bound
  · intro z hz
    have h := norm_digit_lt 10 (by decide) (nextCore a) _ z hz
    omega
  · intro z hz
    simp only [List.mem_cons,List.mem_reverse] at hz
    rcases hz with rfl | hz
    · omega
    · have h := norm_digit_lt 10 (by decide) (nextCore a).reverse _ z hz
      omega
private theorem absorbed_bound (a : Nat) (ha : a≤7) : ∀ z ∈ absorbed a,z≤18 := by
  apply append_bound _ _ (forward_bound a ha)
  have hw := (next_core_data a ha).2.2.2
  intro z hz
  simp only [actualPort0,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hz
  omega
private theorem core1_bound (a : Nat) : ∀ z ∈ core1 a,z≤18 := by
  unfold core1 low1 high1
  apply Agent2Exterior.zip_digit_bound
  · intro z hz
    have h := norm_digit_lt 10 (by decide) (forward0 a) _ z hz
    omega
  · intro z hz
    have h := norm_digit_lt 10 (by decide) (forward0 a).reverse 0 z (List.mem_reverse.mp hz)
    omega

/-- The original odd splice, with its actual LEFT port and outside
carry explicit, reaches the complete nine-coefficient cap2 source. -/
theorem complete_odd (t a q : Nat) (P : List Nat)
    (ht : t%6=1) (ha : a≤7) (hP : ∀ z ∈ P,z≤18)
    (hmid : lowCarry t P=1)
    (hleft : leftPort t (norm 10 P.reverse 1).2=U (t+1)) :
    mwNextJ 10 (B t) (U t) (correlated P q (absorbed a)) (V t) (C t)=
      U (t+1)++(correlated (leftOdd t P 1) q (cap2 a)++V (t+1)) ∧
    mwedgeOK 10 (trimEdge t 1 (correlated P q (absorbed a))
      (correlated (leftOdd t P 1) q (cap2 a)))=true := by
  have ho : t%2=1 := by omega
  have hR := absorbed_bound a ha
  obtain ⟨_,_,_,_,_,_,hn,hp⟩ := phase1_transport t a ht ha
  have hr : rightCarry t=0 := by simp [rightCarry,ht]
  have hx := norm_carry_le_one 10 (by decide) (absorbed a) (capIn t (absorbed a))
    hR (by unfold capIn;omega)
  have hz : exitLow t (absorbed a)=0 := by
    apply (odd_port_arithmetic t _ 0 ho hx (by decide)).2.mp
    simpa only [capPort,if_pos ho,exitLow] using hp
  have hs := odd_raw_correlated t q P (absorbed a) ho hP hR
    (by simpa only [hr,Nat.sub_zero] using hmid)
  have heq : mwNextJ 10 (B t) (U t) (correlated P q (absorbed a)) (V t) (C t)=
      U (t+1)++(correlated (leftOdd t P 1) q (cap2 a)++V (t+1)) := by
    simpa only [oddPrefix,hz,Nat.sub_zero,hleft,hn,hp,correlated,cap2] using hs
  have hJ := V3MovingRecharge.word_bound (P++dual (absorbed a)) (absorbed a) q
    (append_bound _ _ hP (dual_bound _)) hR
  refine ⟨heq,(trim_edge_iff_junction t 1 _ _ hJ).mpr ?_⟩
  simpa only [rp_succ,rp_zero,List.append_nil] using heq

/-- Two complete following original checks. The original source U tile
discharges the physical odd LEFT port. The next even source is exactly
the reached packet, not a separately chosen prefix. -/
theorem reached_pair (s a q : Nat) (P : List Nat)
    (hs : s%6=0) (ha : a≤7) (hP : ∀ z ∈ P,z≤18) (hU : (U s).IsPrefix P)
    (hmid : lowCarry (s+7) (middle (s+6) (nextPrefix s P))=1) :
    mwedgeOK 10 (trimEdge (s+7) 1 (Joined.target s a (q+1) P)
      (phase2Word s a q P))=true ∧
    mwedgeOK 10 (trimEdge (s+8) 1 (phase2Word s a q P)
      (phase3Word s a q P))=true ∧
    lowCarry (s+9) (NextTrim.newPrefix (s+8) (prefixStem2 s P) (carriedBit s P))=1 := by
  have hleft := OuterPort.reached_odd_left_port s P hs hP hU
  have hmB : ∀ z ∈ middle (s+6) (nextPrefix s P),z≤18 :=
    V3NeutralChannel.Recharge.leftPrefix_bounded _ _ _
  have hodd := complete_odd (s+7) a (q+1) (middle (s+6) (nextPrefix s P))
    (by omega) ha hmB hmid (by simpa only [Nat.add_assoc] using hleft)
  have hcap : capStem2 a++[10]=cap2 a := by
    simp only [capStem2,cap2,actualTail1,List.append_assoc,List.cons_append,List.nil_append]
  have hb := phase1_transport (s+7) a (by omega) ha
  have hw := (next_core_data a ha).2.2.2
  have hS : ∀ z ∈ capStem2 a,z≤18 := by
    apply append_bound _ _ (core1_bound a)
    intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    have hc := hb.1
    omega
  have hp := canonical_source_packet s P hs hP
  have hcar : ∀ z ∈ carriedPrefix s P,z≤18 := odd_bound _ _ _
  have hphead := (PacketForward.packet_pair_shape (s+6) (carriedBit s P)
    (carriedPrefix s P) (by omega) hp.1 hcar).2
  have hPB : ∀ z ∈ prefixStem2 s P,z≤18 := by
    apply append_bound _ _ (odd_bound _ _ _)
    intro z hz
    simp only [List.mem_singleton] at hz
    omega
  have hpref : NextTrim.oldPrefix (prefixStem2 s P) (carriedBit s P)=
      advance (s+6) (nextPrefix s P) := by
    rw [PacketForward.reached_packet_pair s P hs hP]
    simp only [NextTrim.oldPrefix,prefixStem2,List.append_assoc,List.cons_append,List.nil_append]
  have hsource : NextTrim.source (s+8) (carriedBit s P) q (prefixStem2 s P) (capStem2 a)=
      phase2Word s a q P := by
    unfold NextTrim.source phase2Word
    rw [hpref,hcap]
    rfl
  have heven := NextTrim.actual_unit_edge (s+8) (carriedBit s P) q
    (prefixStem2 s P) (capStem2 a) (by omega) hp.1 hPB hS
  refine ⟨?_,?_,?_⟩
  · simpa only [Joined.target,phase2Word,advance,Nat.add_assoc] using hodd.2
  · simpa only [hsource,phase3Word] using heven.2.1
  · simpa only [Nat.add_assoc,Nat.reduceAdd] using heven.2.2

#print axioms complete_odd
#print axioms reached_pair
end V3PostRefillContinuation.AbsorbedPair
