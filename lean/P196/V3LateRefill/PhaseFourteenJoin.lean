import P196.V3LateRefill.CounterLedger
import P196.V3LateRefill.PacketFourteen
import P196.V3LateRefill.SuffixSupply

/-! The linked phase14 absorption is attached to the actual preceding
ten-edge source trajectory. The two extra assumptions describe the
original carried bit and actual computed remainder; an explicit original
source satisfies both. All ordinary counters are retained. -/
namespace V3LateRefill.PhaseFourteenJoin
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel V3MovingRecharge.Ordinary
open V3ComplementBuffer.Transport V3ComplementBuffer.Buffer V3ComplementBuffer.Boundary
open V3PostRefillContinuation.LeftPacket
open V3SourceConnection.Regroup
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem prefix_match (s : Nat) (P : List Nat) (hbit : carriedBit s P=1) :
    Continuation.thirdPrefix (s+10) (SourceContinuation.base s P)=
      PacketFourteen.outside14 (s+9) (AfterRefundPort.remainder s P) := by
  simp only [Continuation.thirdPrefix,Continuation.secondPrefix,Continuation.firstPrefix,
    advance,←SourceContinuation.afterNine_shape,AfterRefundPort.afterNine,hbit,
    PacketFourteen.outside14,PacketFourteen.outside13,PacketFourteen.outside12,
    PacketFourteen.outside11,Nat.add_assoc,Nat.reduceAdd]

theorem source_match (s q : Nat) (P : List Nat) (hbit : carriedBit s P=1) :
    SourceContinuation.junction s (q+1) P 10=
      PacketFourteen.source (s+9) q (AfterRefundPort.remainder s P) := by
  change correlated (Continuation.thirdPrefix (s+10) (SourceContinuation.base s P))
    (q+1) RightRun.cap14=
      correlated (PacketFourteen.outside14 (s+9) (AfterRefundPort.remainder s P))
        (q+1) RightRun.cap14
  exact congrArg (fun L => correlated L (q+1) RightRun.cap14) (prefix_match s P hbit)

def target (s q : Nat) (P : List Nat) : List Nat :=
  correlated (PacketFourteen.finalStem (s+9) (AfterRefundPort.remainder s P))
    q (RightRun.core14++RightRun.port14)

theorem target_match (s q : Nat) (P : List Nat) (hs : s%6=0) :
    PacketFourteen.target (s+9) q (AfterRefundPort.remainder s P)=target s q P := by
  have hd := RightRun.phase2_data (s+14) (by omega)
  have hn : capNext ((s+9)+5) PacketFourteen.cap14=RightRun.core14 := by
    simpa only [RightRun.cap14,PacketFourteen.cap14,PacketFourteen.capStem14,
      Nat.add_assoc,Nat.reduceAdd] using hd.2.2.1
  simp only [PacketFourteen.target,hn,target,PacketFourteen.port14,RightRun.port14]

/-- Only the actual original-source remainder supplies the suffix carries.
The exact RIGHT map discharges the final cap premise. -/
theorem reached_absorption (s q : Nat) (P : List Nat)
    (hs : s%6=0) (hbit : carriedBit s P=1)
    (hc : PacketFourteen.LinkedCarries (s+9) (AfterRefundPort.remainder s P)) :
    mwNextJ 10 (B (s+14)) (U (s+14)) (SourceContinuation.junction s (q+1) P 10)
      (V (s+14)) (C (s+14))=U (s+15)++target s q P ∧
    mwedgeOK 10 (trimEdge (s+14) 0 (SourceContinuation.junction s (q+1) P 10)
      (target s q P))=true := by
  have hK : ∀ z ∈ AfterRefundPort.remainder s P,z≤18 :=
    Recharge.leftPrefix_bounded _ _ _
  have hd := RightRun.phase2_data (s+14) (by omega)
  have hp : capPort ((s+9)+5) PacketFourteen.cap14=PacketFourteen.port14 := by
    simpa only [RightRun.cap14,PacketFourteen.cap14,PacketFourteen.capStem14,
      RightRun.port14,PacketFourteen.port14,Nat.add_assoc,Nat.reduceAdd] using hd.2.2.2.1
  have h := PacketFourteen.complete_absorption (s+9) q (AfterRefundPort.remainder s P)
    (by omega) hK hc hp
  simpa only [source_match s q P hbit,target_match s q P hs,
    Nat.add_assoc,Nat.reduceAdd] using h

def junction (s q : Nat) (P : List Nat) (i : Nat) : List Nat :=
  if i<11 then SourceContinuation.junction s (q+1) P i else target s q P

def trim (i : Nat) : Nat := if i<10 then SourceContinuation.trim i else 0

/-- Eleven linked original checks, ending at the complete actual
phase14 absorption. No arbitrary carry bit is introduced by this join. -/
theorem eleven_original_edges (s q : Nat) (P : List Nat)
    (hs : s%6=0) (hP : ∀ z ∈ P,z≤18) (hU : (U s).IsPrefix P)
    (hbit : carriedBit s P=1)
    (hc : PacketFourteen.LinkedCarries (s+9) (AfterRefundPort.remainder s P)) :
    ∀ i : Fin 11, mwedgeOK 10 (trimEdge (s+4+i.val) (trim i.val)
      (junction s q P i.val) (junction s q P (i.val+1)))=true := by
  intro i
  by_cases hi : i.val<10
  · have h := SourceContinuation.ten_original_edges s (q+1) P hs hP hU ⟨i.val,hi⟩
    have h0 : i.val<11 := by omega
    have h1 : i.val+1<11 := by omega
    simpa only [junction,if_pos h0,if_pos h1,trim,if_pos hi] using h
  · have h10 : i.val=10 := by omega
    have h := (reached_absorption s q P hs hbit hc).2
    simpa [h10,junction,trim,Nat.add_assoc] using h

/-- A suffix of the actual computed remainder discharges all linked
carries; the earlier remainder is recovered from that same whole word. -/
theorem supplied_eleven_edges (s q x : Nat) (P A : List Nat)
    (hs : s%6=0) (hP : ∀ z ∈ P,z≤18) (hU : (U s).IsPrefix P)
    (hbit : carriedBit s P=1) (hx0 : 10≤x) (hx1 : x≤18)
    (hshape : AfterRefundPort.remainder s P=A++[x,9,9]) :
    ∀ i : Fin 11, mwedgeOK 10 (trimEdge (s+4+i.val) (trim i.val)
      (junction s q P i.val) (junction s q P (i.val+1)))=true := by
  have hA : ∀ z ∈ A,z≤18 := by
    intro z hz
    have hK : ∀ z ∈ AfterRefundPort.remainder s P,z≤18 :=
      Recharge.leftPrefix_bounded _ _ _
    apply hK z
    rw [hshape]
    exact List.mem_append_left _ hz
  have hc := SuffixSupply.three_symbol_supply (s+9) x A hA hx0 hx1
  rw [←hshape] at hc
  exact eleven_original_edges s q P hs hP hU hbit hc

def counter (s n i : Nat) : Nat :=
  if i<11 then CounterLedger.counter s n i else n+2

theorem counter_endpoints (s n : Nat) :
    counter s n 0=n+3 ∧ counter s n 11=n+2 := by
  simp [counter,(CounterLedger.counter_endpoints s n).1]

private theorem phase14_centre (s : Nat) (hs : s%6=0) : pC (s+14)=1 := by
  have hf : ∀ r : Fin 24, r.val%6=0 → pC (r.val+14)=1 := by decide +kernel
  have h := hf ⟨s%24,Nat.mod_lt _ (by decide)⟩
    (by change (s%24)%6=0; omega)
  exact (background_reduce s 14).2.2.2.2.2.trans h

theorem counter_step (s n i : Nat) (hs : s%6=0) (hi : i<11) :
    counter s n (i+1)+2=counter s n i+trim i+pC (s+4+i) := by
  by_cases hi10 : i<10
  · have h := CounterLedger.counter_step s n i hs hi10
    have h0 : i<11 := by omega
    have h1 : i+1<11 := by omega
    simpa only [counter,if_pos h0,if_pos h1,trim,if_pos hi10] using h
  · have h10 : i=10 := by omega
    have hk := (CounterLedger.counter_endpoints s n).2
    simpa only [h10,counter,trim,Nat.reduceAdd,
      if_neg (by decide : ¬11<11),if_pos (by decide : 10<11),
      if_neg (by decide : ¬10<10),hk,Nat.add_assoc,phase14_centre s hs]
      using (show n+2+2=n+3+0+1 by omega)

theorem source_guards (s n i : Nat) : 2≤counter s n i := by
  unfold counter
  split
  · exact CounterLedger.source_guards s n i
  · omega

def value (s q outer n : Nat) (P : List Nat) (i : Nat) : Nat :=
  val 10 (mwtm (B (s+4+i)) (U (s+4+i)) (junction s q P i)
    (V (s+4+i)) (C (s+4+i)) outer (counter s n i))

theorem ordinary_eleven_steps (s q outer n : Nat) (P : List Nat)
    (hs : s%6=0) (hP : ∀ z ∈ P,z≤18) (hU : (U s).IsPrefix P)
    (hbit : carriedBit s P=1)
    (hc : PacketFourteen.LinkedCarries (s+9) (AfterRefundPort.remainder s P))
    (hout : 2≤outer) :
    ∀ i : Fin 11, ¬IsPal 10 (value s q outer n P i.val) ∧
      step 10 (value s q outer n P i.val)=value s q outer n P (i.val+1) := by
  intro i
  have he := eleven_original_edges s q P hs hP hU hbit hc i
  have h := mwedge_step he outer (counter s n i.val) hout (source_guards s n i.val)
  have ho : outer+1+1-2=outer := by omega
  have hk : counter s n i.val+(trim i.val+pC (s+4+i.val))-2=
      counter s n (i.val+1) := by
    have hq := counter_step s n i.val hs i.isLt
    omega
  simp only [trimEdge,edge,ho,Nat.add_assoc] at h
  simp only [Nat.add_assoc] at hk
  rw [hk] at h
  simpa only [value,Nat.add_assoc] using h

/-- The initial inner count n+3 pays every original guard and ends at
n+2 after the new absorption. The neutral source is q+4 and target q. -/
theorem ordinary_eleven_block (s q outer n : Nat) (P : List Nat)
    (hs : s%6=0) (hP : ∀ z ∈ P,z≤18) (hU : (U s).IsPrefix P)
    (hbit : carriedBit s P=1)
    (hc : PacketFourteen.LinkedCarries (s+9) (AfterRefundPort.remainder s P))
    (hout : 2≤outer) :
    (∀ i : Fin 11, ¬IsPal 10 (value s q outer n P i.val)) ∧
    step 10 (step 10 (step 10 (step 10 (step 10 (step 10 (step 10 (step 10
      (step 10 (step 10 (step 10 (value s q outer n P 0)))))))))))=
        value s q outer n P 11 := by
  have h := ordinary_eleven_steps s q outer n P hs hP hU hbit hc hout
  refine ⟨fun i => (h i).1,?_⟩
  rw [(h ⟨0,by decide⟩).2,(h ⟨1,by decide⟩).2,(h ⟨2,by decide⟩).2,
    (h ⟨3,by decide⟩).2,(h ⟨4,by decide⟩).2,(h ⟨5,by decide⟩).2,
    (h ⟨6,by decide⟩).2,(h ⟨7,by decide⟩).2,(h ⟨8,by decide⟩).2,
    (h ⟨9,by decide⟩).2,(h ⟨10,by decide⟩).2]

/-- This original source supplies both extra actual-source conditions.
The finite witness is not an all-time or returning-source certificate. -/
theorem witness_eleven_edges (q : Nat) :
    ∀ i : Fin 11, mwedgeOK 10 (trimEdge (4+i.val) (trim i.val)
      (junction 0 q PacketFourteen.witnessPrefix i.val)
      (junction 0 q PacketFourteen.witnessPrefix (i.val+1)))=true := by
  have h := PacketFourteen.attained_linked_carries
  simpa only [Nat.zero_add] using
    eleven_original_edges 0 q PacketFourteen.witnessPrefix (by decide)
      h.1 h.2.1 h.2.2.1 h.2.2.2

theorem witness_ordinary_steps (q outer n : Nat) (hout : 2≤outer) :
    ∀ i : Fin 11, ¬IsPal 10 (value 0 q outer n PacketFourteen.witnessPrefix i.val) ∧
      step 10 (value 0 q outer n PacketFourteen.witnessPrefix i.val)=
        value 0 q outer n PacketFourteen.witnessPrefix (i.val+1) := by
  have h := PacketFourteen.attained_linked_carries
  exact ordinary_eleven_steps 0 q outer n PacketFourteen.witnessPrefix (by decide)
    h.1 h.2.1 h.2.2.1 h.2.2.2 hout

#print axioms prefix_match
#print axioms source_match
#print axioms target_match
#print axioms reached_absorption
#print axioms eleven_original_edges
#print axioms supplied_eleven_edges
#print axioms counter_endpoints
#print axioms counter_step
#print axioms ordinary_eleven_steps
#print axioms ordinary_eleven_block
#print axioms witness_eleven_edges
#print axioms witness_ordinary_steps
end V3LateRefill.PhaseFourteenJoin
