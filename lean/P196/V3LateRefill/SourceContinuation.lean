import P196.V3LateRefill.SourceRefund
import P196.V3LateRefill.Continuation
import P196.V3LateRefill.LaterPort

/-! Ten consecutive original checks on the same parameter-four source.
The original finite U-source premise supplies all later odd LEFT ports.
The exact inner counter returns after this block, while neutral stock and
outside-prefix reserve are not claimed to return. -/
namespace V3LateRefill.SourceContinuation
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel V3MovingRecharge.Ordinary
open V3ComplementBuffer.Transport V3ComplementBuffer.Buffer V3ComplementBuffer.Boundary
open V3PostRefillContinuation.LeftPacket
open V3SourceConnection.Regroup
open V3LateRefill.RightRefund
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def base (s : Nat) (P : List Nat) : List Nat :=
  leftOdd (s+9) (AfterRefundPort.remainder s P) 1++
    [1+4*carriedBit s P+lowCarry (s+9) (AfterRefundPort.remainder s P),8]

private theorem odd_bound (t d : Nat) (P : List Nat) :
    ∀ z ∈ leftOdd t P d,z≤18 := by
  apply Agent2Exterior.zip_digit_bound
  · intro z hz
    have h := norm_digit_lt 10 (by decide) P _ z hz
    omega
  · intro z hz
    have h := norm_digit_lt 10 (by decide) P.reverse d z (List.mem_reverse.mp hz)
    omega

theorem afterNine_shape (s : Nat) (P : List Nat) :
    AfterRefundPort.afterNine s P=base s P++[14] := by
  simp only [AfterRefundPort.afterNine,V3LateRefill.LeftPacket.nextPrefix,base,
    List.append_assoc,List.cons_append,List.nil_append,Nat.reduceAdd]

theorem base_bounded (s : Nat) (P : List Nat)
    (hs : s%6=0) (hP : ∀ z ∈ P,z≤18) : ∀ z ∈ base s P,z≤18 := by
  have hc := (canonical_source_packet s P hs hP).1
  have hK : ∀ z ∈ AfterRefundPort.remainder s P,z≤18 :=
    Recharge.leftPrefix_bounded _ _ _
  have hl := norm_carry_le_one 10 (by decide) (AfterRefundPort.remainder s P) _
    hK (background_hyp (s+9) (AfterRefundPort.remainder s P) hK).cU_le
  change lowCarry (s+9) (AfterRefundPort.remainder s P)≤1 at hl
  intro z hz
  simp only [base,List.mem_append,List.mem_cons,List.mem_singleton,
    List.not_mem_nil,or_false] at hz
  rcases hz with hz | hz
  · exact odd_bound _ _ _ z hz
  · omega

/-- Exact whole-word match from the already verified phase9 refund. -/
theorem refund_match (s q : Nat) (P : List Nat) :
    SourceRefund.refundJunction s q P=Absorption.source (s+10) q (base s P++[14]) := by
  change correlated (AfterRefundPort.afterNine s P++buffer (s+10)) (q+2) refundCap=
    correlated ((base s P++[14])++buffer (s+10)) (q+2) refundCap
  rw [afterNine_shape]

/-- Original phase10 absorption begins at the actual preceding refund
endpoint, with no separately selected prefix or source word. -/
theorem reached_absorption (s q : Nat) (P : List Nat)
    (hs : s%6=0) (hP : ∀ z ∈ P,z≤18) :
    mwNextJ 10 (B (s+10)) (U (s+10)) (SourceRefund.refundJunction s q P)
      (V (s+10)) (C (s+10))=
      U (s+11)++Continuation.startWord (s+10) q (base s P) ∧
    mwedgeOK 10 (trimEdge (s+10) 0 (SourceRefund.refundJunction s q P)
      (Continuation.startWord (s+10) q (base s P)))=true := by
  have h := Absorption.terminal_fourteen_absorption (s+10) q (base s P)
    (by omega) (base_bounded s P hs hP)
  constructor
  · simpa only [refund_match,Absorption.target,Continuation.startWord,
      Nat.add_assoc,Nat.reduceAdd] using h.1
  · simpa only [refund_match,Absorption.target,Continuation.startWord,
      Nat.add_assoc,Nat.reduceAdd] using h.2.1

/-- Both remaining odd physical LEFT ports follow from the original
finite U-source condition. No additional intermediate port assumption. -/
theorem reached_three_edges (s q : Nat) (P : List Nat)
    (hs : s%6=0) (hP : ∀ z ∈ P,z≤18) (hU : (U s).IsPrefix P) :
    mwedgeOK 10 (trimEdge (s+11) 1
      (Continuation.startWord (s+10) q (base s P))
      (Continuation.word12 (s+10) q (base s P)))=true ∧
    mwedgeOK 10 (trimEdge (s+12) 1
      (Continuation.word12 (s+10) q (base s P))
      (Continuation.word13 (s+10) q (base s P)))=true ∧
    mwedgeOK 10 (trimEdge (s+13) 1
      (Continuation.word13 (s+10) q (base s P))
      (Continuation.word14 (s+10) q (base s P)))=true ∧
    lowCarry (s+14) (Continuation.thirdPrefix (s+10) (base s P))=0 ∧
    lowCarry (s+14) (Continuation.thirdPrefix (s+10) (base s P)++
      dual RightRun.cap14)+highCarry (s+14) RightRun.cap14=1 := by
  have hleft1 := AfterRefundPort.reached_after_absorption_port s P hs hP hU
  have hleft3 := LaterPort.reached_second_odd_left_port s P hs hP hU
  have h := Continuation.three_edges (s+10) q (base s P) (by omega)
    (base_bounded s P hs hP)
    (by simpa only [afterNine_shape,Nat.add_assoc,Nat.reduceAdd] using hleft1)
    (by simpa only [Continuation.secondPrefix,Continuation.firstPrefix,afterNine_shape,
      Nat.add_assoc,Nat.reduceAdd] using hleft3)
  simpa only [Nat.add_assoc,Nat.reduceAdd] using h

def junction (s q : Nat) (P : List Nat) (i : Nat) : List Nat :=
  if i<7 then SourceRefund.junction s q P i
  else if i=7 then Continuation.startWord (s+10) q (base s P)
  else if i=8 then Continuation.word12 (s+10) q (base s P)
  else if i=9 then Continuation.word13 (s+10) q (base s P)
  else Continuation.word14 (s+10) q (base s P)

def trim (i : Nat) : Nat :=
  if i<6 then SourceRefund.trim i else if i=6 then 0 else 1

/-- Ten linked original checks have the actual trim sequence
[1,1,0,1,1,2,0,1,1,1]. The first six checks are reused unchanged. -/
theorem ten_original_edges (s q : Nat) (P : List Nat)
    (hs : s%6=0) (hP : ∀ z ∈ P,z≤18) (hU : (U s).IsPrefix P) :
    ∀ i : Fin 10, mwedgeOK 10 (trimEdge (s+4+i.val) (trim i.val)
      (junction s q P i.val) (junction s q P (i.val+1)))=true := by
  have h6 := SourceRefund.six_original_edges s q P hs hP hU
  have h10 := (reached_absorption s q P hs hP).2
  have h3 := reached_three_edges s q P hs hP hU
  intro i
  by_cases hi : i.val<6
  · have h := h6 ⟨i.val,hi⟩
    have h0 : i.val<7 := by omega
    have h1 : i.val+1<7 := by omega
    simpa only [junction,if_pos h0,if_pos h1,trim,if_pos hi] using h
  · have hi4 : i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 := by omega
    rcases hi4 with hi | hi | hi | hi
    · simpa [hi,junction,trim,SourceRefund.junction,Nat.add_assoc] using h10
    · simpa [hi,junction,trim,Nat.add_assoc] using h3.1
    · simpa [hi,junction,trim,Nat.add_assoc] using h3.2.1
    · simpa [hi,junction,trim,Nat.add_assoc] using h3.2.2.1

def value (s q outer : Nat) (k : Nat → Nat) (P : List Nat) (i : Nat) : Nat :=
  val 10 (mwtm (B (s+4+i)) (U (s+4+i)) (junction s q P i)
    (V (s+4+i)) (C (s+4+i)) outer (k i))

/-- Ten ordinary decimal steps on one complete trajectory. Every actual
centre term and source counter guard remains in the ledger. -/
theorem ordinary_ten_steps (s q outer : Nat) (k : Nat → Nat) (P : List Nat)
    (hs : s%6=0) (hP : ∀ z ∈ P,z≤18) (hU : (U s).IsPrefix P)
    (hout : 2≤outer) (hk : ∀ i<10,2≤k i)
    (hcounter : ∀ i<10,k (i+1)+2=k i+trim i+pC (s+4+i)) :
    ∀ i : Fin 10, ¬IsPal 10 (value s q outer k P i.val) ∧
      step 10 (value s q outer k P i.val)=value s q outer k P (i.val+1) := by
  intro i
  have hc := ten_original_edges s q P hs hP hU i
  have h := mwedge_step hc outer (k i.val) hout (hk i.val i.isLt)
  have ho : outer+1+1-2=outer := by omega
  have hk' : k i.val+(trim i.val+pC (s+4+i.val))-2=k (i.val+1) := by
    have hh := hcounter i.val i.isLt
    omega
  simp only [trimEdge,edge,ho,Nat.add_assoc] at h
  simp only [Nat.add_assoc] at hk'
  rw [hk'] at h
  simpa only [value,Nat.add_assoc] using h

/-- The full ordinary block starts at the original phase4 source and
ends at the actually reached phase14 word. -/
theorem ordinary_ten_block (s q outer : Nat) (k : Nat → Nat) (P : List Nat)
    (hs : s%6=0) (hP : ∀ z ∈ P,z≤18) (hU : (U s).IsPrefix P)
    (hout : 2≤outer) (hk : ∀ i<10,2≤k i)
    (hcounter : ∀ i<10,k (i+1)+2=k i+trim i+pC (s+4+i)) :
    (∀ i : Fin 10, ¬IsPal 10 (value s q outer k P i.val)) ∧
    step 10 (step 10 (step 10 (step 10 (step 10 (step 10 (step 10 (step 10
      (step 10 (step 10 (value s q outer k P 0))))))))))=value s q outer k P 10 := by
  have h := ordinary_ten_steps s q outer k P hs hP hU hout hk hcounter
  refine ⟨fun i => (h i).1,?_⟩
  rw [(h ⟨0,by decide⟩).2,(h ⟨1,by decide⟩).2,(h ⟨2,by decide⟩).2,
    (h ⟨3,by decide⟩).2,(h ⟨4,by decide⟩).2,(h ⟨5,by decide⟩).2,
    (h ⟨6,by decide⟩).2,(h ⟨7,by decide⟩).2,(h ⟨8,by decide⟩).2,(h ⟨9,by decide⟩).2]

private theorem centre_sum (s : Nat) (hs : s%6=0) :
    pC (s+4)+pC (s+5)+pC (s+6)+pC (s+7)+pC (s+8)+pC (s+9)+pC (s+10)+pC (s+11)+pC (s+12)+pC (s+13)=11 := by
  have hf : ∀ r : Fin 24, r.val%6=0 →
      pC (r.val+4)+pC (r.val+5)+pC (r.val+6)+pC (r.val+7)+pC (r.val+8)+pC (r.val+9)+pC (r.val+10)+pC (r.val+11)+pC (r.val+12)+pC (r.val+13)=11 := by
    decide +kernel
  have h4 := (background_reduce s 4).2.2.2.2.2
  have h5 := (background_reduce s 5).2.2.2.2.2
  have h6 := (background_reduce s 6).2.2.2.2.2
  have h7 := (background_reduce s 7).2.2.2.2.2
  have h8 := (background_reduce s 8).2.2.2.2.2
  have h9 := (background_reduce s 9).2.2.2.2.2
  have h10 := (background_reduce s 10).2.2.2.2.2
  have h11 := (background_reduce s 11).2.2.2.2.2
  have h12 := (background_reduce s 12).2.2.2.2.2
  have h13 := (background_reduce s 13).2.2.2.2.2
  have h := hf ⟨s%24,Nat.mod_lt _ (by decide)⟩ (by change (s%24)%6=0; omega)
  simpa only [←h4,←h5,←h6,←h7,←h8,←h9,←h10,←h11,←h12,←h13] using h

/-- Exact inner-stock return over the ten accepted original edges.
This counter balance alone does not renew the neutral or outside reserve. -/
theorem inner_counter_return (s : Nat) (k : Nat → Nat)
    (hs : s%6=0)
    (hcounter : ∀ i<10,k (i+1)+2=k i+trim i+pC (s+4+i)) :
    k 10=k 0 := by
  have h0 := hcounter 0 (by decide)
  have h1 := hcounter 1 (by decide)
  have h2 := hcounter 2 (by decide)
  have h3 := hcounter 3 (by decide)
  have h4 := hcounter 4 (by decide)
  have h5 := hcounter 5 (by decide)
  have h6 := hcounter 6 (by decide)
  have h7 := hcounter 7 (by decide)
  have h8 := hcounter 8 (by decide)
  have h9 := hcounter 9 (by decide)
  simp [trim,SourceRefund.trim,V3PostRefillContinuation.FiveEdges.trim,Nat.add_assoc]
    at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  have hc := centre_sum s hs
  omega

#print axioms afterNine_shape
#print axioms refund_match
#print axioms reached_absorption
#print axioms reached_three_edges
#print axioms ten_original_edges
#print axioms ordinary_ten_steps
#print axioms ordinary_ten_block
#print axioms inner_counter_return
end V3LateRefill.SourceContinuation
