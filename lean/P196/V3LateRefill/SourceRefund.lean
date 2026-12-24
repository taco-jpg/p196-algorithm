import P196.V3LateRefill.LeftPort
import P196.V3LateRefill.OriginalRefund
import P196.V3PostRefillContinuation.FiveEdges

/-! The actual endpoint of the published five-edge source trajectory
feeds the phase-nine refund. A single original finite U-source premise
discharges the new LEFT port. The complete six-edge ledger retains every
centre trim and both copies of the neutral refund; no cycle is claimed. -/
namespace V3LateRefill.SourceRefund
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel V3MovingRecharge.Ordinary
open V3ComplementBuffer.Transport V3ComplementBuffer.Buffer
open V3PostRefillContinuation.LeftPacket
open V3PostRefillContinuation
open V3LateRefill.RightRefund
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def remainder (s : Nat) (P : List Nat) : List Nat :=
  Recharge.leftPrefix (s+8) (AbsorbedPair.prefixStem2 s P) (5+2*carriedBit s P)

def refundJunction (s q : Nat) (P : List Nat) : List Nat :=
  OriginalRefund.refunded (s+9) (carriedBit s P) q (remainder s P)

/-- The entire reached phase-nine word is exactly the source of the new
edge, including both cap copies and the actual remaining outside prefix. -/
theorem source_match (s q : Nat) (P : List Nat) (hs : s%6=0) :
    FiveEdges.junction s 4 q P 5 =
      V3LateRefill.LeftPacket.source (carriedBit s P) q (remainder s P) sourceCap := by
  have hcap : AbsorbedPair.capStem2 4++[10]=AbsorbedPair.cap2 4 := by
    simp only [AbsorbedPair.capStem2,AbsorbedPair.cap2,PhaseOne.actualTail1,
      List.append_assoc,List.cons_append,List.nil_append]
  have hr := RightRefund.source_reached s hs
  simp only [FiveEdges.junction,AbsorbedPair.phase3Word,NextTrim.target,
    NextTrim.newPrefix,V3LateRefill.LeftPacket.source,
    V3LateRefill.LeftPacket.partialPrefix,remainder,hcap,hr]

/-- A sixth complete original edge from the same source P. Its physical
LEFT port is derived from the original U-source condition; it is not an
extra hypothesis about the intermediate trajectory. -/
theorem reached_refund (s q : Nat) (P : List Nat)
    (hs : s%6=0) (hP : ∀ z ∈ P,z≤18) (hU : (U s).IsPrefix P) :
    mwNextJ 10 (B (s+9)) (U (s+9)) (FiveEdges.junction s 4 q P 5)
      (V (s+9)) (C (s+9)) =
      U (s+10) ++ (refundJunction s q P ++ rp (V (s+10)) 2) ∧
    mwedgeOK 10 (trimEdge (s+9) 2 (FiveEdges.junction s 4 q P 5)
      (refundJunction s q P))=true := by
  have hc := (canonical_source_packet s P hs hP).1
  have hK : ∀ z ∈ remainder s P,z≤18 := Recharge.leftPrefix_bounded _ _ _
  have hl : (norm 10 (remainder s P).reverse 1).2=
      P8UniversalPump.highCarry (phase (s+9)) := by
    simpa only [remainder] using
      V3LateRefill.LeftPort.reached_remainder_exit s P hs hP hU
  have h := OriginalRefund.complete_refund (s+9) (carriedBit s P) q
    (remainder s P) (by omega) hc hK hl
  simpa only [source_match s q P hs,refundJunction,Nat.add_assoc,Nat.reduceAdd] using h

def junction (s q : Nat) (P : List Nat) (i : Nat) : List Nat :=
  if i<6 then FiveEdges.junction s 4 q P i else refundJunction s q P

def trim (i : Nat) : Nat := if i=5 then 2 else FiveEdges.trim i

/-- Six linked original checks use the same seven complete junctions.
The first five checks are reused. The final trim is two, not one. -/
theorem six_original_edges (s q : Nat) (P : List Nat)
    (hs : s%6=0) (hP : ∀ z ∈ P,z≤18) (hU : (U s).IsPrefix P) :
    ∀ i : Fin 6, mwedgeOK 10 (trimEdge (s+4+i.val) (trim i.val)
      (junction s q P i.val) (junction s q P (i.val+1)))=true := by
  intro i
  by_cases hi : i.val<5
  · have h := FiveEdges.five_original_edges s 4 q P hs (by decide) hP hU ⟨i.val,hi⟩
    have hn : i.val≠5 := by omega
    have hnxt : i.val+1<6 := by omega
    simpa only [junction,if_pos i.isLt,if_pos hnxt,trim,if_neg hn] using h
  · have h5 : i.val=5 := by omega
    have h := (reached_refund s q P hs hP hU).2
    simpa only [h5,junction,trim,if_pos rfl,if_pos (by decide : 5<6),
      if_neg (by decide : ¬6<6),Nat.reduceAdd,Nat.add_assoc] using h

def value (s q outer : Nat) (k : Nat → Nat) (P : List Nat) (i : Nat) : Nat :=
  val 10 (mwtm (B (s+4+i)) (U (s+4+i)) (junction s q P i)
    (V (s+4+i)) (C (s+4+i)) outer (k i))

/-- Each of the six complete original edges is an ordinary decimal step.
Actual centre phases and source counter guards are retained explicitly. -/
theorem ordinary_six_steps (s q outer : Nat) (k : Nat → Nat) (P : List Nat)
    (hs : s%6=0) (hP : ∀ z ∈ P,z≤18) (hU : (U s).IsPrefix P)
    (hout : 2≤outer) (hk : ∀ i<6,2≤k i)
    (hcounter : ∀ i<6,k (i+1)+2=k i+trim i+pC (s+4+i)) :
    ∀ i : Fin 6, ¬IsPal 10 (value s q outer k P i.val) ∧
      step 10 (value s q outer k P i.val)=value s q outer k P (i.val+1) := by
  intro i
  have hc := six_original_edges s q P hs hP hU i
  have h := mwedge_step hc outer (k i.val) hout (hk i.val i.isLt)
  have ho : outer+1+1-2=outer := by omega
  have hk' : k i.val+(trim i.val+pC (s+4+i.val))-2=k (i.val+1) := by
    have hh := hcounter i.val i.isLt
    omega
  simp only [trimEdge,edge,ho,Nat.add_assoc] at h
  simp only [Nat.add_assoc] at hk'
  rw [hk'] at h
  simpa only [value,Nat.add_assoc] using h

/-- The six ordinary steps compose on one integer trajectory. All six
sources are nonpalindromic; the final word is the actual refunded word.
The remaining outside source condition has not been renewed. -/
theorem ordinary_six_block (s q outer : Nat) (k : Nat → Nat) (P : List Nat)
    (hs : s%6=0) (hP : ∀ z ∈ P,z≤18) (hU : (U s).IsPrefix P)
    (hout : 2≤outer) (hk : ∀ i<6,2≤k i)
    (hcounter : ∀ i<6,k (i+1)+2=k i+trim i+pC (s+4+i)) :
    (∀ i : Fin 6, ¬IsPal 10 (value s q outer k P i.val)) ∧
    step 10 (step 10 (step 10 (step 10 (step 10 (step 10
      (value s q outer k P 0))))))=value s q outer k P 6 := by
  have h := ordinary_six_steps s q outer k P hs hP hU hout hk hcounter
  refine ⟨fun i => (h i).1,?_⟩
  rw [(h ⟨0,by decide⟩).2,(h ⟨1,by decide⟩).2,(h ⟨2,by decide⟩).2,
    (h ⟨3,by decide⟩).2,(h ⟨4,by decide⟩).2,(h ⟨5,by decide⟩).2]

private theorem centre_sum (s : Nat) (hs : s%6=0) :
    pC (s+4)+pC (s+5)+pC (s+6)+pC (s+7)+pC (s+8)+pC (s+9)=
      6+(if s%12=0 then 1 else 0) := by
  have hf : ∀ r : Fin 24, r.val%6=0 →
      pC (r.val+4)+pC (r.val+5)+pC (r.val+6)+pC (r.val+7)+
        pC (r.val+8)+pC (r.val+9)=6+(if r.val%12=0 then 1 else 0) := by
    decide +kernel
  have h4 := (background_reduce s 4).2.2.2.2.2
  have h5 := (background_reduce s 5).2.2.2.2.2
  have h6 := (background_reduce s 6).2.2.2.2.2
  have h7 := (background_reduce s 7).2.2.2.2.2
  have h8 := (background_reduce s 8).2.2.2.2.2
  have h9 := (background_reduce s 9).2.2.2.2.2
  have hm : s%24%12=s%12 := by omega
  have h := hf ⟨s%24,Nat.mod_lt _ (by decide)⟩ (by change (s%24)%6=0; omega)
  simpa only [←h4,←h5,←h6,←h7,←h8,←h9,hm] using h

/-- Exact six-edge inner-stock balance. The initial centre phase decides
whether this block gains one inner tile or preserves the inner count.
The neutral stock still goes from q+3 to q+2 across the same block. -/
theorem inner_counter_return (s : Nat) (k : Nat → Nat)
    (hs : s%6=0)
    (hcounter : ∀ i<6,k (i+1)+2=k i+trim i+pC (s+4+i)) :
    k 6=k 0+(if s%12=0 then 1 else 0) := by
  have h0 := hcounter 0 (by decide)
  have h1 := hcounter 1 (by decide)
  have h2 := hcounter 2 (by decide)
  have h3 := hcounter 3 (by decide)
  have h4 := hcounter 4 (by decide)
  have h5 := hcounter 5 (by decide)
  simp [trim,FiveEdges.trim,Nat.add_assoc] at h0 h1 h2 h3 h4 h5
  have hc := centre_sum s hs
  by_cases hp : s%12=0
  · simp only [if_pos hp] at hc ⊢
    omega
  · simp only [if_neg hp] at hc ⊢
    omega

#print axioms source_match
#print axioms reached_refund
#print axioms six_original_edges
#print axioms ordinary_six_steps
#print axioms ordinary_six_block
#print axioms inner_counter_return
end V3LateRefill.SourceRefund
