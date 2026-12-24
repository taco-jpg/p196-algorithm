import P196.V3LateRefill.LaterPort

/-! Exact linked suffix carries for the phase14 absorption. The displayed
bits are exits of successive complete finite stems. The final original
splice retains the actual RIGHT-port equality as an explicit premise. -/
namespace V3LateRefill.PacketFourteen
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel V3MovingRecharge.Ordinary
open V3ComplementBuffer.Transport V3ComplementBuffer.Buffer
open V3ComplementBuffer.Boundary
open V3SourceConnection.Regroup
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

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

private theorem low_le (t : Nat) (P : List Nat)
    (hP : ∀ z ∈ P,z≤18) : lowCarry t P≤1 :=
  norm_carry_le_one 10 (by decide) P _ hP (background_hyp t P hP).cU_le

private theorem odd_bound (t d : Nat) (P : List Nat) :
    ∀ z ∈ leftOdd t P d,z≤18 := by
  apply Agent2Exterior.zip_digit_bound
  · intro z hz
    have h := norm_digit_lt 10 (by decide) P _ z hz
    omega
  · intro z hz
    have h := norm_digit_lt 10 (by decide) P.reverse d z (List.mem_reverse.mp hz)
    omega

private theorem packet_ten (t : Nat) (P : List Nat) (hP : ∀ z ∈ P,z≤18) :
    Recharge.leftPrefix t (P++[6,8,14]) 8 =
      Recharge.leftPrefix t P 6++[14,13,13] := by
  have hc := low_le t P hP
  have hlen :
      ((norm 10 P (mwcU 10 (B t) (U t))).1++[6+lowCarry t P]).length=
      ((norm 10 (U t).reverse (norm 10 P.reverse 0).2).1.headD 0::
        (norm 10 P.reverse 0).1.reverse).length := by simp [norm_length,Nat.add_comm]
  have hz := List.zipWith_append (f:=fun a b : Nat => a+b)
    (l₁':=[8,4,9]) (l₂':=[6,9,4]) hlen
  rcases (show lowCarry t P=0 ∨ lowCarry t P=1 by omega) with h | h
  all_goals
    change (norm 10 P (mwcU 10 (B t) (U t))).2=_ at h
    simpa [Recharge.leftPrefix,lowCarry,norm_append,norm_cons,norm_nil,
      List.reverse_append,List.reverse_cons,List.append_assoc,h] using hz

private theorem packet_eleven (t : Nat) (P : List Nat) (hc : lowCarry t P=0) :
    leftOdd t (P++[14,13,13]) 1=leftOdd t P 1++[9,8,8] := by
  have hz := List.zipWith_append (f:=fun a b : Nat => a+b)
    (l₁:=(norm 10 P (mwcU 10 (B t) (U t))).1)
    (l₂:=(norm 10 P.reverse 1).1.reverse)
    (l₁':=[4,4,4]) (l₂':=[5,4,4]) (by simp [norm_length])
  change (norm 10 P (mwcU 10 (B t) (U t))).2=0 at hc
  simpa [leftOdd,norm_append,norm_cons,norm_nil,List.reverse_append,
    List.reverse_cons,hc] using hz

private theorem packet_twelve (t : Nat) (P : List Nat) (hc : lowCarry t P=1) :
    Recharge.leftPrefix t (P++[9,8,8]) 14=
      Recharge.leftPrefix t P 9++[18,16,13] := by
  have hlen :
      ((norm 10 P (mwcU 10 (B t) (U t))).1++[0]).length=
      ((norm 10 (U t).reverse (norm 10 P.reverse 0).2).1.headD 0::
        (norm 10 P.reverse 0).1.reverse).length := by simp [norm_length,Nat.add_comm]
  have hz := List.zipWith_append (f:=fun a b : Nat => a+b)
    (l₁':=[9,8,4]) (l₂':=[9,8,9]) hlen
  change (norm 10 P (mwcU 10 (B t) (U t))).2=1 at hc
  simpa [Recharge.leftPrefix,norm_append,norm_cons,norm_nil,
    List.reverse_append,List.reverse_cons,List.append_assoc,hc] using hz

private theorem packet_thirteen (t : Nat) (P : List Nat) (hc : lowCarry t P=0) :
    leftOdd t (P++[18,16,13]) 1=leftOdd t P 1++[17,14,8] := by
  have hz := List.zipWith_append (f:=fun a b : Nat => a+b)
    (l₁:=(norm 10 P (mwcU 10 (B t) (U t))).1)
    (l₂:=(norm 10 P.reverse 1).1.reverse)
    (l₁':=[8,7,4]) (l₂':=[9,7,4]) (by simp [norm_length])
  change (norm 10 P (mwcU 10 (B t) (U t))).2=0 at hc
  simpa [leftOdd,norm_append,norm_cons,norm_nil,List.reverse_append,
    List.reverse_cons,hc] using hz

private theorem packet_fourteen (t : Nat) (P : List Nat) (hP : ∀ z ∈ P,z≤18) :
    Recharge.leftPrefix t (P++[17,14,8]) 6=
      Recharge.leftPrefix t P 17++[13,13,14] := by
  have hc := low_le t P hP
  have hlen :
      ((norm 10 P (mwcU 10 (B t) (U t))).1++[7+lowCarry t P]).length=
      ((norm 10 (U t).reverse (norm 10 P.reverse 1).2).1.headD 0::
        (norm 10 P.reverse 1).1.reverse).length := by simp [norm_length,Nat.add_comm]
  have hz := List.zipWith_append (f:=fun a b : Nat => a+b)
    (l₁':=[5,9,6]) (l₂':=[8,4,8]) hlen
  rcases (show lowCarry t P=0 ∨ lowCarry t P=1 by omega) with h | h
  all_goals
    change (norm 10 P (mwcU 10 (B t) (U t))).2=_ at h
    simpa [Recharge.leftPrefix,lowCarry,norm_append,norm_cons,norm_nil,
      List.reverse_append,List.reverse_cons,List.append_assoc,h] using hz

def stem11 (u : Nat) (K : List Nat) : List Nat :=
  Recharge.leftPrefix (u+1) (leftOdd u K 1) 6
def stem12 (u : Nat) (K : List Nat) : List Nat :=
  leftOdd (u+2) (stem11 u K) 1
def stem13 (u : Nat) (K : List Nat) : List Nat :=
  Recharge.leftPrefix (u+3) (stem12 u K) 9
def stem14 (u : Nat) (K : List Nat) : List Nat :=
  leftOdd (u+4) (stem13 u K) 1
def finalStem (u : Nat) (K : List Nat) : List Nat :=
  Recharge.leftPrefix (u+5) (stem14 u K) 17

def LinkedCarries (u : Nat) (K : List Nat) : Prop :=
  lowCarry u K=1 ∧
  lowCarry (u+2) (stem11 u K)=0 ∧
  lowCarry (u+3) (stem12 u K)=1 ∧
  lowCarry (u+4) (stem13 u K)=0

instance (u : Nat) (K : List Nat) : Decidable (LinkedCarries u K) := by
  unfold LinkedCarries
  infer_instance

def outside11 (u : Nat) (K : List Nat) : List Nat :=
  middle (u+1) (V3LateRefill.LeftPacket.nextPrefix u K 1 1)
def outside12 (u : Nat) (K : List Nat) : List Nat :=
  leftOdd (u+2) (outside11 u K) 1
def outside13 (u : Nat) (K : List Nat) : List Nat :=
  evenPrefix (u+3) (outside12 u K) [1,14,14,1,10,9,11] 4
def outside14 (u : Nat) (K : List Nat) : List Nat :=
  leftOdd (u+4) (outside13 u K) 1

def capStem14 : List Nat := [2,14,0,13,4,2,4]
def cap14 : List Nat := capStem14++[12]
def port14 : List Nat := [4,5,5]

private theorem tail_twelve_prefix (t : Nat) (P : List Nat) :
    evenPrefix t P capStem14 12=Recharge.leftPrefix t P 6 := by
  have hS : ∀ z ∈ capStem14,z≤18 := by simp [capStem14]; omega
  have hi : capIn t (capStem14++[12])≤1 := by unfold capIn; omega
  have hc := norm_carry_le_one 10 (by decide) capStem14
    (capIn t (capStem14++[12])) hS hi
  have hf : exitLow t (capStem14++[12])=1 := by
    simp only [exitLow,norm_append,norm_cons,norm_nil]
    omega
  simp only [evenPrefix,hf,Nat.sub_self,Nat.reduceSub,Recharge.leftPrefix,
    Nat.reduceDiv,lowCarry]

/-- The four phase9-and-later carries belong to linked complete stems.
They supply the entire complementary suffix required by the actual
mismatching phase14 RIGHT port, without a newly attached buffer. -/
theorem linked_packet_evolution (u : Nat) (K : List Nat)
    (hu : u%6=3) (hK : ∀ z ∈ K,z≤18) (hc : LinkedCarries u K) :
    outside11 u K=stem11 u K++[14,13,13] ∧
    outside12 u K=stem12 u K++[9,8,8] ∧
    outside13 u K=stem13 u K++[18,16,13] ∧
    outside14 u K=stem14 u K++[17,14,8] ∧
    evenPrefix (u+5) (outside14 u K) capStem14 12=
      finalStem u K++dual port14 := by
  have h0 : V3LateRefill.LeftPacket.nextPrefix u K 1 1=
      leftOdd u K 1++[6,8,14] := by
    simp only [V3LateRefill.LeftPacket.nextPrefix,hc.1,Nat.reduceMul,Nat.reduceAdd]
  have hb : (buffer (u+1)).headD 0=8 := by
    have ht : (u+1)%6=4 := by omega
    simp [buffer,dual,V3ComplementBuffer.Transport.flip,V,ht,N76AssemblyMod11.innerBands]
  have h11 : outside11 u K=stem11 u K++[14,13,13] := by
    unfold outside11
    rw [h0]
    simpa only [middle,hb,stem11] using packet_ten (u+1) (leftOdd u K 1) (odd_bound _ _ _)
  have h12 : outside12 u K=stem12 u K++[9,8,8] := by
    unfold outside12
    rw [h11,packet_eleven (u+2) (stem11 u K) hc.2.1]
    rfl
  have h13 : outside13 u K=stem13 u K++[18,16,13] := by
    unfold outside13
    rw [LaterPort.tail_four_prefix,h12,packet_twelve (u+3) (stem12 u K) hc.2.2.1]
    rfl
  have h14 : outside14 u K=stem14 u K++[17,14,8] := by
    unfold outside14
    rw [h13,packet_thirteen (u+4) (stem13 u K) hc.2.2.2]
    rfl
  refine ⟨h11,h12,h13,h14,?_⟩
  rw [tail_twelve_prefix,h14,packet_fourteen (u+5) (stem14 u K) (odd_bound _ _ _)]
  rfl

def source (u q : Nat) (K : List Nat) : List Nat :=
  correlated (outside14 u K) (q+1) cap14
def target (u q : Nat) (K : List Nat) : List Nat :=
  correlated (finalStem u K) q (capNext (u+5) cap14++port14)

/-- Complete original phase14 zero-trim splice. The only cap premise is
its actual RIGHT-port equality. All LEFT packet carries are linked to K. -/
theorem complete_absorption (u q : Nat) (K : List Nat)
    (hu : u%6=3) (hK : ∀ z ∈ K,z≤18) (hc : LinkedCarries u K)
    (hport : capPort (u+5) cap14=port14) :
    mwNextJ 10 (B (u+5)) (U (u+5)) (source u q K) (V (u+5)) (C (u+5))=
      U (u+6)++target u q K ∧
    mwedgeOK 10 (trimEdge (u+5) 0 (source u q K) (target u q K))=true := by
  have hpacket := linked_packet_evolution u K hu hK hc
  have hP : ∀ z ∈ outside14 u K,z≤18 := odd_bound _ _ _
  have hR : ∀ z ∈ cap14,z≤18 := by simp [cap14,capStem14]; omega
  have hF : ∀ z ∈ stem14 u K,z≤18 := odd_bound _ _ _
  have hk := low_le (u+5) (stem14 u K) hF
  have hl : lowCarry (u+5) (outside14 u K)=0 := by
    rw [hpacket.2.2.2.1]
    simp only [lowCarry,norm_append,norm_cons,norm_nil]
    change (8+(14+(17+lowCarry (u+5) (stem14 u K))/10)/10)/10=0
    omega
  have ht : (u+5)%6=2 := by omega
  have hp : lowCarry (u+5) (outside14 u K)=1-rightCarry (u+5) := by
    rw [hl]
    simp [rightCarry,ht]
  have hraw := even_raw_correlated (u+5) q (outside14 u K) capStem14 12
    (by omega) hP hR hp
  rw [hpacket.2.2.2.2] at hraw
  change capPort (u+5) (capStem14++[12])=port14 at hport
  rw [hport] at hraw
  have hs : mwNextJ 10 (B (u+5)) (U (u+5)) (source u q K) (V (u+5)) (C (u+5))=
      U (u+6)++target u q K := by
    simpa only [source,target,correlated,word,cap14,dual,
      V3ComplementBuffer.Transport.flip,List.reverse_append,List.map_append,
      List.append_assoc,Nat.add_assoc,Nat.reduceAdd] using hraw
  have hJ : ∀ z ∈ source u q K,z≤18 :=
    V3MovingRecharge.word_bound _ _ _ (append_bound _ _ hP (dual_bound _)) hR
  refine ⟨hs,(trim_edge_iff_junction (u+5) 0 _ _ hJ).mpr ?_⟩
  simpa only [rp_zero,List.append_nil,Nat.add_assoc,Nat.reduceAdd] using hs

def witnessPrefix : List Nat := U 0++[7]
def witnessRemainder : List Nat := AfterRefundPort.remainder 0 witnessPrefix

/-- One actual finite original source supplies every linked carry.
This exact witness does not assert indefinite iteration or a return. -/
theorem attained_linked_carries :
    (∀ z ∈ witnessPrefix,z≤18) ∧
    (U 0).IsPrefix witnessPrefix ∧
    V3PostRefillContinuation.LeftPacket.carriedBit 0 witnessPrefix=1 ∧
    LinkedCarries 9 witnessRemainder := by
  refine ⟨?_,?_,?_,?_⟩
  · decide +kernel
  · exact List.prefix_append _ _
  · decide +kernel
  · decide +kernel

#print axioms linked_packet_evolution
#print axioms complete_absorption
#print axioms attained_linked_carries
end V3LateRefill.PacketFourteen
