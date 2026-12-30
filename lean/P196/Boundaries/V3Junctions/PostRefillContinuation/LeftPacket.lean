import P196.Boundaries.V3Junctions.RefillSupply.Fourteen

/-! The source-derived LEFT packet after the charged full-buffer reframe.
The two displayed alternatives share one actual whole-prefix carry. This
file does not assign that carry freely or assert a later RIGHT return. -/
namespace V3PostRefillContinuation.LeftPacket
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel
open V3ComplementBuffer.Transport V3ComplementBuffer.Buffer
open V3ComplementBuffer.Even V3ComplementBuffer.Boundary
open V3RefillFibre.Suffix V3RefillFibre.BufferedPair
open V3RefillSupply.RetainedSuffix V3RefillSupply.Fourteen
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem odd_bound (t d : Nat) (P : List Nat) :
    ∀ v ∈ leftOdd t P d, v≤18 := by
  apply Agent2Exterior.zip_digit_bound
  · intro v hv
    have h := norm_digit_lt 10 (by decide) P _ v hv
    omega
  · intro v hv
    have h := norm_digit_lt 10 (by decide) P.reverse d v (List.mem_reverse.mp hv)
    omega

private theorem stem_bound (t : Nat) (P : List Nat) (z : Nat) :
    ∀ v ∈ stem t P z, v≤18 := by
  intro v hv
  apply V3NeutralChannel.Recharge.leftPrefix_bounded t (P++[z]) ((buffer t).headD 0) v
  change v ∈ middle t (P++[z])
  rw [middle_suffix]
  exact List.mem_append_left _ hv

private theorem low_le (t : Nat) (P : List Nat) (hP : ∀ v ∈ P, v≤18) :
    lowCarry t P≤1 :=
  norm_carry_le_one 10 (by decide) P _ hP (background_hyp t P hP).cU_le

private theorem odd_right_carry (t : Nat) (ht : t%2=1) : rightCarry t=0 := by
  have hm : t%6=1 ∨ t%6=3 ∨ t%6=5 := by omega
  rcases hm with hm | hm | hm
  all_goals simp [rightCarry,hm]

private theorem buffer_even_data (t : Nat) (ht : t%2=0) :
    let x := 18-(buffer t).headD 0
    18-x=(buffer t).headD 0 ∧ 1-x/10=(buffer t).headD 0/10 ∧
      (x=4 ∨ x=10) ∧ tailAllowed t x (capIn t [x]) := by
  have hm : t%6=0 ∨ t%6=2 ∨ t%6=4 := by omega
  rcases hm with hm | hm | hm
  all_goals simp [buffer,dual,V3ComplementBuffer.Transport.flip,V,
    N76AssemblyMod11.innerBands,hm,tailAllowed]

/- This is a specialization of the existing complete even buffer transport;
the singleton cap is only a proof control, not a proposed RIGHT trajectory. -/
private theorem middle_buffer (t : Nat) (P : List Nat)
    (ht : t%2=0) (hP : ∀ v ∈ P, v≤18) :
    middle t (P++buffer t)=middle t P++buffer (t+1) := by
  let x := 18-(buffer t).headD 0
  have hd := buffer_even_data t ht
  change 18-x=(buffer t).headD 0 ∧ 1-x/10=(buffer t).headD 0/10 ∧
    (x=4 ∨ x=10) ∧ tailAllowed t x (capIn t [x]) at hd
  have hx : x≤18 := by rcases hd.2.2.1 with h | h <;> omega
  have hR : ∀ v ∈ [x], v≤18 := by simpa using hx
  have hc := (actual_opposed_inlet t [x] hR).2.1
  have ho : ¬t%2=1 := by omega
  have hp : capPort t [x]=V (t+1) := by
    have h := (even_right_port t x (capIn t [x]) ht hx hc).mpr hd.2.2.2
    simpa only [capPort,ho,if_false,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append,norm_nil] using h
  have hf : exitLow t [x]=x/10 := by
    simp only [exitLow,norm_cons,norm_nil]
    rcases hd.2.2.1 with h | h <;> omega
  have h := even_buffer_transport t x P [] ht hP (by simpa using hR)
    (by simpa using hp)
  have heq : evenPrefix t (P++buffer t) [] x=middle t (P++buffer t) := by
    unfold evenPrefix middle V3NeutralChannel.Recharge.leftPrefix
    simp only [List.nil_append,hf,hd.1,hd.2.1]
    rfl
  rw [heq] at h
  exact h

private theorem advance_buffer (t : Nat) (P : List Nat)
    (ht : t%2=0) (hP : ∀ v ∈ P, v≤18) :
    advance t (P++buffer t)=
      advance t P++defect (t+1) (lowCarry (t+1) (middle t P)) := by
  have ho : (t+1)%2=1 := by omega
  have hr := odd_right_carry (t+1) ho
  have hp : capPort (t+1) [0]=V (t+1+1) := by
    have h := (odd_port_arithmetic (t+1) 0 0 ho (by decide) (by decide)).2.mpr rfl
    simpa [capPort,ho,highCarry,capIn,hr,norm_cons,norm_nil] using h
  have h := odd_buffer_transport (t+1) (middle t P) [0] ho
    (V3NeutralChannel.Recharge.leftPrefix_bounded _ _ _) (by simp) hp
  simp only [oddPrefix,exitLow,capIn,highCarry,List.reverse_cons,List.reverse_nil,
    List.nil_append,List.singleton_append,norm_cons,norm_nil,hr,Nat.zero_add,
    Nat.zero_div,Nat.sub_zero,Nat.reduceDiv] at h
  simpa only [advance,middle_buffer t P ht hP] using h

def carriedStem (t : Nat) (P : List Nat) : List Nat :=
  stem (t+4) (returnedStem t P) 1

def carriedBit (t : Nat) (P : List Nat) : Nat :=
  lowCarry (t+5) (carriedStem t P)

def carriedPrefix (t : Nat) (P : List Nat) : List Nat :=
  leftOdd (t+5) (carriedStem t P) 1

def nextPrefix (t : Nat) (P : List Nat) : List Nat :=
  advance (t+4) (advance (t+2) (returnedPrefix t (P++[14,14])))

/-- After the exact charged reframe, the next pair preserves the full
buffer because its actual middle contains a complete odd buffer. The
earlier returned word has a coupled four-coefficient suffix controlled by
one actual finite-word carry. No physical odd LEFT port or RIGHT return is
inferred from these prefix identities. -/
theorem canonical_source_packet (t : Nat) (P : List Nat)
    (ht : t%6=0) (hP : ∀ v ∈ P, v≤18) :
    carriedBit t P≤1 ∧
    lowCarry (t+5) (middle (t+4)
      (advance (t+2) (returnedPrefix t (P++[14,14]))))=1 ∧
    nextPrefix t P=carriedPrefix t P++
      [9*(1-carriedBit t P),13+carriedBit t P,8,8] := by
  let Q := suppliedPrefix t (P++[14,14])
  have hQ : ∀ v ∈ Q, v≤18 := odd_bound _ _ _
  have hframe := (fourteen_pair_supplies_buffer t P ht hP).1
  have hsource : Q=returnedStem t P++[1] := fourteen_pair_returns_one t P ht hP
  have hbound : ∀ v ∈ returnedStem t P, v≤18 := odd_bound _ _ _
  have hlow := low_le (t+4) (returnedStem t P) hbound
  have hzero : lowCarry (t+4) (returnedStem t P++[1])=0 := by
    simp only [lowCarry,norm_append,norm_cons,norm_nil]
    change (1+lowCarry (t+4) (returnedStem t P))/10=0
    omega
  have hb : buffer (t+4)=[8,8,14] := by
    have hm : (t+4)%6=4 := by omega
    simp [buffer,dual,V3ComplementBuffer.Transport.flip,V,hm,N76AssemblyMod11.innerBands]
  have hl : lastMiddle (t+4) (returnedStem t P) 1=9 := by
    simp [lastMiddle,hb,hzero]
  have hc : carriedBit t P≤1 := low_le _ _ (stem_bound _ _ _)
  have hcarry : lowCarry (t+5) (middle (t+4) Q)=carriedBit t P := by
    exact fourteen_pair_next_carry t P ht hP
  have hadv : advance (t+4) Q=carriedPrefix t P++[9*(1-carriedBit t P)] := by
    rw [hsource,advance_suffix]
    simp only [hl,Nat.reduceAdd,Nat.reduceDiv]
    have hn : nextLast (t+4) (returnedStem t P) 1=9*(1-carriedBit t P) := by
      unfold nextLast
      rw [hl]
      change (9+carriedBit t P)%10+0=9*(1-carriedBit t P)
      omega
    simpa only [hn,carriedPrefix,carriedStem,Nat.add_assoc] using rfl
  have he : (t+4)%2=0 := by omega
  have hmid := middle_buffer (t+4) Q he hQ
  have hcb := buffer_forces_exit (t+5) (middle (t+4) Q)
    (V3NeutralChannel.Recharge.leftPrefix_bounded _ _ _)
  have ho : (t+5)%2=1 := by omega
  rw [odd_right_carry (t+5) ho] at hcb
  have hcanonical : lowCarry (t+5)
      (middle (t+4) (advance (t+2) (returnedPrefix t (P++[14,14]))))=1 := by
    rw [hframe]
    change lowCarry (t+5) (middle (t+4) (Q++buffer (t+4)))=1
    rw [hmid]
    simpa only [Nat.add_assoc,Nat.reduceAdd,Nat.sub_zero] using hcb
  refine ⟨hc,hcanonical,?_⟩
  unfold nextPrefix
  rw [hframe]
  change advance (t+4) (Q++buffer (t+4))=_
  rw [advance_buffer (t+4) Q he hQ]
  have hd : defect (t+4+1) (lowCarry (t+4+1) (middle (t+4) Q))=
      [13+carriedBit t P,8,8] := by
    have hm : (t+4+1+1)%6=0 := by omega
    simp only [Nat.add_assoc,Nat.reduceAdd,hcarry]
    simp [defect,buffer,dual,V3ComplementBuffer.Transport.flip,V,hm,
      N76AssemblyMod11.innerBands,Nat.add_assoc]
  rw [hd,hadv]
  simp only [List.append_assoc,List.cons_append,List.nil_append]

#print axioms canonical_source_packet
end V3PostRefillContinuation.LeftPacket
