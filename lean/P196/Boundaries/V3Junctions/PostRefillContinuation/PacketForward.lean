import P196.Boundaries.V3Junctions.PostRefillContinuation.Absorption

/-! The coupled canonical packet under the actual next prefix pair.
Both new inlet values are normalizations of the complete finite prefix.
The resulting suffix is source-derived, not a selected temporal itinerary. -/
namespace V3PostRefillContinuation.PacketForward
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel
open V3ComplementBuffer.Transport V3ComplementBuffer.Buffer
open V3ComplementBuffer.Boundary V3RefillFibre.Suffix
open V3PostRefillContinuation.LeftPacket
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def packet (c : Nat) : List Nat := [9*(1-c),13+c,8,8]

def firstStem (t : Nat) (P : List Nat) (c : Nat) : List Nat :=
  stem t P (9*(1-c))

def pairPrefix (t : Nat) (P : List Nat) (c : Nat) : List Nat :=
  leftOdd (t+1) (firstStem t P c) 0

def pairHead (t : Nat) (P : List Nat) (c : Nat) : Nat :=
  if c=0 then 7+2*lowCarry t P+lowCarry (t+1) (firstStem t P c)
  else 11+lowCarry (t+1) (firstStem t P c)

private theorem low_le (t : Nat) (P : List Nat) (hP : ∀ v ∈ P, v≤18) :
    lowCarry t P≤1 :=
  norm_carry_le_one 10 (by decide) P _ hP (background_hyp t P hP).cU_le

private theorem odd_bound (t d : Nat) (P : List Nat) : ∀ v ∈ leftOdd t P d, v≤18 := by
  apply Agent2Exterior.zip_digit_bound
  · intro v hv; have h := norm_digit_lt 10 (by decide) P _ v hv; omega
  · intro v hv; have h := norm_digit_lt 10 (by decide) P.reverse d v (List.mem_reverse.mp hv); omega

private theorem stem_bound (t : Nat) (P : List Nat) (z : Nat) : ∀ v ∈ stem t P z, v≤18 := by
  intro v hv
  apply V3NeutralChannel.Recharge.leftPrefix_bounded t (P++[z]) ((buffer t).headD 0) v
  change v ∈ middle t (P++[z])
  rw [middle_suffix]
  exact List.mem_append_left _ hv

private theorem middle_zero (t : Nat) (P : List Nat)
    (ht : t%6=0) (hP : ∀ v ∈ P, v≤18) :
    middle t (P++packet 0)=stem t P 9++[3+lowCarry t P,12,16,13] := by
  have hc := low_le t P hP
  have hb : buffer t=[14,8,8] := by
    simp [buffer,dual,V3ComplementBuffer.Transport.flip,V,ht,N76AssemblyMod11.innerBands]
  have hlen : ((norm 10 P (mwcU 10 (B t) (U t))).1++[(9+lowCarry t P)%10]).length=
      ((norm 10 (U t).reverse (norm 10 P.reverse 1).2).1.headD 0::
        (norm 10 P.reverse 1).1.reverse).length := by simp [norm_length,Nat.add_comm]
  have hz := List.zipWith_append (f:=fun a b : Nat => a+b)
    (l₁':=[3+lowCarry t P,9,8,4]) (l₂':=[0,3,8,9]) hlen
  rcases (show lowCarry t P=0 ∨ lowCarry t P=1 by omega) with h | h
  all_goals
    change (norm 10 P (mwcU 10 (B t) (U t))).2=_ at h
    simpa [middle,V3NeutralChannel.Recharge.leftPrefix,stem,packet,hb,lowCarry,
      norm_append,norm_cons,norm_nil,List.reverse_append,List.reverse_cons,
      List.append_assoc,h,Nat.add_assoc] using hz

private theorem middle_one (t : Nat) (P : List Nat)
    (ht : t%6=0) (hP : ∀ v ∈ P, v≤18) :
    middle t (P++packet 1)=stem t P 0++[5,13,16,13] := by
  have hc := low_le t P hP
  have hb : buffer t=[14,8,8] := by
    simp [buffer,dual,V3ComplementBuffer.Transport.flip,V,ht,N76AssemblyMod11.innerBands]
  have hlen : ((norm 10 P (mwcU 10 (B t) (U t))).1++[lowCarry t P]).length=
      ((norm 10 (U t).reverse (norm 10 P.reverse 0).2).1.headD 0::
        (norm 10 P.reverse 0).1.reverse).length := by simp [norm_length,Nat.add_comm]
  have hz := List.zipWith_append (f:=fun a b : Nat => a+b)
    (l₁':=[4,9,8,4]) (l₂':=[1,4,8,9]) hlen
  rcases (show lowCarry t P=0 ∨ lowCarry t P=1 by omega) with h | h
  all_goals
    change (norm 10 P (mwcU 10 (B t) (U t))).2=_ at h
    simpa [middle,V3NeutralChannel.Recharge.leftPrefix,stem,packet,hb,lowCarry,
      norm_append,norm_cons,norm_nil,List.reverse_append,List.reverse_cons,
      List.append_assoc,h,Nat.add_assoc] using hz

private theorem odd_zero (t e : Nat) (P : List Nat)
    (he : e≤1) (hP : ∀ v ∈ P, v≤18) :
    leftOdd t (P++[3+e,12,16,13]) 1=
      leftOdd t P 0++[7+2*e+lowCarry t P,5,14,8] := by
  have hc := low_le t P hP
  have hz := List.zipWith_append (f:=fun a b : Nat => a+b)
    (l₁:=(norm 10 P (mwcU 10 (B t) (U t))).1)
    (l₂:=(norm 10 P.reverse 0).1.reverse)
    (l₁':=[3+e+lowCarry t P,2,7,4]) (l₂':=[4+e,3,7,4]) (by simp [norm_length])
  rcases (show e=0 ∨ e=1 by omega) with rfl | rfl
  all_goals
    rcases (show lowCarry t P=0 ∨ lowCarry t P=1 by omega) with h | h
    all_goals
      change (norm 10 P (mwcU 10 (B t) (U t))).2=_ at h
      simpa [leftOdd,lowCarry,norm_append,norm_cons,norm_nil,
        List.reverse_append,List.reverse_cons,h,Nat.add_assoc] using hz

private theorem odd_one (t : Nat) (P : List Nat) (hP : ∀ v ∈ P, v≤18) :
    leftOdd t (P++[5,13,16,13]) 1=
      leftOdd t P 0++[11+lowCarry t P,7,14,8] := by
  have hc := low_le t P hP
  have hz := List.zipWith_append (f:=fun a b : Nat => a+b)
    (l₁:=(norm 10 P (mwcU 10 (B t) (U t))).1)
    (l₂:=(norm 10 P.reverse 0).1.reverse)
    (l₁':=[5+lowCarry t P,3,7,4]) (l₂':=[6,4,7,4]) (by simp [norm_length])
  rcases (show lowCarry t P=0 ∨ lowCarry t P=1 by omega) with h | h
  all_goals
    change (norm 10 P (mwcU 10 (B t) (U t))).2=_ at h
    simpa [leftOdd,lowCarry,norm_append,norm_cons,norm_nil,
      List.reverse_append,List.reverse_cons,h,Nat.add_assoc] using hz

/-- The source bit controls the entire later packet, while its first
coefficient retains both actual prefix exits. No inlet history is chosen. -/
theorem packet_pair_shape (t c : Nat) (P : List Nat)
    (ht : t%6=0) (hc : c≤1) (hP : ∀ v ∈ P, v≤18) :
    advance t (P++packet c)=
      pairPrefix t P c++[pairHead t P c,5+2*c,14,8] ∧
    pairHead t P c≤12 := by
  have he := low_le t P hP
  have hf : lowCarry (t+1) (firstStem t P c)≤1 := low_le _ _ (stem_bound _ _ _)
  rcases (show c=0 ∨ c=1 by omega) with rfl | rfl
  · constructor
    · unfold advance
      rw [middle_zero t P ht hP,odd_zero (t+1) (lowCarry t P) _ he (stem_bound _ _ _)]
      simp [pairPrefix,pairHead,firstStem]
    · simp only [pairHead,if_true] at ⊢
      omega
  · constructor
    · unfold advance
      rw [middle_one t P ht hP,odd_one (t+1) _ (stem_bound _ _ _)]
      simp [pairPrefix,pairHead,firstStem]
    · simp only [pairHead,Nat.one_ne_zero,if_false] at ⊢
      omega

/-- The previous exact canonical source supplies this packet directly.
This is a prefix identity; the complete next odd edge still needs its
actual LEFT port, supplied separately from the RIGHT-cap calculation. -/
theorem reached_packet_pair (t : Nat) (P : List Nat)
    (ht : t%6=0) (hP : ∀ v ∈ P, v≤18) :
    advance (t+6) (nextPrefix t P)=
      pairPrefix (t+6) (carriedPrefix t P) (carriedBit t P)++
        [pairHead (t+6) (carriedPrefix t P) (carriedBit t P),
          5+2*carriedBit t P,14,8] := by
  have hs := canonical_source_packet t P ht hP
  rw [hs.2.2]
  exact (packet_pair_shape (t+6) (carriedBit t P) (carriedPrefix t P)
    (by omega) hs.1 (odd_bound _ _ _)).1

#print axioms packet_pair_shape
#print axioms reached_packet_pair
end V3PostRefillContinuation.PacketForward
