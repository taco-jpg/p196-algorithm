import P196.NeutralNineCap.EightBulkFourteenThirteenInnerProfile
import P196.NeutralNineCap.EightBulkFourteenThirteenEighteenObstruction
import P196.NeutralNineCap.EightBulkClosingSmallPairPredecessors
import P196.NeutralNineCap.EightBulkSixElevenTenThreeFivesClosing

/-! The original (14,13) opening/closing intersection excludes the
retained phase3 carry1 alternative. Every displayed row is the same
original return; its phase9 predecessor is consequently2 with carry0. -/
namespace NeutralNineCap.EightBulkFourteenThirteenCarryZero
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
open NeutralNineCap.EightBulkSixElevenTenThreeFivesClosing

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def ZeroProfile (R : Nat → List Nat) (P : List Nat) : Prop :=
  ∃ U1 U2 T Q5 Q7 Q8 P9 : List Nat,
    word 1++R 1=U1++[9,10,8,3,6,10,10,6,5] ∧ exitCarry U1 0=1 ∧
    U1=window P 1 1 [4+exitCarry P 1] [9] [] ∧
    word 2++R 2=U2++[0,1,17,6,13,1,1,13,10] ∧ U2=aligned U1 0 1 ∧
    word 3++R 3=T++[1,9,14,10,5,2,5,5] ∧ exitCarry T 0=0 ∧
    T=window U2 1 0 [exitCarry U2 1] [9] [] ∧
    word 5++R 5=Q5++[12,18,10,3,6,5,2] ∧ exitCarry Q5 0=0 ∧
    word 7++R 7=Q7++[14,10,8,10,4,5] ∧ exitCarry Q7 (lowInAt 0 7)=1 ∧
    word 8++R 8=Q8++[10,1,18,0,9,10,10] ∧
    word 9++R 9=P9++[2,10,9,10,0,2] ∧ exitCarry P9 (lowInAt 0 9)=0

private theorem original_inner_nonempty (R Q : List Nat)
    (h : word 0++R=Q++[18,14,13,6,11,10,5,5,5,1,4]) : Q≠[] := by
  intro hq
  have hh := congrArg (fun L : List Nat => L.headD 0) h
  rw [hq] at hh
  change (0:Nat)=18 at hh
  exact (by decide : (0:Nat)≠18) hh

private theorem fourteen_inner (z c T d : Nat)
    (h : EightBulkClosingSmallPairPredecessors.InnerOptions z c T d 14 13) :
    T=7 ∧ d=0 ∧ (z=0 ∨ (z=9 ∧ c=1)) := by
  rcases h with h13|h0|h9|h14
  · exact ⟨h13.2.2.1,by omega,h13.2.2.2.2⟩
  · exact False.elim ((by decide : (13:Nat)≠18) h0.1)
  · exact False.elim ((by decide : (13:Nat)≠18) h9.1)
  · exact False.elim ((by decide : (13:Nat)≠18) h14.1)

private theorem actual_inner_profile_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P U1 U2 T : List Nat)
    (hroot : word 0++R 0=P++[14,13,6,11,10,5,5,5,1,4])
    (hinner : EightBulkFourteenThirteenCarryOneLift.InnerProfile P U1 U2 T) : False := by
  obtain ⟨Q,S1,_S2,_S3,hP18,hQb,_hPone,_hU1,hS1zero,hS1exact,
    _hU2,_hS2exact,_hS2one,_hT,_hS3exact,_hS3zero⟩ := hinner
  have hfull18 : word 0++R 0=Q++[18,14,13,6,11,10,5,5,5,1,4] := by
    simpa only [hP18,List.append_assoc,List.cons_append,List.nil_append] using hroot
  have hQne := original_inner_nonempty (R 0) Q hfull18
  obtain ⟨V,q,hQsplit,hq⟩ :=
    EightBulkFourteenThirteenEighteenObstruction.opening_predecessor_at_most_nine
      Q S1 hQb hQne hS1exact hS1zero
  have hroot6 : word 0++R 0=(P++[14,13])++[6,11,10,5,5,5,1,4] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hroot
  obtain ⟨W,L,_t,_ht,hWrow,hWone,hLrow,hLzero,hwindow,haligned,hlen⟩ :=
    returning_full_six_eleven_closing k R hk h (P++[14,13]) hroot6
  obtain ⟨hXb,hYb,_,_,_⟩ := existingOddTenActualClosingWindows k R hk h
  have hWb : bounded W := fun a ha => hXb a (by
    rw [hWrow]
    exact List.mem_append_left _ ha)
  have hLb : bounded L := fun a ha => hYb a (by
    rw [hLrow]
    exact List.mem_append_left _ ha)
  have hlen2 : W.length=P.length+2 := by
    simpa only [List.length_append,List.length_cons,List.length_nil,Nat.reduceAdd] using hlen
  have haligned2 : aligned L 0 1=([9]++P)++[14,13] := by
    simpa only [List.append_assoc] using haligned
  have hchoice : EightBulkClosingSmallPairPredecessors.TailChoice 14 13 :=
    Or.inl ⟨rfl,Or.inl rfl⟩
  have hclosing := EightBulkClosingSmallPairPredecessors.closing_small_pair_predecessors
    P W L 14 13 (highA 302) hchoice hWb hLb hlen2 hWone hLzero hwindow haligned2
  obtain ⟨Z,M,z,_w,A,_t2,_hW2,_hL2,hMwindow,hZlen,hZb,hMb,hA,_hwt,hopt⟩ := hclosing
  have hselect := fourteen_inner z (exitCarry Z 1) A (exitCarry M 0) hopt
  have hZne : Z≠[] := by
    intro hz
    have hh := hZlen
    simp only [hz,hP18,List.length_nil,List.length_append,List.length_cons,Nat.add_zero] at hh
    omega
  have hA18 : aligned M 0 0=([9]++Q)++[18] := by
    simpa only [hselect.1,Nat.reduceDiv,hP18,List.append_assoc] using hA
  exact EightBulkFourteenThirteenEighteenObstruction.closing_eighteen_small_predecessor_impossible
    Z M Q V z q (highA 302) hZb hMb hZne hMwindow hselect.2.1
    hselect.2.2 hA18 hQsplit hq

theorem returning_full_fourteen_thirteen_carry_zero
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat)
    (hroot : word 0++R 0=P++[14,13,6,11,10,5,5,5,1,4]) :
    ZeroProfile R P := by
  obtain ⟨U1,U2,T,Q5,Q7,Q8,P9,j,_hj,h1,hc1,hU1,h2,hU2,h3,hc3,hT,
    h5,hc5,h7,hc7,h8,h9,hc9,hcases⟩ :=
    EightBulkFourteenThirteenInnerProfile.returning_full_fourteen_thirteen_inner_profile
      k R hk h P hroot
  have hj0 : j=0 := by
    rcases hcases with hzero|⟨_hone,hinner⟩
    · exact hzero
    · exact False.elim (actual_inner_profile_impossible k R hk h P U1 U2 T hroot hinner)
  refine ⟨U1,U2,T,Q5,Q7,Q8,P9,h1,hc1,hU1,h2,hU2,h3,?_,hT,?_,hc5,?_,hc7,?_,?_,?_⟩
  · exact hc3.trans hj0
  · simpa only [hj0,Nat.add_zero] using h5
  · simpa only [hj0,Nat.mul_zero,Nat.add_zero] using h7
  · simpa only [hj0,Nat.mul_zero,Nat.add_zero] using h8
  · simpa only [hj0,Nat.mul_zero,Nat.add_zero] using h9
  · exact hc9.trans hj0

theorem returning_cap_fourteen_thirteen_carry_zero
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : R 0=P++[14,13,6,11,10,5,5,5,1,4]) :
    ZeroProfile R (word 0++P) := by
  have hfull : word 0++R 0=(word 0++P)++[14,13,6,11,10,5,5,5,1,4] := by
    rw [hroot,List.append_assoc]
  exact returning_full_fourteen_thirteen_carry_zero k R hk h (word 0++P) hfull

#print axioms returning_full_fourteen_thirteen_carry_zero
#print axioms returning_cap_fourteen_thirteen_carry_zero
end NeutralNineCap.EightBulkFourteenThirteenCarryZero
