import P196.NeutralNineCap.EightBulkFourteenThirteenOpeningProfile
import P196.NeutralNineCap.EightBulkFourteenThirteenCarryOneLift

/-! The original (14,13) return keeps both phase3 carry branches.
Its carry1 branch has a genuine original predecessor18 and exact inner
prefix carries0,1,0; no hypothetical suffix witness is substituted. -/
namespace NeutralNineCap.EightBulkFourteenThirteenInnerProfile
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def RootProfile (R : Nat → List Nat) (P : List Nat) : Prop :=
  ∃ U1 U2 T Q5 Q7 Q8 P9 : List Nat, ∃ j : Nat,
    j≤1 ∧
    word 1++R 1=U1++[9,10,8,3,6,10,10,6,5] ∧ exitCarry U1 0=1 ∧
    U1=window P 1 1 [4+exitCarry P 1] [9] [] ∧
    word 2++R 2=U2++[0,1,17,6,13,1,1,13,10] ∧ U2=aligned U1 0 1 ∧
    word 3++R 3=T++[1,9,14,10,5,2,5,5] ∧ exitCarry T 0=j ∧
    T=window U2 1 0 [exitCarry U2 1] [9] [] ∧
    word 5++R 5=Q5++[12+j,18,10,3,6,5,2] ∧ exitCarry Q5 0=0 ∧
    word 7++R 7=Q7++[14+2*j,10,8,10,4,5] ∧ exitCarry Q7 (lowInAt 0 7)=1 ∧
    word 8++R 8=Q8++[10+4*j,1,18,0,9,10,10] ∧
    word 9++R 9=P9++[2+4*j,10,9,10,0,2] ∧ exitCarry P9 (lowInAt 0 9)=j ∧
    (j=0 ∨ (j=1 ∧ EightBulkFourteenThirteenCarryOneLift.InnerProfile P U1 U2 T))

private theorem original_prefix_nonempty (R P : List Nat)
    (h : word 0++R=P++[14,13,6,11,10,5,5,5,1,4]) : P≠[] := by
  intro hp
  have hh := congrArg (fun L : List Nat => L.headD 0) h
  have hn : (0:Nat)=14 := by
    simpa [hp,word,shift,EightBulkRotation.phase] using hh
  exact (by decide : (0:Nat)≠14) hn

theorem returning_full_fourteen_thirteen_inner_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat)
    (hroot : word 0++R 0=P++[14,13,6,11,10,5,5,5,1,4]) :
    RootProfile R P := by
  obtain ⟨U1,U2,T,Q5,Q7,Q8,P9,j,hj,h1,hc1,hU1,h2,hU2,h3,hc3,hT,
    h5,hc5,h7,hc7,h8,h9,hc9⟩ :=
    EightBulkFourteenThirteenOpeningProfile.returning_full_fourteen_thirteen_opening_profile
      k R hk h P hroot
  have hcases : j=0 ∨ (j=1 ∧ EightBulkFourteenThirteenCarryOneLift.InnerProfile P U1 U2 T) := by
    have hbit : j=0 ∨ j=1 := by omega
    rcases hbit with hj0|hj1
    · exact Or.inl hj0
    · apply Or.inr
      refine ⟨hj1,?_⟩
      let X : Nat → List Nat := fun t => word t++R t
      let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
      have hW : OpeningWindows X C (fun _ => 9) :=
        existingSevenTailOpeningWindows k R hk h
      have hP : bounded P := by
        intro a ha
        apply hW.source_bounded 0 (by decide) a
        rw [hroot]
        exact List.mem_append_left [14,13,6,11,10,5,5,5,1,4] ha
      have hPne := original_prefix_nonempty (R 0) P hroot
      have hTone : exitCarry T 0=1 := hc3.trans hj1
      have hrow5 : X 5=Q5++[13,18,10,3,6,5,2] := by
        simpa only [X,hj1,Nat.reduceAdd] using h5
      exact EightBulkFourteenThirteenCarryOneLift.fourteen_thirteen_carry_one_lift
        X C (fun _ => 9) hW P U1 U2 T Q5
        (by rfl) (by rfl) (by rfl) (by rfl) hP hPne
        hU1 h1 hc1 hU2 h2 hT h3 hTone hrow5 hc5
  exact ⟨U1,U2,T,Q5,Q7,Q8,P9,j,hj,h1,hc1,hU1,h2,hU2,h3,hc3,hT,
    h5,hc5,h7,hc7,h8,h9,hc9,hcases⟩

theorem returning_cap_fourteen_thirteen_inner_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : R 0=P++[14,13,6,11,10,5,5,5,1,4]) :
    RootProfile R (word 0++P) := by
  have hfull : word 0++R 0=(word 0++P)++[14,13,6,11,10,5,5,5,1,4] := by
    rw [hroot,List.append_assoc]
  exact returning_full_fourteen_thirteen_inner_profile k R hk h (word 0++P) hfull

#print axioms returning_full_fourteen_thirteen_inner_profile
#print axioms returning_cap_fourteen_thirteen_inner_profile
end NeutralNineCap.EightBulkFourteenThirteenInnerProfile
