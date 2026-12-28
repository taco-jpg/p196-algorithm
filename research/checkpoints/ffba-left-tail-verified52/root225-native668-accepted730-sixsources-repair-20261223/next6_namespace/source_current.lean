import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtySixThirtyEightTenThirteenSevenSixFollowingSources

/-! SAME next6 residual head restrictions from the actual reverse exit.
Whole traces and terminal4 maps are retained. SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion
open PhaseThirtyNinePrefixFilters
open PhaseThirtySixThirtyEightTenThirteenSevenActual
open PhaseThirtySixThirtyEightTenThirteenSevenSixFollowingSources
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseThirtySixNext6ResidualHeadRestrictions

def ResidualHeadChoices (c : Nat) (E : List Nat) : Prop :=
  (c=3 ∧ (E.headD 0=0 ∨ E.headD 0=1 ∨ E.headD 0=5 ∨ E.headD 0=6) ∧
    (E.headD 0=6 → exitCarry E.tail.reverse 1=0)) ∨
  (c=7 ∧ (E.headD 0=9 ∨ E.headD 0=10 ∨ E.headD 0=11 ∨
    E.headD 0=14 ∨ E.headD 0=15 ∨ E.headD 0=16) ∧
    (E.headD 0=14 → exitCarry E.tail.reverse 1=1) ∧
    (E.headD 0=16 → exitCarry E.tail.reverse 1=0))

theorem residual_head_restrictions
    (E Z D : List Nat) (c w : Nat) (hE : bounded E) (hZ : bounded Z)
    (hEne : E≠[]) (hDne : D≠[])
    (hRows : (c=3 ∧ w=6 ∧ exitCarry E.reverse 1=0) ∨
      (c=7 ∧ w=15 ∧ exitCarry E.reverse 1=1))
    (hZword : Z=aligned E 0 1) (hDr : exitCarry D.reverse 0=0)
    (hMap : D++[4]=phase36Scan Z ((w+1)/10)
      ((w+exitCarry Z.reverse 0)%10)) :
    D++[4]=phase36Scan Z ((w+1)/10) ((w+exitCarry Z.reverse 0)%10) ∧
    ResidualHeadChoices c E := by
  refine ⟨hMap,?_⟩
  obtain ⟨e,B,rfl⟩ := List.exists_cons_of_ne_nil hEne
  obtain ⟨d,T,rfl⟩ := List.exists_cons_of_ne_nil hDne
  have he : e≤18 := hE e List.mem_cons_self
  have hB : bounded B := fun x hx => hE x (List.mem_cons_of_mem e hx)
  have hr : exitCarry B.reverse 1≤1 :=
    exit_bound B.reverse 1 (by decide)
      (fun x hx => hB x (List.mem_reverse.mp hx))
  let z := e%10+(e+exitCarry B.reverse 1)%10
  let F := aligned B (e/10) 1
  have hZshape : Z=z::F := by
    simpa only [aligned_cons,Nat.add_zero,z,F] using hZword
  have hz : z≤18 := hZ z (by rw [hZshape]; exact List.mem_cons_self)
  have hF : bounded F := fun x hx => hZ x
    (by rw [hZshape]; exact List.mem_cons_of_mem z hx)
  have hs : exitCarry F.reverse 0≤1 :=
    exit_bound F.reverse 0 (by decide)
      (fun x hx => hF x (List.mem_reverse.mp hx))
  have hzEq : z=e%10+(e+exitCarry B.reverse 1)%10 := rfl
  have hDr' : (d+exitCarry T.reverse 0)/10=0 := by
    simpa only [List.reverse_cons,exit_append,exitCarry] using hDr
  have hd : d≤9 := by omega
  have hHead : d=(z+((w+1)/10))%10+
      ((w+(z+exitCarry F.reverse 0)/10)%10) := by
    simpa only [hZshape,phase36_scan_cons,List.cons_append,List.headD_cons,
      List.reverse_cons,exit_append,exitCarry] using
        congrArg (fun L : List Nat => L.headD 0) hMap
  change (c=3 ∧ (e=0 ∨ e=1 ∨ e=5 ∨ e=6) ∧
      (e=6 → exitCarry B.reverse 1=0)) ∨
    (c=7 ∧ (e=9 ∨ e=10 ∨ e=11 ∨ e=14 ∨ e=15 ∨ e=16) ∧
      (e=14 → exitCarry B.reverse 1=1) ∧
      (e=16 → exitCarry B.reverse 1=0))
  rcases hRows with ⟨hc,hw,hEr⟩ | ⟨hc,hw,hEr⟩
  · have hEr' : (e+exitCarry B.reverse 1)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hEr
    have hHead' : d=z%10+((6+(z+exitCarry F.reverse 0)/10)%10) := by
      simpa only [hw,Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero] using hHead
    left
    exact ⟨hc,by omega,by intro h6; omega⟩
  · have hEr' : (e+exitCarry B.reverse 1)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hEr
    have hHead' : d=(z+1)%10+((15+(z+exitCarry F.reverse 0)/10)%10) := by
      simpa only [hw,Nat.reduceAdd,Nat.reduceDiv] using hHead
    right
    exact ⟨hc,by omega,by intro h14; omega,by intro h16; omega⟩

abbrev SevenSixResidualHeadTrace (Q : Nat → List Nat) (W : List Nat) : Prop :=
  SevenSixSourceSixteenFollowingTrace Q W ∧
    ResidualHeadChoices (((Q 35).drop 6).headD 0) ((Q 35).drop 7)

theorem phase39_seven_six_actual_residual_heads
    (Q : Nat → List Nat) (W : List Nat)
    (hKeep : SevenEarlierActualTrace Q 6 W) :
    SevenSixResidualHeadTrace Q W := by
  have hWhole := phase39_seven_six_actual_following_sources Q W hKeep
  refine ⟨hWhole,?_⟩
  obtain ⟨hSaved,c,w,E,Z,D1,A,hE,hZ,hD1,hA,hEne,hD1ne,
    h35,h36,h37,h38,hEf,hD1r,hD1f,hZword,hAword,hRows,hTail,hW,hSmall⟩ := hWhole
  have hNew := (residual_head_restrictions E Z D1 c w
    hE hZ hEne hD1ne hRows hZword hD1r hTail).2
  rw [h35]
  change ResidualHeadChoices c E
  exact hNew

theorem returning_phase39_seven_six_residual_heads
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) (W : List Nat)
    (hPrefix : Q 39=11::6::10::13::7::6::W) :
    SevenSixResidualHeadTrace Q W := by
  exact phase39_seven_six_actual_residual_heads Q W
    (returning_phase39_ten_thirteen_seven_actual Q h 6 W (Or.inr rfl) hPrefix)

#print axioms residual_head_restrictions
#print axioms phase39_seven_six_actual_residual_heads
#print axioms returning_phase39_seven_six_residual_heads

end PhaseThirtySixNext6ResidualHeadRestrictions
end UniformCapLeftTailDynamics
