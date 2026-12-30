import P196.W20ScalarT240.Terminal20ThreeThreeFourteenTail
import P196.W20ScalarT240.Terminal18LowFirstSixCorrelation

namespace W20ScalarT240.Terminal20ThreeThreeEarlierProfiles
open ExceptionalPrefix PrefixWindow45 JointChargeSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

theorem caps_phase20_three_three_earlier_profiles
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h20 : (rows.getD (b+20) []).take 4=[12,15,9,3])
    (hA : (rows.getD (b+20) []).getD 4 0=3)
    (hB : (rows.getD (b+20) []).getD 5 0=5 ∨
      (rows.getD (b+20) []).getD 5 0=14)
    (hC : (rows.getD (b+20) []).getD 6 0=2 ∨
      (rows.getD (b+20) []).getD 6 0=11)
    (hD : (rows.getD (b+20) []).getD 7 0=7 ∨
      (rows.getD (b+20) []).getD 7 0=16) :
    let Q (s : Nat) := rows.getD (b+s) []
    8≤width ∧ (Q 20).take 8=[12,15,9,3,3,14,2,16] ∧
    (Q 19).take 8=[6,7,9,11,11,6,11,7] ∧
    highCarry (b+19) (Q 19) 4=1 ∧ highCarry (b+19) (Q 19) 5=0 ∧
    highCarry (b+19) (Q 19) 6=1 ∧ highCarry (b+19) (Q 19) 7=0 ∧
    highCarry (b+19) (Q 19) 8=1 ∧
    highCarry (b+18) (Q 18) 8=0 ∧ lowCarry (b+18) (Q 18) 8=1 ∧
    (((Q 18).take 8=[1,15,12,8,12,12,17,9] ∧
      (Q 17).take 6=[10,7,6,4,6,6] ∧
      highCarry (b+17) (Q 17) 4=0 ∧ highCarry (b+17) (Q 17) 5=0 ∧
      highCarry (b+17) (Q 17) 6=0 ∧
      ((Q 16).getD 5 0=3 ∨ (Q 16).getD 5 0=12) ∧
      ((Q 16).getD 6 0=3 ∨ (Q 16).getD 6 0=12)) ∨
     ((Q 18).take 8=[1,15,12,17,3,3,17,9] ∧
      (Q 17).take 6=[10,7,6,8,11,11] ∧
      highCarry (b+17) (Q 17) 4=1 ∧ highCarry (b+17) (Q 17) 5=1 ∧
      highCarry (b+17) (Q 17) 6=0 ∧
      ((Q 16).getD 5 0=4 ∨ (Q 16).getD 5 0=13) ∧
      ((Q 16).getD 6 0=7 ∨ (Q 16).getD 6 0=16))) := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  have tail := Terminal20ThreeThreeFourteenTail.caps_phase20_three_three_five_fourteen_tail
    width rows hc b hb h20 hA hB hC hD
  rcases tail with ⟨hw8,p20,p19,c194,c195,c196,c197,c198,p18,hR,hA18,hB18,h188,l188⟩
  change (Q 18).take 8=[1,15,12,a 18 3,a 18 4,a 18 5,17,9] at p18
  have p20three : (Q 20).take 3=[12,15,9] := by
    simpa only [List.take_take] using congrArg (fun P : List Nat => P.take 3) p20
  have p19three : (Q 19).take 3=[6,7,9] := by
    simpa only [List.take_take] using congrArg (fun P : List Nat => P.take 3) p19
  have p18six : (Q 18).take 6=[1,15,12,a 18 3,a 18 4,a 18 5] := by
    simpa only [List.take_take] using congrArg (fun P : List Nat => P.take 6) p18
  have correlation := Terminal18LowFirstSixCorrelation.caps_phase18_low_first_six_correlation
    width rows hc b hb (Nat.le_trans (by decide : 7≤8) hw8)
    (a 18 3) (a 18 4) (a 18 5) hR hA18 hB18 p20three p19three p18six
  refine ⟨hw8,p20,p19,c194,c195,c196,c197,c198,h188,l188,?_⟩
  rcases correlation with low | high
  · rcases low with ⟨p18fixed,p17,h174,h175,h176,x16,y16⟩
    have eq := p18six.symm.trans p18fixed
    have rfix : a 18 3=8 := congrArg (fun P : List Nat => P.getD 3 0) eq
    have afix : a 18 4=12 := congrArg (fun P : List Nat => P.getD 4 0) eq
    have bfix : a 18 5=12 := congrArg (fun P : List Nat => P.getD 5 0) eq
    apply Or.inl
    refine ⟨?_,p17,h174,h175,h176,x16,y16⟩
    simpa only [rfix,afix,bfix] using p18
  · rcases high with ⟨p18fixed,p17,h174,h175,h176,x16,y16⟩
    have eq := p18six.symm.trans p18fixed
    have rfix : a 18 3=17 := congrArg (fun P : List Nat => P.getD 3 0) eq
    have afix : a 18 4=3 := congrArg (fun P : List Nat => P.getD 4 0) eq
    have bfix : a 18 5=3 := congrArg (fun P : List Nat => P.getD 5 0) eq
    apply Or.inr
    refine ⟨?_,p17,h174,h175,h176,x16,y16⟩
    simpa only [rfix,afix,bfix] using p18

#print axioms caps_phase20_three_three_earlier_profiles
end W20ScalarT240.Terminal20ThreeThreeEarlierProfiles
