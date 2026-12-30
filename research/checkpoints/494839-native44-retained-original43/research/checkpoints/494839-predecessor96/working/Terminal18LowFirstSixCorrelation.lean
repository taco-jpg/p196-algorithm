import P196.W20ScalarT240.Terminal18HighFirstSix
import P196.W20ScalarT240.Terminal16LowFirstSix

namespace W20ScalarT240.Terminal18LowFirstSixCorrelation
open ExceptionalPrefix PrefixWindow45 JointChargeSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

theorem caps_phase18_low_first_six_correlation
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw7 : 7≤width)
    (R A B : Nat) (hR : R=8 ∨ R=17)
    (hA : A=3 ∨ A=12) (hB : B=3 ∨ B=12)
    (h20 : (rows.getD (b+20) []).take 3=[12,15,9])
    (h19 : (rows.getD (b+19) []).take 3=[6,7,9])
    (h18 : (rows.getD (b+18) []).take 6=[1,15,12,R,A,B]) :
    ((rows.getD (b+18) []).take 6=[1,15,12,8,12,12] ∧
      (rows.getD (b+17) []).take 6=[10,7,6,4,6,6] ∧
      highCarry (b+17) (rows.getD (b+17) []) 4=0 ∧
      highCarry (b+17) (rows.getD (b+17) []) 5=0 ∧
      highCarry (b+17) (rows.getD (b+17) []) 6=0 ∧
      ((rows.getD (b+16) []).getD 5 0=3 ∨ (rows.getD (b+16) []).getD 5 0=12) ∧
      ((rows.getD (b+16) []).getD 6 0=3 ∨ (rows.getD (b+16) []).getD 6 0=12)) ∨
    ((rows.getD (b+18) []).take 6=[1,15,12,17,3,3] ∧
      (rows.getD (b+17) []).take 6=[10,7,6,8,11,11] ∧
      highCarry (b+17) (rows.getD (b+17) []) 4=1 ∧
      highCarry (b+17) (rows.getD (b+17) []) 5=1 ∧
      highCarry (b+17) (rows.getD (b+17) []) 6=0 ∧
      ((rows.getD (b+16) []).getD 5 0=4 ∨ (rows.getD (b+16) []).getD 5 0=13) ∧
      ((rows.getD (b+16) []).getD 6 0=7 ∨ (rows.getD (b+16) []).getD 6 0=16)) := by
  let a (s i : Nat) := (rows.getD (b+s) []).getD i 0
  have p18four : (rows.getD (b+18) []).take 4=[1,15,12,R] := by
    simpa only [List.take_take] using congrArg (fun P : List Nat => P.take 4) h18
  have profile := Terminal16To18LowProfiles.caps_phase16_to18_low_profiles
    width rows hc b hb R hR h20 h19 p18four
  rcases profile with ⟨h16,hP,hX,hR16,low | high⟩
  · rcases low with ⟨h17,h174,hRfixed,hS⟩
    have h18fixed : (rows.getD (b+18) []).take 6=[1,15,12,8,A,B] := by
      simpa only [hRfixed] using h18
    have result := Terminal16LowFirstSix.caps_phase16_low_first_six
      width rows hc b hb hw7 (a 16 1) (a 16 2) (a 16 3) (a 16 4) A B
      hP hX hR16 hS hA hB h16 h17 h174 h18fixed
    rcases result with ⟨hAfixed,hBfixed,p17,h175,h176,x16,y16⟩
    apply Or.inl
    refine ⟨?_,p17,h174,h175,h176,x16,y16⟩
    simpa only [hRfixed,hAfixed,hBfixed] using h18
  · rcases high with ⟨h17,h174,hRfixed,hS⟩
    have h18fixed : (rows.getD (b+18) []).take 6=[1,15,12,17,A,B] := by
      simpa only [hRfixed] using h18
    have result := Terminal18HighFirstSix.caps_phase16_high_first_six
      width rows hc b hb hw7 (a 16 1) (a 16 2) (a 16 3) (a 16 4) A B
      hP hX hR16 hS hA hB h16 h17 h174 h18fixed
    rcases result with ⟨hAfixed,hBfixed,p17,h175,h176,x16,y16⟩
    apply Or.inr
    refine ⟨?_,p17,h174,h175,h176,x16,y16⟩
    simpa only [hRfixed,hAfixed,hBfixed] using h18

#print axioms caps_phase18_low_first_six_correlation
end W20ScalarT240.Terminal18LowFirstSixCorrelation
