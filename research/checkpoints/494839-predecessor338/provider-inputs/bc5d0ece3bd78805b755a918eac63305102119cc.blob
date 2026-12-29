import P196.W20ScalarT240.Terminal25TwoFiveLowExcludedActual
import P196.W20ScalarT240.Terminal25TwoSixLowExcludedActual

namespace W20ScalarT240.Terminal13TwelveSixReturnResidual
open ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hq : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun t : List Nat => t.getD i 0) hq
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

private theorem six_from_one (v z : Nat) (value : v=5+z) (one : z=1) :
    v=6 := by omega

private theorem seven_from_remaining (z p : Nat)
    (selected : Terminal25TwoFiveLowExcluded.FinalSelection z p)
    (blocked : z=1 → False) : z=2 ∧ p=8 := by
  rcases selected with six | seven
  · exact False.elim (blocked six.1)
  · exact seven

structure ActualProfile (rows : List (List Nat)) (base : Nat) (k11 : Fin 2) : Prop where
  prior : Terminal25TwoFiveLowExcluded.OriginalFinalProfile rows base k11
  classified : (rows.getD (base+25) []).take 6=[8,12,10,1,0,0] ∨
    ∃ z : Fin 3, ∃ a b c d : Fin 2,
      Terminal25TwoFiveLowExcluded.MiddleFinalProfile rows base z a b c d ∧
      z.val=2 ∧ (rows.getD (base+29) []).getD 4 0=8

theorem caps_original_return_residual
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (heighth : (rows.getD (base+13) []).getD 7 0=12)
    (hninth : (rows.getD (base+13) []).getD 8 0=6) :
    11≤width ∧ ActualProfile rows base k11 := by
  obtain ⟨hw,prior⟩ := Terminal25TwoFiveLowExcluded.caps_low11_phase13_twelve_six_two_cases
    width rows hc base hb k11 hentry hfifth hsixth hcut heighth hninth
  refine ⟨hw,{prior := prior,classified := ?_}⟩
  rcases prior.middle with zero | middle
  · exact Or.inl zero
  · obtain ⟨z,a,b,c,d,p⟩ := middle
    have blocked : z.val=1 → False := by
      intro hz
      have value := take_value _ _ 6 5 (by decide) p.prior.prior.prior.q25
      change (rows.getD (base+25) []).getD 5 0=5+z.val at value
      have six := six_from_one _ _ value hz
      exact Terminal25TwoSixLowExcluded.caps_low11_phase13_twelve_six_six_excluded
        width rows hc base hb k11 hentry hfifth hsixth hcut heighth hninth six
    have chosen := seven_from_remaining z.val _ p.selected blocked
    exact Or.inr ⟨z,a,b,c,d,p,chosen.1,chosen.2⟩

theorem caps_original_zero_or_seven
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (heighth : (rows.getD (base+13) []).getD 7 0=12)
    (hninth : (rows.getD (base+13) []).getD 8 0=6) :
    11≤width ∧ ActualProfile rows base k11 ∧
    ((rows.getD (base+25) []).take 6=[8,12,10,1,0,0] ∨
      ((rows.getD (base+25) []).take 6=[8,12,10,1,1,7] ∧
       highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 6=1 ∧
       highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 6=0 ∧
       highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 5=1 ∧
       (rows.getD (base+29) []).getD 4 0=8 ∧
       (rows.getD (base+33) []).take 4=[10,1,2,11])) := by
  obtain ⟨hw,profile⟩ := caps_original_return_residual
    width rows hc base hb k11 hentry hfifth hsixth hcut heighth hninth
  refine ⟨hw,profile,?_⟩
  rcases profile.classified with zero | middle
  · exact Or.inl zero
  · obtain ⟨z,a,b,c,d,p,hz,p8⟩ := middle
    have q25 : (rows.getD (base+25) []).take 6=[8,12,10,1,1,7] := by
      simpa only [hz] using p.prior.prior.prior.q25
    have high25 : highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 6=1 :=
      p.prior.prior.prior.acut.symm.trans p.prior.prior.high25six
    have low27 : highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 6=0 :=
      p.prior.prior.prior.ccut.symm.trans p.prior.low27six
    have high := p.prior.prior.prior.high_branch p8
    exact Or.inr ⟨q25,high25,low27,high.1,p8,high.2.1⟩

#print axioms caps_original_return_residual
#print axioms caps_original_zero_or_seven
end W20ScalarT240.Terminal13TwelveSixReturnResidual
