import Lean
import P196.W20ScalarT240.Terminal57FiveSeventeenIncomingAlgebra
import P196.W20ScalarT240.Terminal57FiveIncoming54ConditionalActual
import P196.W20ScalarT240.Terminal57FiveHighWidthEight
import P196.W20ScalarT240.ShiftedColumnTrap
import P196.W20ScalarT240.ShiftedColumnDualTrap

namespace W20ScalarT240.Terminal57FiveSeventeenIncoming
open ExceptionalPrefix ColumnNormalization Terminal76Boundary ActualPrefixForward
open Terminal57FiveFourteenNineClosed
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

elab "p196FiveSeventeenIncomingEdge" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal55SevenFifthActual
    `W20ScalarT240.Terminal55SevenFifth.actual_edge)
private abbrev actual_edge := p196FiveSeventeenIncomingEdge

elab "p196FiveSeventeenIncomingPhaseLt" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal55SevenFifthActual
    `W20ScalarT240.Terminal55SevenFifth.phase_lt)
private abbrev phase_lt := p196FiveSeventeenIncomingPhaseLt

elab "p196FiveSeventeenIncomingForward" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal55SevenFifthActual
    `W20ScalarT240.Terminal55SevenFifth.actual_forward)
private abbrev actual_forward := p196FiveSeventeenIncomingForward

elab "p196FiveSeventeenIncomingValue" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal55SevenFifthActual
    `W20ScalarT240.Terminal55SevenFifth.take_value)
private abbrev take_value := p196FiveSeventeenIncomingValue

elab "p196FiveSeventeenIncomingTakeSucc" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal55SevenFifthActual
    `W20ScalarT240.Terminal55SevenFifth.take_succ_getD)
private abbrev take_succ_getD := p196FiveSeventeenIncomingTakeSucc

private theorem shifted54_context
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    edgeB width ((base+54)-1) (rows.getD (base+53) []) (rows.getD (base+54) [])=true ∧
    edgeB width (base+54) (rows.getD (base+54) []) (rows.getD (base+55) [])=true ∧
    clock ((base+54)-1)=0 ∧ advance ((base+54)-1)≠1 ∧
    clock (base+54)=1 ∧ advance (base+54)≠1 ∧
    (base+54+1)%240=base+55 := by
  have first := actual_edge width rows hc (base+53) (phase_lt base 53 hb (by decide))
  have second := actual_edge width rows hc (base+54) (phase_lt base 54 hb (by decide))
  have pred : (base+54)-1=base+53 := by omega
  have next53 : (base+53+1)%240=base+54 := by omega
  have next54 : (base+54+1)%240=base+55 := by omega
  rw [next53] at first
  rw [next54] at second
  have clocks : clock ((base+54)-1)=0 ∧ advance ((base+54)-1)≠1 ∧
      clock (base+54)=1 ∧ advance (base+54)≠1 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  exact ⟨by simpa only [pred] using first,second,clocks.1,clocks.2.1,
    clocks.2.2.1,clocks.2.2.2,next54⟩

/-- The conditional incoming54 witness binds the exact ordinary
shifted54 trap; the target55 cut5 remains an explicit same-row hypothesis. -/
theorem caps_phase55_nine_thirteen_high_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (entry55 : (rows.getD (base+55) []).take 5=[7,6,7,9,13])
    (cut55 : highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 5=1) :
    False := by
  have hw6 := Terminal55SevenFifth.caps_phase57_five_width_six
    width rows hc base hb hfive
  obtain ⟨j,x,p,y,a,incoming⟩ :=
    Terminal57FiveIncoming54Conditional.caps_phase57_five_incoming54_profile
      width rows hc base hb hfive
  have fourth := (take_value _ _ 6 3 (by decide) incoming.q55).symm.trans
    (take_value _ _ 5 3 (by decide) entry55)
  have fifth := (take_value _ _ 6 4 (by decide) incoming.q55).symm.trans
    (take_value _ _ 5 4 (by decide) entry55)
  have selected := nine_thirteen_source j x.val p.val y.val a.val
    (Nat.le_of_lt_succ x.isLt) (Nat.le_of_lt_succ p.isLt)
    (Nat.le_of_lt_succ y.isLt) (Nat.le_of_lt_succ a.isLt) fourth fifth
  have ports54 := edge_ports width (base+54) _ _
    (actual_edge width rows hc _ (phase_lt base 54 hb (by decide)))
  have h4 : 4<(rows.getD (base+54) []).length := by rw [ports54.1]; omega
  have h5 : 5<(rows.getD (base+54) []).length := by rw [ports54.1]; omega
  have link := highCarryAt_eq (rows.getD (base+54) []) (scalarCarry (base+54)) 5 h5
  have cut54 : highCarryAt (rows.getD (base+54) []) (scalarCarry (base+54)) 5=1 := by
    rw [←incoming.yval,←incoming.acut] at link
    exact link.trans selected.2.2
  have leftBound := ports54.2.2.2.1 0
  change leftLow (base+54) (cut (base+54))≤1 at leftBound
  let ell : Fin 2 := ⟨leftLow (base+54) (cut (base+54)),Nat.lt_succ_of_le leftBound⟩
  have low : lowCarryAt (rows.getD (base+54) [])
      (leftLow (base+54) (cut (base+54))) 5=0 := by
    have same := congrArg (fun q : List Nat => lowCarryAt q ell.val 5) incoming.q54
    have sameLow : lowCarryAt (rows.getD (base+54) []) ell.val 5=
        lowCarryAt (source54 j x.val p.val y.val) ell.val 5 := by
      simpa only [lowCarryAt,List.take_take] using same
    rw [selected.1,selected.2.1] at sameLow
    exact sameLow.trans (low_five j y ell)
  have fifth54 : (rows.getD (base+54) []).getD 4 0=9 :=
    incoming.pval.symm.trans selected.2.1
  have previous : highDigitAt (rows.getD (base+54) []) (scalarCarry (base+54)) 4=0 := by
    rw [highDigitAt_eq _ _ 4 h4,fifth54,cut54]
  obtain ⟨edge53,edge54,clock53,advance53,clock54,advance54,next⟩ :=
    shifted54_context width rows hc base hb
  exact ShiftedColumnTrap.shifted_no_trap width (base+54)
    (rows.getD (base+53) []) (rows.getD (base+54) []) (rows.getD (base+55) [])
    edge53 edge54 clock53 advance53 clock54 advance54 5 (by decide)
    (by omega) low cut54 (by simpa only [next] using cut55) previous

/-- The equality-four boundary uses the independent actual55 cut6, not its
previous cut5. The same source54 sixth9 gives the shifted54 dual trap. -/
theorem caps_phase55_fourteen_thirteen_four_zero_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (entry55 : (rows.getD (base+55) []).take 6=[7,6,7,14,13,4])
    (cut55 : highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 6=0) :
    False := by
  have hw6 := Terminal55SevenFifth.caps_phase57_five_width_six
    width rows hc base hb hfive
  obtain ⟨j,x,p,y,a,incoming⟩ :=
    Terminal57FiveIncoming54Conditional.caps_phase57_five_incoming54_profile
      width rows hc base hb hfive
  have fourth := (take_value _ _ 6 3 (by decide) incoming.q55).symm.trans
    (take_value _ _ 6 3 (by decide) entry55)
  have fifth := (take_value _ _ 6 4 (by decide) incoming.q55).symm.trans
    (take_value _ _ 6 4 (by decide) entry55)
  have sixth := (take_value _ _ 6 5 (by decide) incoming.q55).symm.trans
    (take_value _ _ 6 5 (by decide) entry55)
  have selected := fourteen_thirteen_source j x.val p.val y.val a.val
    (Nat.le_of_lt_succ x.isLt) (Nat.le_of_lt_succ p.isLt)
    (Nat.le_of_lt_succ y.isLt) (Nat.le_of_lt_succ a.isLt) fourth fifth
  have source := selected.2.2.2 sixth
  have ports54 := edge_ports width (base+54) _ _
    (actual_edge width rows hc _ (phase_lt base 54 hb (by decide)))
  have h5 : 5<(rows.getD (base+54) []).length := by rw [ports54.1]; omega
  have cut54 : highCarryAt (rows.getD (base+54) []) (scalarCarry (base+54)) 6=0 :=
    incoming.acut.symm.trans source.2.2
  have leftBound := ports54.2.2.2.1 0
  change leftLow (base+54) (cut (base+54))≤1 at leftBound
  let ell : Fin 2 := ⟨leftLow (base+54) (cut (base+54)),Nat.lt_succ_of_le leftBound⟩
  have low : lowCarryAt (rows.getD (base+54) [])
      (leftLow (base+54) (cut (base+54))) 6=1 := by
    have same := congrArg (fun q : List Nat => lowCarryAt q ell.val 6) incoming.q54
    have sameLow : lowCarryAt (rows.getD (base+54) []) ell.val 6=
        lowCarryAt (source54 j x.val p.val y.val) ell.val 6 := by
      simpa only [lowCarryAt,List.take_take] using same
    rw [source.1,source.2.1] at sameLow
    exact sameLow.trans (low_six j x.val selected.1 ell)
  have sixth54 : (rows.getD (base+54) []).getD 5 0=9 :=
    incoming.yval.symm.trans source.2.1
  have previous : highDigitAt (rows.getD (base+54) []) (scalarCarry (base+54)) 5=9 := by
    rw [highDigitAt_eq _ _ 5 h5,sixth54,cut54]
  obtain ⟨edge53,edge54,clock53,advance53,clock54,advance54,next⟩ :=
    shifted54_context width rows hc base hb
  exact ShiftedColumnDualTrap.shifted_no_dual_trap width (base+54)
    (rows.getD (base+53) []) (rows.getD (base+54) []) (rows.getD (base+55) [])
    edge53 edge54 clock53 advance53 clock54 advance54 6 (by decide)
    hw6 low cut54 (by simpa only [next] using cut55) previous

def Incoming54Cases (rows : List (List Nat)) (base : Nat) : Prop :=
  ∃ j : Fin 3, ∃ x p y : Fin 19, ∃ a : Fin 2,
    Terminal57FiveIncoming54Conditional.Incoming54Profile rows base j x p y a ∧
      (x.val=8 ∨ x.val=17) ∧ (p.val=5 ∨ p.val=14)

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (m y v z u r s k : Fin 19) (A B a b e alpha beta gamma : Fin 2) : Prop where
  prior : Terminal57FiveHighWidthEight.ActualProfile width rows base m y v z u r s k
    A B a b e alpha beta gamma
  earlier54 : Incoming54Cases rows base
  m_fourteen : m.val=14
  y_thirteen : y.val=13
  v_seven : v.val=7
  A_zero : A.val=0
  q55 : (rows.getD (base+55) []).take 6=[7,6,7,14,13,z.val]
  q56 : (rows.getD (base+56) []).take 6=[14,12,15,9,7,u.val]
  cut55_five : highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 5=0
  sixth55 : 5≤(rows.getD (base+55) []).getD 5 0 ∧
    (rows.getD (base+55) []).getD 5 0≤9
  sixth56 : (rows.getD (base+56) []).getD 5 0=9 ∨
    (11≤(rows.getD (base+56) []).getD 5 0 ∧
      (rows.getD (base+56) []).getD 5 0≤18)

/-- The original fourth17 caller retains the complete accepted width8 and
forward-join history. Its new predecessor restriction adds no original premise. -/
theorem caps_phase57_five_seventeen_incoming_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hseventeen : (rows.getD (base+57) []).getD 3 0=17) :
    ∃ m y v z u r s k : Fin 19, ∃ A B a b e alpha beta gamma : Fin 2,
      ActualProfile width rows base m y v z u r s k A B a b e alpha beta gamma := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,old⟩ :=
    Terminal57FiveHighWidthEight.caps_phase57_five_high_width_eight_profile
      width rows hc base hb hfive (Or.inr hseventeen)
  have six : Terminal55SevenSixth.ActualProfile rows base m y v z u A B a b e :=
    old.prior.prior.prior.prior
  have value : 10+v.val=10+7 := six.fourth_val.symm.trans hseventeen
  have vSeven : v.val=7 := Nat.add_left_cancel value
  have yThirteen : y.val=13 := by
    rcases six.seed.2 with ⟨hy,hv⟩ | ⟨hy,hv⟩
    · omega
    · exact hy
  have q55five : (rows.getD (base+55) []).take 5=[7,6,7,m.val,13] := by
    have cropped := congrArg (List.take 5) six.q55
    simpa only [List.take_take,yThirteen] using cropped
  have chosen : m.val=14 ∧ A.val=0 := by
    rcases six.seed.1 with ⟨mNine,AOne⟩ | ⟨mFourteen,AZero⟩
    · have entry : (rows.getD (base+55) []).take 5=[7,6,7,9,13] := by
        simpa only [mNine] using q55five
      have cut55 : highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 5=1 :=
        six.prior.acut.symm.trans AOne
      exact False.elim
        (caps_phase55_nine_thirteen_high_excluded width rows hc base hb hfive entry cut55)
    · exact ⟨mFourteen,AZero⟩
  have q55 : (rows.getD (base+55) []).take 6=[7,6,7,14,13,z.val] := by
    simpa only [chosen.1,yThirteen] using six.q55
  have q56 : (rows.getD (base+56) []).take 6=[14,12,15,9,7,u.val] := by
    simpa only [vSeven] using six.q56
  obtain ⟨j,X,P,Y,K,incoming⟩ :=
    Terminal57FiveIncoming54Conditional.caps_phase57_five_incoming54_profile
      width rows hc base hb hfive
  have fourth := (take_value _ _ 6 3 (by decide) incoming.q55).symm.trans
    (take_value _ _ 6 3 (by decide) q55)
  have fifth := (take_value _ _ 6 4 (by decide) incoming.q55).symm.trans
    (take_value _ _ 6 4 (by decide) q55)
  have sixth := (take_value _ _ 6 5 (by decide) incoming.q55).symm.trans
    (take_value _ _ 6 5 (by decide) q55)
  have source := fourteen_thirteen_source j X.val P.val Y.val K.val
    (Nat.le_of_lt_succ X.isLt) (Nat.le_of_lt_succ P.isLt)
    (Nat.le_of_lt_succ Y.isLt) (Nat.le_of_lt_succ K.isLt) fourth fifth
  have zLower : 4≤z.val := by
    have lower := source.2.2.1
    rw [sixth] at lower
    exact lower
  have zero : (z.val+a.val)/10=0 := six.cut55_link.trans chosen.2
  have zUpper : z.val≤9 := by omega
  have saved : Terminal55SevenSixth.SeventeenBounds u.val e.val := by
    rcases six.bounds with ⟨hv,hs⟩ | ⟨hv,hs⟩
    · omega
    · exact hs
  have zNotFour : z.val≠4 := by
    intro zFour
    have aZero : a.val=0 := four_inlet_zero a.val u.val e.val
      (Nat.le_of_lt_succ a.isLt)
      (by simpa only [zFour] using six.u_eq) saved
    have entry : (rows.getD (base+55) []).take 6=[7,6,7,14,13,4] := by
      simpa only [zFour] using q55
    have cut55 : highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 6=0 :=
      six.acut.symm.trans aZero
    exact caps_phase55_fourteen_thirteen_four_zero_excluded
      width rows hc base hb hfive entry cut55
  have zFive : 5≤z.val := by omega
  have uCover : u.val=9 ∨ (11≤u.val ∧ u.val≤18) := by
    have result := surviving_sixth z.val a.val zFive zUpper
      (Nat.le_of_lt_succ a.isLt) zero
    simpa only [←six.u_eq] using result
  exact ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,{
    prior := old
    earlier54 := ⟨j,X,P,Y,K,incoming,source.1,source.2.1⟩
    m_fourteen := chosen.1
    y_thirteen := yThirteen
    v_seven := vSeven
    A_zero := chosen.2
    q55 := q55
    q56 := q56
    cut55_five := six.prior.acut.symm.trans chosen.2
    sixth55 := by simpa only [six.zval] using And.intro zFive zUpper
    sixth56 := by simpa only [six.uval] using uCover }⟩

theorem caps_phase57_five_seventeen_incoming_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hseventeen : (rows.getD (base+57) []).getD 3 0=17) :
    (rows.getD (base+55) []).take 5=[7,6,7,14,13] ∧
    highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 5=0 ∧
    (5≤(rows.getD (base+55) []).getD 5 0 ∧ (rows.getD (base+55) []).getD 5 0≤9) ∧
    ((rows.getD (base+56) []).getD 5 0=9 ∨
      (11≤(rows.getD (base+56) []).getD 5 0 ∧
        (rows.getD (base+56) []).getD 5 0≤18)) := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,p⟩ :=
    caps_phase57_five_seventeen_incoming_profile width rows hc base hb hfive hseventeen
  refine ⟨?_,p.cut55_five,p.sixth55,p.sixth56⟩
  simpa only [List.take_take] using congrArg (List.take 5) p.q55

#print axioms caps_phase55_nine_thirteen_high_excluded
#print axioms caps_phase55_fourteen_thirteen_four_zero_excluded
#print axioms caps_phase57_five_seventeen_incoming_profile
#print axioms caps_phase57_five_seventeen_incoming_values
end W20ScalarT240.Terminal57FiveSeventeenIncoming
