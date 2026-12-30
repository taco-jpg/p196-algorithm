import P196.W20ScalarT240.Terminal73FifteenThirteenSixteenClosedAlgebra
import P196.W20ScalarT240.Terminal73FifteenThirteenFifthActual
import P196.W20ScalarT240.ShiftedColumnTrap
import P196.W20ScalarT240.Terminal0SixFourthReturn

namespace W20ScalarT240.Terminal73FifteenThirteenSixteenClosed
open ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

abbrev Q (rows : List (List Nat)) (base s : Nat) : List Nat := rows.getD (base+s) []
abbrev H (rows : List (List Nat)) (base s i : Nat) : Nat :=
  highCarryAt (Q rows base s) (scalarCarry (base+s)) i

private abbrev take_value := p196FifteenEighteenTakeValue
private abbrev actual_edge := p196LateLowerEdge
private abbrev actual_cut := p196LateLowerCut

theorem caps_shifted78_nine_nine_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hw4 : 4≤width)
    (entry78 : (Q rows base 78).take 4=[7,4,9,9])
    (cut78 : H rows base 78 4=1)
    (cut79 : H rows base 79 4=1) : False := by
  have edge77 : edgeB width (base+78-1) (Q rows base 77) (Q rows base 78)=true := by
    have raw := actual_edge width rows hc (base+77) (by omega)
    simpa only [Q,show base+78-1=base+77 by omega,
      show (base+77+1)%240=base+78 by omega] using raw
  have edge78 : edgeB width (base+78) (Q rows base 78) (Q rows base 79)=true := by
    have raw := actual_edge width rows hc (base+78) (by omega)
    simpa only [Q,show (base+78+1)%240=base+79 by omega] using raw
  have ports78 := edge_ports width (base+78) _ _ edge78
  have low78 : lowCarryAt (Q rows base 78) (leftLow (base+78) (cut (base+78))) 4=0 := by
    change (norm ((Q rows base 78).take 4) (leftLow (base+78) (cut (base+78)))).2=0
    rw [entry78]
    exact low78_four _ (leftLow_le_one _ _)
  have previous78 : highDigitAt (Q rows base 78) (scalarCarry (base+78)) (4-1)=0 := by
    rw [highDigitAt_eq _ _ 3 (by rw [ports78.1]; omega),
      take_value _ _ 4 3 (by decide) entry78,cut78]
  have cut79mod : highCarryAt (Q rows base 79) (scalarCarry ((base+78+1)%240)) 4=1 := by
    simpa only [show (base+78+1)%240=base+79 by omega] using cut79
  exact ShiftedColumnTrap.shifted_no_trap width (base+78)
    (Q rows base 77) (Q rows base 78) (Q rows base 79) edge77 edge78
    (by rcases hb with rfl | rfl | rfl <;> decide)
    (by rcases hb with rfl | rfl | rfl <;> decide)
    (by rcases hb with rfl | rfl | rfl <;> decide)
    (by rcases hb with rfl | rfl | rfl <;> decide)
    4 (by decide) hw4 low78 cut78 cut79mod previous78

/-- The incoming69/70/71/72 history is retained in p. All new late carries
are extracted from the same actual rows before the accepted boundary cover
is applied to the original modulo240 next-base row. -/
theorem profile_sixteen_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (x u72 : Fin 19) (B C D E F G a72 a73 b74 c75 d76 e77 : Fin 2)
    (p : Terminal73FifteenThirteenFifth.ActualProfile
      width rows base x u72 B C D E F G a72 a73 b74 c75 d76 e77)
    (sixteen : x.val=16) : False := by
  have ex : x=(16 : Fin 19) := Fin.ext sixteen
  subst x
  have hw4 : 4≤width := by have hw := p.width6; omega
  have ab : a73.val≤1 := Nat.le_of_lt_succ a73.isLt
  have cb : c75.val≤1 := Nat.le_of_lt_succ c75.isLt
  have eb : e77.val≤1 := Nat.le_of_lt_succ e77.isLt
  have same75 := p.link75four
  rw [sixteen_row75] at same75
  change C.val=(12+a73.val+c75.val)/10 at same75
  have oldC : C.val=1 := by omega
  have later := later_one C.val E.val F.val G.val
    p.prior.selected.2.2.2.2.1 oldC
  have same77 := p.link77three
  rw [sixteen_row77] at same77
  change E.val=(9+2*a73.val+c75.val+e77.val)/10 at same77
  obtain ⟨eactual,eactualCut,out77⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 77 (by decide) (by decide) 4 (by decide) hw4 4 (by decide)
  have ee : eactual=e77 := Fin.ext (eactualCut.trans p.e77cut.symm)
  subst eactual
  have q78 : (Q rows base 78).take 4=row78 a73 b74 c75 d76 e77 := by
    simpa only [p.q77,row78] using out77
  obtain ⟨f78,f78cut,out78⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 78 (by decide) (by decide) 4 (by decide) hw4 4 (by decide)
  have q79 : (Q rows base 79).take 4=row79 a73 b74 c75 d76 e77 f78 := by
    simpa only [q78,row79] using out78
  obtain ⟨g79,g79actual,edge79⟩ := LatePrefixBoundary.caps_phase79_inlet
    width rows hc base hb 4 (by decide) hw4
  have g79cut : g79.val=H rows base 79 4 := g79actual
  have qnext : (rows.getD ((base+80)%240) []).take 4=
      row80 a73 b74 c75 d76 e77 f78 g79 := by
    have image := (ActualPrefixForward.partial_edge_forward 79 _ _ g79.val edge79).2
    change (rows.getD ((base+80)%240) []).take 4=
      step 79 ((Q rows base 79).take 4) g79.val at image
    have cropped := congrArg (List.take 4) image
    simpa only [List.take_take,Nat.min_self,q79,row80] using cropped
  have rec78 := actual_cut width rows hc (base+78) (by omega) 3 hw4
    _ q78 f78 f78cut
  have same78 : F.val=((row78 a73 b74 c75 d76 e77).getD 3 0+f78.val)/10 :=
    p.prior.fcut.trans rec78
  have rec79 := actual_cut width rows hc (base+79) (by omega) 3 hw4
    _ q79 g79 g79cut
  have same79 : G.val=((row79 a73 b74 c75 d76 e77 f78).getD 3 0+g79.val)/10 :=
    p.prior.gcut.trans rec79
  have fb : f78.val≤1 := Nat.le_of_lt_succ f78.isLt
  have gb : g79.val≤1 := Nat.le_of_lt_succ g79.isLt
  have zeroPorts : a73.val=0 ∧ c75.val=0 := by
    by_cases positive : a73.val=1 ∨ c75.val=1
    · have oldE : E.val=1 := by rcases positive with ha | hc75 <;> omega
      have oldF : F.val=1 := later.2 oldE
      have small78 := row78_small a73 b74 c75 d76 e77 positive
      have impossible : False := by omega
      exact impossible.elim
    · constructor <;> omega
  have ea : a73=(0 : Fin 2) := Fin.ext zeroPorts.1
  have ec : c75=(0 : Fin 2) := Fin.ext zeroPorts.2
  subst a73 c75
  by_cases e0 : e77.val=0
  · have ee0 : e77=(0 : Fin 2) := Fin.ext e0
    subst e77
    have literalNext : (rows.getD ((base+80)%240) []).take 4=
        [17,3,6,15+g79.val] := qnext.trans (next_zero b74 d76 f78 g79)
    have cover := Terminal0SixFourthReturn.caps_next_base_1736_fourth_cover_refined
      width rows hc base hb hw4 (15+g79.val) (by omega) literalNext
    rcases cover with h0 | h1 | h2 | h10 | h11 <;> omega
  · have e1 : e77.val=1 := by omega
    have ee1 : e77=(1 : Fin 2) := Fin.ext e1
    subst e77
    have oldE : E.val=1 := same77
    have oldF : F.val=1 := later.2 oldE
    rw [row78_one] at same78
    change F.val=(9+f78.val)/10 at same78
    have f1 : f78.val=1 := by omega
    have ef : f78=(1 : Fin 2) := Fin.ext f1
    subst f78
    rw [row79_one] at same79
    change G.val=(9+g79.val)/10 at same79
    have oldG : G.val=1 := later.1
    have g1 : g79.val=1 := by omega
    have eg : g79=(1 : Fin 2) := Fin.ext g1
    subst g79
    have literal78 : (Q rows base 78).take 4=[7,4,9,9] :=
      q78.trans (row78_one b74 d76)
    exact caps_shifted78_nine_nine_excluded width rows hc base hb hw4
      literal78 f78cut.symm g79cut.symm

theorem caps_phase73_fifteen_sixteen_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 73).take 3=[11,12,15])
    (sixteen : (Q rows base 73).getD 4 0=16) : False := by
  obtain ⟨x,u72,B,C,D,E,F,G,a72,a73,b74,c75,d76,e77,p⟩ :=
    Terminal73FifteenThirteenFifth.caps_phase73_fifteen_thirteen_fifth_profile
      width rows hc base hb entry
  exact profile_sixteen_excluded width rows hc base hb
    x u72 B C D E F G a72 a73 b74 c75 d76 e77 p (p.xval.trans sixteen)

theorem caps_phase73_fifteen_thirteen_sixteen_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 73).take 5=[11,12,15,13,16]) : False := by
  have entry3 : (Q rows base 73).take 3=[11,12,15] := by
    have cropped := congrArg (List.take 3) entry
    simpa only [List.take_take,Nat.min_eq_left (by decide : 3≤5)] using cropped
  have sixteen : (Q rows base 73).getD 4 0=16 :=
    take_value _ _ 5 4 (by decide) entry
  exact caps_phase73_fifteen_sixteen_excluded width rows hc base hb entry3 sixteen

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (x u72 : Fin 19) (B C D E F G a72 a73 b74 c75 d76 e77 : Fin 2) : Prop where
  prior : Terminal73FifteenThirteenFifth.ActualProfile
    width rows base x u72 B C D E F G a72 a73 b74 c75 d76 e77
  not_sixteen : x.val≠16
  fifth_upper : x.val≤15

theorem caps_phase73_fifteen_thirteen_refined_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 73).take 3=[11,12,15]) :
    ∃ x u72 : Fin 19, ∃ B C D E F G a72 a73 b74 c75 d76 e77 : Fin 2,
      ActualProfile width rows base x u72 B C D E F G a72 a73 b74 c75 d76 e77 := by
  obtain ⟨x,u72,B,C,D,E,F,G,a72,a73,b74,c75,d76,e77,p⟩ :=
    Terminal73FifteenThirteenFifth.caps_phase73_fifteen_thirteen_fifth_profile
      width rows hc base hb entry
  have ne16 : x.val≠16 := profile_sixteen_excluded width rows hc base hb
    x u72 B C D E F G a72 a73 b74 c75 d76 e77 p
  have upper : x.val≤15 := by have oldUpper := p.fifth_upper; omega
  exact ⟨x,u72,B,C,D,E,F,G,a72,a73,b74,c75,d76,e77,{
    prior := p
    not_sixteen := ne16
    fifth_upper := upper }⟩

theorem caps_phase73_fifteen_thirteen_refined_bounds
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 73).take 3=[11,12,15]) :
    (Q rows base 73).getD 3 0=13 ∧ H rows base 73 4=1 ∧
      6≤width ∧ 10≤(Q rows base 73).getD 4 0 ∧
      (Q rows base 73).getD 4 0≤15 := by
  obtain ⟨x,u72,B,C,D,E,F,G,a72,a73,b74,c75,d76,e77,p⟩ :=
    caps_phase73_fifteen_thirteen_refined_profile width rows hc base hb entry
  refine ⟨p.prior.fourth13,p.prior.cut73four,p.prior.width6,?_,?_⟩
  · simpa only [p.prior.xval] using p.prior.fifth_lower
  · simpa only [p.prior.xval] using p.fifth_upper

#print axioms caps_shifted78_nine_nine_excluded
#print axioms profile_sixteen_excluded
#print axioms caps_phase73_fifteen_sixteen_excluded
#print axioms caps_phase73_fifteen_thirteen_sixteen_excluded
#print axioms caps_phase73_fifteen_thirteen_refined_profile
#print axioms caps_phase73_fifteen_thirteen_refined_bounds
end W20ScalarT240.Terminal73FifteenThirteenSixteenClosed
