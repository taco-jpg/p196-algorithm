import P196.Actual196NongrowthAdjacency.NonfullBHighFifthSixthWindow
import Lean.PrivateName

/-!
SOURCE_ONLY_UNCOMPILED.
The actual q5=17, q6=15 arm contradicts the retained reflected sixth cut
of the SAME u row. No inverse rank, terminal ancestry, added room, or
replacement predecessor is used.
-/
namespace P196.Actual196NongrowthAdjacency.NonfullBHighFifthFifteenImpossible

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow
open P196.Actual196NongrowthAdjacency.NonfullBSixthCoupling
open P196.Actual196NongrowthAdjacency.NonfullBLowOneFifthAncestry
open P196.Actual196NongrowthAdjacency.NonfullBSeventhCoupling
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthSixthWindow

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

macro "fifteenOriginal[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  let owner := `Direct196Overflow.BTenEighteenZeroNineReturn
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

macro "fifteenGrowing[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.GrowingNineFiniteBoundary
  let owner := `P196.Actual196NongrowthAdjacency.GrowingNineFiniteBoundary
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

private theorem fourteen_upstream_nines
    (V E F A el er fl fr al ar : Nat)
    (first : fifteenOriginal[NgCell] E 0 1 V el er)
    (second : fifteenOriginal[NgCell] F 1 0 E fl fr)
    (third : fifteenOriginal[NgCell] A 1 1 F al ar)
    (fourteen : A=14) : F=9 ∧ E=9 ∧ V=9 := by
  obtain ⟨_eBound,_elBit,erBit,eLow,eHigh,eBalance⟩ := first
  obtain ⟨_fBound,_flBit,frBit,fLow,fHigh,fBalance⟩ := second
  obtain ⟨_aBound,_alBit,arBit,aLow,aHigh,aBalance⟩ := third
  have fNine : F=9 := by omega
  have eNine : E=9 := by omega
  have vNine : V=9 := by omega
  exact ⟨fNine,eNine,vNine⟩

theorem supplied_nonfull_B_high_fifth_fifteen_impossible
    (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat)
    (sixth : NonfullBSixthHistory t L m d e f g u v)
    (earlier : LowOneFifthEarlier (t-5) (L-2) J b j
      (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9)
    (bOne : b=1) (jZero : j=0)
    (kOne : DecimalDigits.carry (columnSum v (L-2)) (L-2-4)=1)
    (qSeventeen : columnSum e9 J 5=17)
    (qFifteen : columnSum e9 J 6=15) : False := by
  have fifth := sixth.previous.previous
  have fourth := fifth.previous.previous
  have original := fourth.previous.1
  have wide : 17≤L := by
    have := original.gap
    have := original.width_bound
    omega
  have rows := earlier.previous
  let qu := columnSum u (L-1)
  let qv := columnSum v (L-2)
  let qe := columnSum e6 (L-2)
  let qf := columnSum e7 (L-2)
  let qa := columnSum e8 (L-2)
  let qq := columnSum e9 J
  let r := DecimalDigits.carry qq (J-4)
  have adU : Admissible (L-1) qu := canonical_admissible _ _ _ original.fourth
  have adV : Admissible (L-2) qv := canonical_admissible _ _ _ original.fifth
  have adE : Admissible (L-2) qe := canonical_admissible _ _ _ rows.first
  have adF : Admissible (L-2) qf := canonical_admissible _ _ _ rows.second
  have adA : Admissible (L-2) qa := canonical_admissible _ _ _ rows.third
  have adQ : Admissible J qq := canonical_admissible _ _ _ rows.fourth.earlier
  have roomQ : 8≤J := by
    have width := rows.fourth.width_step
    omega
  obtain ⟨_sixthHeld,_earlierHeld,eLow6,fLow6,fHigh6,aLow6,aHigh6,
    _aLower,_aUpper,profiles,_highWindow⟩ :=
    supplied_nonfull_B_k_one_source_sixth_window
      t L m J b j d e f g u v e6 e7 e8 e9 sixth earlier bOne jZero kOne
  have q4 : qq 4=8+9*r := by
    have previous := earlier.source_fifth
    rw [bOne,jZero,kOne] at previous
    change qq 4=6+1+1*0+1+9*r at previous
    omega
  have qLow5 : DecimalDigits.carry qq 5=r := earlier.source_lower_five
  have rBit : r<2 := earlier.source_reflected_four_bit
  have wBit := carry_bounded qq J adQ.2.2.1 (J-6) (by omega)
  have wnBit := carry_bounded qq J adQ.2.2.1 (J-7) (by omega)
  have reverse5 := (folded_carry_transition qq J 5
    (by omega) adQ.2.2.2.1).2
  rw [show J-1-5=J-6 by omega,qSeventeen] at reverse5
  have qHigh5 : DecimalDigits.carry qq (J-5)=1 := by omega
  have grow5 := fifteenGrowing[growing_row]
    J (L-2) qq qa adQ rows.fourth.width_step
    rows.fourth.mode rows.fourth.columns 5 (by omega) (by omega)
  change qa 5=(qq 5+DecimalDigits.carry qq 5)%10+
    (qq 4+DecimalDigits.carry qq (J-5))%10 at grow5
  rw [qSeventeen,qLow5,q4,qHigh5] at grow5
  have aSixteen : qa 5=16 := by
    have rCases : r=0 ∨ r=1 := by omega
    rcases rCases with zero | one
    · rw [zero] at grow5
      change qa 5=16 at grow5
      exact grow5
    · rw [one] at grow5
      change qa 5=16 at grow5
      exact grow5
  have vSeventeen : qv 5=17 := by
    rcases profiles with eight | seventeen
    · have aFifteen := eight.2.2.2.1
      omega
    · exact seventeen.1
  have eHigh6 : DecimalDigits.carry qe (L-2-6)=1 := by
    rcases profiles with eight | seventeen
    · omega
    · exact seventeen.2.2.2.2
  have qLow6 : DecimalDigits.carry qq 6=1 := by
    change (qq 5+DecimalDigits.carry qq 5)/10=1
    rw [qSeventeen,qLow5]
    omega
  have reverse6 := (folded_carry_transition qq J 6
    (by omega) adQ.2.2.2.1).2
  rw [show J-1-6=J-7 by omega,qFifteen] at reverse6
  have qHigh6 : DecimalDigits.carry qq (J-6)=1 := by omega
  have grow6 := fifteenGrowing[growing_row]
    J (L-2) qq qa adQ rows.fourth.width_step
    rows.fourth.mode rows.fourth.columns 6 (by omega) (by omega)
  change qa 6=(qq 6+DecimalDigits.carry qq 6)%10+
    (qq 5+DecimalDigits.carry qq (J-6))%10 at grow6
  rw [qFifteen,qLow6,qSeventeen,qHigh6] at grow6
  have aFourteen : qa 6=14 := grow6
  have first6 := fifteenOriginal[ng_cell] qe (L-2) 6 0 1 (qv 6)
    adE (by omega) rows.first_mode eLow6 eHigh6
    (rows.first_columns 6 (by omega))
  have second6 := fifteenOriginal[ng_cell] qf (L-2) 6 1 0 (qe 6)
    adF (by omega) rows.second_mode fLow6 fHigh6
    (rows.second_columns 6 (by omega))
  have third6 := fifteenOriginal[ng_cell] qa (L-2) 6 1 1 (qf 6)
    adA (by omega) rows.third_mode aLow6 aHigh6
    (rows.third_columns 6 (by omega))
  obtain ⟨_fNine,_eNine,vNine⟩ := fourteen_upstream_nines
    (qv 6) (qe 6) (qf 6) (qa 6)
    (DecimalDigits.carry qe 7) (DecimalDigits.carry qe (L-2-7))
    (DecimalDigits.carry qf 7) (DecimalDigits.carry qf (L-2-7))
    (DecimalDigits.carry qa 7) (DecimalDigits.carry qa (L-2-7))
    first6 second6 third6 aFourteen
  have secondNine := supplied_nonfull_B_second_sixth_nine t L m d e f g u v sixth
  have lowFifth : qv 4=1+9*DecimalDigits.carry qv (L-2-4) := by
    simpa only [jZero,Nat.mul_zero,Nat.add_zero] using earlier.current_fifth
  obtain ⟨_gNine,_uNine,_gLow6,_gHigh6,_uLow6,uHigh6,
    vSixth,vLow6,_values⟩ :=
    supplied_nonfull_B_low_fifth_sixth_ports
      t L m d e f g u v sixth secondNine lowFifth
  have vUpper5 : DecimalDigits.carry qv (L-2-5)=1 := by omega
  have vLow6One : DecimalDigits.carry qv 6=1 := vLow6.trans vUpper5
  have growV := fifteenGrowing[growing_row]
    (L-2) (L-1) qv qu adV (by omega)
    original.fifth_mode original.fifth_columns 6 (by omega) (by omega)
  change qu 6=(qv 6+DecimalDigits.carry qv 6)%10+
    (qv 5+DecimalDigits.carry qv (L-2-6))%10 at growV
  rw [vNine,vLow6One,vSeventeen] at growV
  have vNextBit := carry_bounded qv (L-2) adV.2.2.1 (L-2-6) (by omega)
  have uSmall : qu 6≤8 := by omega
  have uReverse := (folded_carry_transition qu (L-1) 6
    (by omega) adU.2.2.2.1).2
  rw [uHigh6,show L-1-1-6=L-1-7 by omega] at uReverse
  have uNextBit := carry_bounded qu (L-1) adU.2.2.1 (L-1-7) (by omega)
  omega

#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthFifteenImpossible.supplied_nonfull_B_high_fifth_fifteen_impossible

end P196.Actual196NongrowthAdjacency.NonfullBHighFifthFifteenImpossible
