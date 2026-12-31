import P196.Actual196TwoFourteenPZeroAOneCorrelatedAncestry

/-!
SOURCE_ONLY_UNCOMPILED. Fifth restrictions on the supplied p=0 seven-step
frame. All original functions, clocks, widths, maps and carry interfaces are
retained. The terminal fifth 11/14 is an explicit supplied guard.
The saved dd5b9cc2 / a8518c2a traces are documentary input only: this module
uses the accepted physical emission equations and linear natural arithmetic,
without importing or rerunning the forward-data generator.
-/
namespace P196.Actual196NongrowthAdjacency.TwoFourteenPZeroFifthHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn
open Actual196TwoFourteenOuterAncestry Actual196TwoFourteenOuterDescent
open Actual196TwoFourteenPZeroPrehistory Actual196TwoFourteenPZeroAOne
open Actual196FourteenSourceEighteenZeroReturn
open Actual196FourteenSourceNineReturnSlice (FiveTwelveGrowingPorts)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def PZeroFifthValues (z r X : Nat) : Prop :=
  (z=0 ∧ r=0 ∧ (X=2 ∨ X=3 ∨ X=5 ∨ X=11 ∨ X=12 ∨ X=14)) ∨
  (z=0 ∧ r=1 ∧ (X=5 ∨ X=6 ∨ X=8 ∨ X=9 ∨ X=14 ∨ X=15 ∨ X=17)) ∨
  (z=1 ∧ r=0 ∧ (X=2 ∨ X=9 ∨ X=11)) ∨
  (z=1 ∧ r=1 ∧ (X=2 ∨ X=4 ∨ X=5 ∨ X=11 ∨ X=13 ∨ X=14))

def PZeroFifthRestriction (q : Nat → Nat) (K z r c : Nat) : Prop :=
  PZeroFifthValues z r (q 4) ∧
  DecimalDigits.carry q (K-5)<2 ∧ DecimalDigits.carry q 4=c ∧
  DecimalDigits.carry q (K-4)=(q 4+DecimalDigits.carry q (K-5))/10 ∧
  (q 4=9 →
    (z=0 ∧ r=1 ∧ c=0 ∧ DecimalDigits.carry q (K-5)=1) ∨
    (z=1 ∧ r=0 ∧ c=1 ∧ DecimalDigits.carry q (K-5)=0))

private def RowFourFifths (r V : Nat) : Prop :=
  (r=0 ∧ (V=0 ∨ V=1 ∨ V=10)) ∨
  (r=1 ∧ (V=0 ∨ V=1 ∨ V=9 ∨ V=10))

private def RowFiveFifths (z r V : Nat) : Prop :=
  (z=0 ∧ r=0 ∧ (V=9 ∨ V=10 ∨ V=14)) ∨
  (z=0 ∧ r=1 ∧ (V=0 ∨ V=4 ∨ V=9)) ∨
  (z=1 ∧ r=0 ∧ (V=10 ∨ V=15)) ∨
  (z=1 ∧ r=1 ∧ (V=0 ∨ V=4 ∨ V=5))

private def RowSixFifths (z r V : Nat) : Prop :=
  (z=0 ∧ r=0 ∧ (V=4 ∨ V=5 ∨ V=7)) ∨
  (z=0 ∧ r=1 ∧ (V=9 ∨ V=10 ∨ V=12 ∨ V=14)) ∨
  (z=1 ∧ r=0 ∧ (V=4 ∨ V=7)) ∨
  (z=1 ∧ r=1 ∧ (V=9 ∨ V=11 ∨ V=12))

private theorem last_nongrowing_choice
    (T V n : Nat) (hv : V≤18) (hn : n<2)
    (high : (V+n)/10=1)
    (emission : T=(V+1)%10+(V+n)%10)
    (terminal : T=11 ∨ T=14) :
    (V=15 ∧ n=0) ∨ (V=16 ∧ n=1) := by
  omega

#check last_nongrowing_choice

private theorem fifth_quotient_zero_or_one
    (X n : Nat) (hx : X≤18) (hn : n<2) :
    (X+n)/10=0 ∨ (X+n)/10=1 := by
  omega

private theorem last_growing_choice
    (T V n : Nat) (hv : V≤18) (hn : n<2)
    (emission : T=V%10+(8+(V+n)/10)%10)
    (target : T=15 ∨ T=16) :
    V=7 ∨ V=8 ∨ V=16 ∨ V=17 := by
  have quotient := fifth_quotient_zero_or_one V n hv hn
  rcases quotient with hq | hq <;>
    rw [hq] at emission <;> omega

#check last_growing_choice

private theorem third_nongrowing_choice
    (T V n : Nat) (hv : V≤18) (hn : n<2)
    (high : (V+n)/10=0)
    (emission : T=(V+1)%10+(V+n)%10)
    (target : T=7 ∨ T=8 ∨ T=16 ∨ T=17) :
    V=3 ∨ V=7 ∨ V=8 := by
  omega

#check third_nongrowing_choice

private theorem fourth_growing_choice
    (r T V n : Nat) (hr : r<2) (hv : V≤18) (hn : n<2)
    (emission : T=(V+r)%10+(7+9*r+(V+n)/10)%10)
    (target : T=3 ∨ T=7 ∨ T=8) :
    RowFourFifths r V := by
  have cases : r=0 ∨ r=1 := by omega
  have quotient := fifth_quotient_zero_or_one V n hv hn
  unfold RowFourFifths
  rcases cases with rfl | rfl <;>
    rcases quotient with hq | hq <;>
    rw [hq] at emission <;> omega

#check fourth_growing_choice

private theorem fifth_nongrowing_choice
    (z r T V n : Nat) (hz : z<2) (hr : r<2)
    (hv : V≤18) (hn : n<2) (high : (V+n)/10=1-r)
    (emission : T=(V+(1-z))%10+(V+n)%10)
    (target : RowFourFifths r T) :
    RowFiveFifths z r V := by
  have zcases : z=0 ∨ z=1 := by omega
  have rcases' : r=0 ∨ r=1 := by omega
  unfold RowFourFifths at target
  unfold RowFiveFifths
  rcases zcases with rfl | rfl <;>
    rcases rcases' with rfl | rfl <;> omega

#check fifth_nongrowing_choice

private theorem sixth_nongrowing_choice
    (z r T V n : Nat) (hz : z<2) (hr : r<2)
    (hv : V≤18) (hn : n<2) (high : (V+n)/10=r)
    (emission : T=(V+z)%10+(V+n)%10)
    (target : RowFiveFifths z r T) :
    RowSixFifths z r V := by
  have zcases : z=0 ∨ z=1 := by omega
  have rcases' : r=0 ∨ r=1 := by omega
  unfold RowFiveFifths at target
  unfold RowSixFifths
  rcases zcases with rfl | rfl <;>
    rcases rcases' with rfl | rfl <;> omega

#check sixth_nongrowing_choice

private theorem seventh_growing_choice
    (z r c T X n : Nat) (hz : z<2) (hr : r<2) (hc : c<2)
    (hx : X≤18) (hn : n<2)
    (emission : T=(X+c)%10+(2+3*z+2*r+9*c+(X+n)/10)%10)
    (target : RowSixFifths z r T) :
    PZeroFifthValues z r X ∧
    (X=9 → (z=0 ∧ r=1 ∧ c=0 ∧ n=1) ∨
      (z=1 ∧ r=0 ∧ c=1 ∧ n=0)) := by
  have zcases : z=0 ∨ z=1 := by omega
  have rcases' : r=0 ∨ r=1 := by omega
  have ccases : c=0 ∨ c=1 := by omega
  have quotient := fifth_quotient_zero_or_one X n hx hn
  unfold RowSixFifths at target
  unfold PZeroFifthValues
  rcases zcases with rfl | rfl <;>
    rcases rcases' with rfl | rfl <;>
    rcases ccases with rfl | rfl <;>
    rcases quotient with hq | hq <;>
    rw [hq] at emission <;> omega

#check seventh_growing_choice

private theorem prefix_four_entries
    (q : Nat → Nat) (A B C D : Nat)
    (word : wordPrefix q 4=[A,B,C,D]) :
    q 0=A ∧ q 1=B ∧ q 2=C ∧ q 3=D := by
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) word
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) word
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) word
  have h3 := congrArg (fun s : List Nat => s.getD 3 0) word
  change q 0=A at h0
  change q 1=B at h1
  change q 2=C at h2
  change q 3=D at h3
  exact ⟨h0,h1,h2,h3⟩

private theorem nongrowing_fifth
    (t W K : Nat) (d e : Nat → Nat) (room : 5≤W) (oldRoom : 5≤K)
    (step : PreviousColumnRow t W d e K 0) :
    columnSum e K 4≤18 ∧
    DecimalDigits.carry (columnSum e K) (K-5)<2 ∧
    DecimalDigits.carry (columnSum e K) (K-4)=
      (columnSum e K 4+DecimalDigits.carry (columnSum e K) (K-5))/10 ∧
    columnSum d W 4=
      (columnSum e K 4+DecimalDigits.carry (columnSum e K) 4)%10+
      (columnSum e K 4+DecimalDigits.carry (columnSum e K) (K-5))%10 := by
  have ad : Admissible K (columnSum e K) := canonical_admissible _ _ _ step.1
  have bit := DecimalDigits.carry_bounded (columnSum e K) K ad.2.2.1
    (K-5) (by omega)
  have reverse := (folded_carry_transition (columnSum e K) K 4
    (by omega) ad.2.2.2.1).2
  rw [show K-1-4=K-5 by omega] at reverse
  have emission := folded_emission_no_overflow (columnSum e K) K 4
    (by omega) ad.2.2.2.1 step.2.2.2
  rw [step.2.2.1 4 (by omega),show K-1-4=K-5 by omega] at emission
  exact ⟨ad.2.2.1 4 (by omega),by omega,reverse,emission⟩

#check nongrowing_fifth

private theorem growing_fifth
    (t W K : Nat) (d e : Nat → Nat) (room : 5≤W) (oldRoom : 5≤K)
    (step : PreviousColumnRow t W d e K 1) :
    columnSum e K 4≤18 ∧
    DecimalDigits.carry (columnSum e K) (K-5)<2 ∧
    DecimalDigits.carry (columnSum e K) (K-4)=
      (columnSum e K 4+DecimalDigits.carry (columnSum e K) (K-5))/10 ∧
    columnSum d W 4=
      (columnSum e K 4+DecimalDigits.carry (columnSum e K) 4)%10+
      (columnSum e K 3+
        (columnSum e K 4+DecimalDigits.carry (columnSum e K) (K-5))/10)%10 := by
  have ad : Admissible K (columnSum e K) := canonical_admissible _ _ _ step.1
  have bit := DecimalDigits.carry_bounded (columnSum e K) K ad.2.2.1
    (K-5) (by omega)
  have reverse := (folded_carry_transition (columnSum e K) K 4
    (by omega) ad.2.2.2.1).2
  rw [show K-1-4=K-5 by omega] at reverse
  have delay := folded_delay_update (columnSum e K) K 3
    (by omega) ad.2.2.2.1
  change extended (columnSum e K) K (K-4)=
    (columnSum e K 3+DecimalDigits.carry (columnSum e K) (K-1-3))%10 at delay
  rw [show K-1-3=K-4 by omega,reverse] at delay
  have emission := folded_emission_overflow (columnSum e K) K 4
    (by omega) step.2.2.2
  rw [step.2.2.1 4 (by omega),delay] at emission
  exact ⟨ad.2.2.1 4 (by omega),by omega,reverse,emission⟩

#check growing_fifth

private theorem pzero_source_width
    (t L K z r a b c n7 : Nat) (e : Nat → Nat)
    (history : PZeroActualSource t L K z r a b c n7 e)
    (values : PZeroFifthValues z r (columnSum e K 4)) :
    8≤K ∧ (K=8 → z=0 ∧ r=0 ∧ columnSum e K 4=2+9*c) := by
  rcases history with ⟨can,_same,room,hz,hr,ports,_low,word⟩
  have ha : a<2 := ports.1
  have hb : b<2 := ports.2.1
  have hc : c<2 := ports.2.2.1
  have entries := prefix_four_entries (columnSum e K)
    12 (7+9*a) (4+2*z+9*b) (2+3*z+2*r+9*c) word
  rcases entries with ⟨h0,h1,h2,h3⟩
  have ad : Admissible K (columnSum e K) := canonical_admissible _ _ _ can
  have wide : 8≤K := by
    by_cases enough : 8≤K
    · exact enough
    · have small : K=5 ∨ K=6 ∨ K=7 := by omega
      unfold PZeroFifthValues at values
      rcases small with five | six | seven
      · have reflect0 := ad.2.2.2.1 0 (by omega)
        have reflect1 := ad.2.2.2.1 1 (by omega)
        rw [show K-1-0=4 by omega] at reflect0
        rw [show K-1-1=3 by omega] at reflect1
        omega
      · have reflect1 := ad.2.2.2.1 1 (by omega)
        rw [show K-1-1=4 by omega] at reflect1
        omega
      · have reflect2 := ad.2.2.2.1 2 (by omega)
        rw [show K-1-2=4 by omega] at reflect2
        omega
  refine ⟨wide,?_⟩
  intro eight
  have reflect3 := ad.2.2.2.1 3 (by omega)
  rw [show K-1-3=4 by omega] at reflect3
  unfold PZeroFifthValues at values
  omega

def PZeroFifthRefinedFrame
    (t L : Nat) (d e1 e2 e3 e4 e5 e6 e7 : Nat → Nat)
    (J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7 : Nat) : Prop :=
  SevenStepFrame t L d e1 e2 e3 e4 e5 e6 e7
    J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7 ∧ p=0 ∧
  (columnSum d L 4=11 ∨ columnSum d L 4=14) ∧
  PZeroActualSource t L J7 z r a b c n7 e7 ∧
  PZeroPrevious (t-7) J7 z r a b c e7 ∧
  PZeroFifthRestriction (columnSum e7 J7) J7 z r c ∧
  8≤J7 ∧ 11≤L ∧
  (J7=8 → z=0 ∧ r=0 ∧ columnSum e7 J7 4=2+9*c) ∧
  (a=1 → PZeroAOneBZeroHistory t L J7 z r b c n7 e7)

private theorem eight_plus_three_width (K L : Nat)
    (room : 8≤K) (same : K+3=L) : 11≤L := by
  omega

theorem seven_step_pzero_fifth_refined
    (t L : Nat) (d e1 e2 e3 e4 e5 e6 e7 : Nat → Nat)
    (J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7 : Nat)
    (history : SevenStepFrame t L d e1 e2 e3 e4 e5 e6 e7
      J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7)
    (hpzero : p=0)
    (terminal : columnSum d L 4=11 ∨ columnSum d L 4=14) :
    PZeroFifthRefinedFrame t L d e1 e2 e3 e4 e5 e6 e7
      J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7 := by
  subst p
  have keep := history
  have source := seven_step_pzero_actual_source t L d e1 e2 e3 e4 e5 e6 e7
    J1 J2 J3 J4 J5 J6 J7 0 z r n0 n4 a b c n7 history rfl
  have sourceKeep := source
  obtain ⟨can7,same7,room7,hz,hr,sourcePorts,low7,word7⟩ := source
  have hc : c<2 := sourcePorts.2.2.1
  obtain ⟨_word0,room0,s1,s2,s3,s4,s5,s6,s7⟩ := history
  obtain ⟨step1,same1,_word1,ports1⟩ := s1
  obtain ⟨step2,same2,room2,ports2,word2,_center2⟩ := s2
  obtain ⟨step3,same3,room3,_word3,ports3⟩ := s3
  obtain ⟨step4,same4,room4,_ports4,low4,word4,_small46,_small47,_small4⟩ := s4
  obtain ⟨step5,same5,room5,_word5,ports5⟩ := s5
  obtain ⟨step6,same6,room6,_word6,ports6⟩ := s6
  obtain ⟨step7,_same7,_room7,_ports7,_cases7⟩ := s7
  obtain ⟨_,_,_,high1,_,_,_,lower1,_⟩ := ports1
  obtain ⟨_,_,_,_,_,_,_,_,lower2,_,_⟩ := ports2
  obtain ⟨_,_,_,high3,_,_,_,lower3,_⟩ := ports3
  obtain ⟨_,_,_,high5,_,_,_,lower5,_⟩ := ports5
  obtain ⟨_,_,_,high6,_,_,_,lower6,_⟩ := ports6
  have high5' : DecimalDigits.carry (columnSum e5 J5) (J5-4)=1-r := by
    simpa using high5
  have high6' : DecimalDigits.carry (columnSum e6 J6) (J6-4)=r := by
    simpa using high6
  have entries2 := prefix_four_entries (columnSum e2 J2) 10 15 9 8 word2
  have entries4 := prefix_four_entries (columnSum e4 J4)
    14 (2+9*0) (7+9*z) (7+9*r) word4
  have entries7 := prefix_four_entries (columnSum e7 J7)
    12 (7+9*a) (4+2*z+9*b) (2+3*z+2*r+9*c) word7
  obtain ⟨v1,n1,reverse1,emission1⟩ :=
    nongrowing_fifth t L J1 d e1 (by omega) (by omega) step1
  obtain ⟨v2,n2,_reverse2,emission2⟩ :=
    growing_fifth (t-1) J1 J2 e1 e2 (by omega) (by omega) step2
  obtain ⟨v3,n3,reverse3,emission3⟩ :=
    nongrowing_fifth (t-2) J2 J3 e2 e3 (by omega) (by omega) step3
  obtain ⟨v4,n4',_reverse4,emission4⟩ :=
    growing_fifth (t-3) J3 J4 e3 e4 (by omega) (by omega) step4
  obtain ⟨v5,n5,reverse5,emission5⟩ :=
    nongrowing_fifth (t-4) J4 J5 e4 e5 (by omega) (by omega) step5
  obtain ⟨v6,n6,reverse6,emission6⟩ :=
    nongrowing_fifth (t-5) J5 J6 e5 e6 (by omega) (by omega) step6
  obtain ⟨v7,n7',reverse7,emission7⟩ :=
    growing_fifth (t-6) J6 J7 e6 e7 (by omega) (by omega) step7
  rw [lower1] at emission1
  rw [lower2,entries2.2.2.2] at emission2
  rw [lower3] at emission3
  rw [low4,entries4.2.2.2] at emission4
  rw [lower5] at emission5
  rw [lower6] at emission6
  rw [low7,entries7.2.2.2] at emission7
  have choose1 := last_nongrowing_choice (columnSum d L 4) (columnSum e1 J1 4)
    (DecimalDigits.carry (columnSum e1 J1) (J1-5)) v1 n1
    (reverse1.symm.trans high1) emission1 terminal
  have target1 : columnSum e1 J1 4=15 ∨ columnSum e1 J1 4=16 := by
    rcases choose1 with ⟨first,_⟩ | ⟨second,_⟩
    · exact Or.inl first
    · exact Or.inr second
  have choose2 := last_growing_choice (columnSum e1 J1 4) (columnSum e2 J2 4)
    (DecimalDigits.carry (columnSum e2 J2) (J2-5)) v2 n2 emission2 target1
  have choose3 := third_nongrowing_choice (columnSum e2 J2 4) (columnSum e3 J3 4)
    (DecimalDigits.carry (columnSum e3 J3) (J3-5)) v3 n3
    (reverse3.symm.trans high3) emission3 choose2
  have choose4 := fourth_growing_choice r (columnSum e3 J3 4) (columnSum e4 J4 4)
    (DecimalDigits.carry (columnSum e4 J4) (J4-5)) hr v4 n4' emission4 choose3
  have choose5 := fifth_nongrowing_choice z r (columnSum e4 J4 4) (columnSum e5 J5 4)
    (DecimalDigits.carry (columnSum e5 J5) (J5-5)) hz hr v5 n5
    (reverse5.symm.trans high5') emission5 choose4
  have choose6 := sixth_nongrowing_choice z r (columnSum e5 J5 4) (columnSum e6 J6 4)
    (DecimalDigits.carry (columnSum e6 J6) (J6-5)) hz hr v6 n6
    (reverse6.symm.trans high6') emission6 choose5
  have choose7 := seventh_growing_choice z r c (columnSum e6 J6 4) (columnSum e7 J7 4)
    (DecimalDigits.carry (columnSum e7 J7) (J7-5)) hz hr hc v7 n7' emission7 choose6
  have restriction : PZeroFifthRestriction (columnSum e7 J7) J7 z r c :=
    ⟨choose7.1,n7',low7,reverse7,choose7.2⟩
  have width := pzero_source_width t L J7 z r a b c n7 e7 sourceKeep choose7.1
  have prehistory := pzero_actual_source_refined t L J7 z r a b c n7 e7 sourceKeep
  have aone : a=1 → PZeroAOneBZeroHistory t L J7 z r b c n7 e7 := by
    intro selected
    subst a
    exact pzero_aone_bzero_history t L J7 z r b c n7 e7
      (pzero_aone_correlated_history t L J7 z r b c n7 e7
        (pzero_aone_further_history t L J7 z r b c n7 e7 sourceKeep))
  exact ⟨keep,rfl,terminal,prehistory.1,prehistory.2,restriction,
    width.1,eight_plus_three_width J7 L width.1 same7,width.2,aone⟩

theorem seven_step_pzero_fifth_forget
    (t L : Nat) (d e1 e2 e3 e4 e5 e6 e7 : Nat → Nat)
    (J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7 : Nat)
    (history : PZeroFifthRefinedFrame t L d e1 e2 e3 e4 e5 e6 e7
      J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7) :
    SevenStepFrame t L d e1 e2 e3 e4 e5 e6 e7
      J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7 :=
  history.1

#print axioms seven_step_pzero_fifth_refined
#print axioms seven_step_pzero_fifth_forget

end P196.Actual196NongrowthAdjacency.TwoFourteenPZeroFifthHistory
