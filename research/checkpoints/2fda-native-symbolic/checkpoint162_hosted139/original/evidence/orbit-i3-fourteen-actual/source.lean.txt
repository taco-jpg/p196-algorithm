import P196.Actual196FirstGrowingOneSixteenTwelveThreeFourteenNinthCoupling
import P196.Actual196FirstGrowingOneSixteenTwelveThreeNinthActual

/-!
Exclude I9=14 inside the SAME selected I8=3 actual history.
The complete old actual record, original S witness, incoming alternatives,
four nongrowing steps and all44 fields are preserved. The canonical C
join is copied verbatim from the prior ninth attachment with zero new
arithmetic credit. No earlier FirstHit or whole-family descent is inferred.
-/
namespace Actual196FirstGrowingOneSixteenTwelveThreeFourteenNinthActual

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196C2BOneGrowingEarlier
open Actual196C2BOneJZeroCaseOneGrowingHistory
open Actual196C2BOneJZeroFirstGrowingEighthCoupling
open Actual196C2BOneJZeroFirstGrowingEighthActual
open Actual196C2BOneJZeroPositiveEarlierActual
open Actual196FirstGrowingOneSixteenFourteenCoupling
open Actual196FirstGrowingOneSixteenFourteenActual
open Actual196FirstGrowingOneSixteenElevenActual
open Actual196FirstGrowingOneSixteenTwelveCoupling
open Actual196FirstGrowingOneSixteenTwelveActual
open Actual196FirstGrowingOneSixteenTwelveThreeNinthActual
open Actual196FirstGrowingOneSixteenTwelveThreeFourteenNinthCoupling

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem first_growing_one_sixteen_twelve_three_fourteen_actual_impossible
    (t L N M V K W v : Nat) (e a p c s f g h i : Nat → Nat)
    (actual : FirstGrowingActualFrame t L N M V v e a p c)
    (original : OriginalFifthActualSuccessorHistory t K W s)
    (hi : Canonical (orbit 196 ((t-3)-1)) i L)
    (hpI : wordPrefix (columnSum i L) 6=[1,3,6,8,13,17])
    (input : FirstGrowingEighthFrame L N M V v
      (columnSum i L) (columnSum h L) (columnSum g L) (columnSum f L)
      (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V))
    (hv : v=1) (hi6 : columnSum i L 6=16)
    (hi7 : columnSum i L 7=12) (hi8 : columnSum i L 8=3)
    (hi9 : columnSum i L 9=14) : False := by
  have _actual_I_retained := hi
  subst v
  have hwide := (oneSixteenZeroPrior% sixteen_seventh_width)
    (columnSum i L) L input.admissible_I input.width hpI hi6
  obtain ⟨r,u,hRactual,hK7,hu,hRp,hKW,_hRwidth,hRS,hRmode⟩ := original.earlier
  have old := actual_bone_growing_earlier_history (t+6) K 0 u r
    hK7 (by decide) hu hRactual
    (by simpa only [Nat.add_zero] using hRp)
  obtain ⟨_hRactual',_hK7',_hj,_hu',_hRp',_ht,
    d,b,terminal,hDRstep,hBDstep,hCBstep,
    hDp,hBp,hCp,_hDlo,_hBlo,_hClo,_hDback,_hBback,_hCback5⟩ := old
  have htime : t+6-2-1=t+3 := by omega
  have hterminal : Canonical (orbit 196 (t+3)) terminal K := by
    simpa only [htime] using hCBstep.1
  obtain ⟨hKV,hcolumns⟩ :=
    (earlierCanonicalAccepted% same_canonical_columns)
      (orbit 196 (t+3)) K V terminal c hterminal actual.c_actual
  subst K
  have hV8 : 8≤V := by
    have hL : 8≤L := actual.previous.2.1
    have hLN := actual.width_EA
    have hNM := actual.width_AP
    have hMV := actual.width_PC
    omega
  have hterminal4 : columnSum terminal V 4=5+u :=
    congrArg (fun xs : List Nat => xs.getD 4 0) hCp
  have hc4 : columnSum c V 4=5 :=
    congrArg (fun xs : List Nat => xs.getD 4 0) actual.prefix_C
  have hu0 : u=0 := by
    have hsame := hcolumns 4 (by omega)
    omega
  subst u
  have hcurrent : wordPrefix (columnSum c V) 6=[1,4,7,4,5,8] := by
    simpa only [Nat.reduceAdd] using actual.prefix_C
  have hterminalPrefix :
      wordPrefix (columnSum terminal V) 6=[1,4,7,4,5,8] := by
    change [columnSum terminal V 0,columnSum terminal V 1,columnSum terminal V 2,
      columnSum terminal V 3,columnSum terminal V 4,columnSum terminal V 5]=_
    rw [hcolumns 0 (by omega),hcolumns 1 (by omega),hcolumns 2 (by omega),
      hcolumns 3 (by omega),hcolumns 4 (by omega),hcolumns 5 (by omega)]
    exact hcurrent
  have hcarry : ∀ i, i≤V →
      DecimalDigits.carry (columnSum terminal V) i=
        DecimalDigits.carry (columnSum c V) i := by
    intro i
    induction i with
    | zero => intro _hi; rfl
    | succ i ih =>
      intro hi
      change (columnSum terminal V i+
          DecimalDigits.carry (columnSum terminal V) i)/10=
        (columnSum c V i+DecimalDigits.carry (columnSum c V) i)/10
      rw [hcolumns i (by omega),ih (by omega)]
  have hterminalBack : DecimalDigits.carry (columnSum terminal V) (V-6)=1 := by
    rw [hcarry (V-6) (Nat.sub_le V 6)]
    exact actual.back_C_six
  rcases hDRstep with ⟨hDactual,_hDsame,_hDwidth,hDR,hDmode,_hRp4,_hDp4,_hDrelation⟩
  rcases hBDstep with ⟨hBactual,_hBsame,_hBwidth,hBD,hBmode,_hDp4',_hBp4,_hBrelation⟩
  rcases hCBstep with ⟨_hCactual,_hCsame,_hCwidth,hCB,hCmode,_hBp4',_hCp4,_hCrelation⟩
  have hsuccessors : OneOriginalSuccessorFrame V W
      (columnSum terminal V) (columnSum b V) (columnSum d V)
      (columnSum r V) (columnSum s W) := {
    width := hV8
    width_RS := hKW
    admissible_C := canonical_admissible _ _ _ hterminal
    admissible_B := canonical_admissible _ _ _ hBactual
    admissible_D := canonical_admissible _ _ _ hDactual
    admissible_R := canonical_admissible _ _ _ hRactual
    admissible_S := canonical_admissible _ _ _ original.s_actual
    mode_C := hCmode
    mode_B := hBmode
    mode_D := hDmode
    mode_R := hRmode
    map_CB := hCB
    map_BD := hBD
    map_DR := hDR
    map_RS := hRS
    prefix_C := hterminalPrefix
    prefix_B := by
      simpa only [Nat.zero_add,Nat.add_zero,Nat.zero_mul,Nat.mul_zero,Nat.sub_zero]
        using hBp
    prefix_D := by
      simpa only [Nat.zero_add,Nat.add_zero,Nat.zero_mul,Nat.mul_zero,Nat.sub_zero]
        using hDp
    prefix_R := by simpa only [Nat.mul_zero,Nat.add_zero] using hRp
    back_C_six := hterminalBack
    terminal_sixth := original.terminal_sixth
  }
  have sameFrame : FirstGrowingEighthFrame L N M V 1
      (columnSum i L) (columnSum h L) (columnSum g L) (columnSum f L)
      (columnSum e L) (columnSum a N) (columnSum p M)
      (columnSum terminal V) := {
    width := input.width
    width_EA := input.width_EA
    width_AP := input.width_AP
    width_PC := input.width_PC
    bit := input.bit
    admissible_I := input.admissible_I
    admissible_H := input.admissible_H
    admissible_G := input.admissible_G
    admissible_F := input.admissible_F
    admissible_E := input.admissible_E
    admissible_A := input.admissible_A
    admissible_P := input.admissible_P
    admissible_C := canonical_admissible _ _ _ hterminal
    mode_I := input.mode_I
    mode_H := input.mode_H
    mode_G := input.mode_G
    mode_F := input.mode_F
    mode_E := input.mode_E
    mode_A := input.mode_A
    mode_P := input.mode_P
    map_IH := input.map_IH
    map_HG := input.map_HG
    map_GF := input.map_GF
    map_FE := input.map_FE
    map_EA := input.map_EA
    map_AP := input.map_AP
    map_PC := by
      intro j hj
      simpa only [hcolumns j hj] using input.map_PC j hj
    low_I_six := input.low_I_six
    low_H_six := input.low_H_six
    low_G_six := input.low_G_six
    low_F_six := input.low_F_six
    low_E_six := input.low_E_six
    low_A_six := input.low_A_six
    low_P_six := input.low_P_six
    back_I_six := input.back_I_six
    back_H_six := input.back_H_six
    back_G_six := input.back_G_six
    back_F_six := input.back_F_six
    back_C_six := hterminalBack
    previous_E := input.previous_E
    previous_A := input.previous_A
    previous_P := input.previous_P
    i_six_lower := input.i_six_lower
    i_six_upper := input.i_six_upper
  }

  have hlower := actual_sixteen_twelve_three_fourteen_tenth_lower
    ((t-3)-1) L i input.width hi hpI hi6 hi7 hi8 hi9
  obtain ⟨_sameFrame,_successors,_hL11,_hbi0,_hbh0,_hp1,_hq1,
      _hH9,_hG9,_hF9,_hE9,_hports,hupper⟩ :=
    twelve_three_fourteen_same_tenth_bound L N M V W
      (columnSum i L) (columnSum h L) (columnSum g L) (columnSum f L)
      (columnSum e L) (columnSum a N) (columnSum p M) (columnSum terminal V)
      (columnSum b V) (columnSum d V) (columnSum r V) (columnSum s W)
      sameFrame hsuccessors (by omega) hpI hi6 hi7 hi8 hi9
  omega

def FirstGrowingOneSixteenTwelveThreeFourteenExcludedHistory
    (t L N M V K W v : Nat) (e a p c s : Nat → Nat) : Prop :=
  FirstGrowingOneSixteenTwelveThreeNinthHistory t L N M V K W v e a p c s ∧
  ∃ f g h i,
    SameNongrowingSixStep t L e f
      [18,13,5,4,9,16+v] [9,6,12,11,14,7+v] ∧
    SameNongrowingSixStep (t-1) L f g
      [9,6,12,11,14,7+v] [4,13,5,15,16,13] ∧
    SameNongrowingSixStep (t-2) L g h
      [4,13,5,15,16,13] [2,6,12,17,7,16] ∧
    SameNongrowingSixStep (t-3) L h i
      [2,6,12,17,7,16] [1,3,6,8,13,17] ∧
    FirstGrowingEighthRestriction L N M V v
      (columnSum i L) (columnSum h L) (columnSum g L) (columnSum f L)
      (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V) ∧
    (columnSum i L 6=16 → columnSum i L 7≠14) ∧
    (columnSum i L 6=16 → columnSum i L 7≠11) ∧
    (columnSum i L 6=16 → columnSum i L 7=12 →
      DecimalDigits.carry (columnSum i L) (L-8)=0 ∧
      ((columnSum i L 8=3 ∧ DecimalDigits.carry (columnSum h L) (L-8)=0 ∧
          columnSum f L 7=4 ∧ columnSum e L 7=9) ∨
       (columnSum i L 8=8 ∧ DecimalDigits.carry (columnSum h L) (L-8)=1 ∧
          columnSum f L 7=6 ∧ columnSum e L 7=13)))
    ∧ (columnSum i L 6=16 → columnSum i L 7=12 → columnSum i L 8=3 →
      columnSum h L 8=8 ∧ DecimalDigits.carry (columnSum h L) (L-9)=0 ∧
      columnSum g L 8=16 ∧ columnSum f L 8=13+DecimalDigits.carry (columnSum g L) (L-9) ∧
      columnSum e L 8=6+2*DecimalDigits.carry (columnSum g L) (L-9)+
        DecimalDigits.carry (columnSum f L) (L-9) ∧
      DecimalDigits.carry (columnSum i L) (L-9)=1 ∧
      11≤columnSum i L 9 ∧ columnSum i L 9≤14)
    ∧ (columnSum i L 6=16 → columnSum i L 7=12 → columnSum i L 8=3 →
      columnSum i L 9≤13)

theorem refine_first_growing_one_sixteen_twelve_three_fourteen_excluded
    (t L N M V K W v : Nat) (e a p c s : Nat → Nat)
    (old : FirstGrowingOneSixteenTwelveThreeNinthHistory
      t L N M V K W v e a p c s) :
    FirstGrowingOneSixteenTwelveThreeFourteenExcludedHistory
      t L N M V K W v e a p c s := by
  obtain ⟨f,g,h,i,hEF,hFG,hGH,hHI,hrestriction,hfourteen,heleven,htwelve,hninth⟩ := old.2
  have prior := old.1.1
  have hnew : columnSum i L 6=16 → columnSum i L 7=12 → columnSum i L 8=3 →
      columnSum i L 9≤13 := by
    intro hi6 hi7 hi8
    obtain ⟨_hH8,_hHr9,_hG8,_hF8,_hE8,_hIr9,_hlo,hupper⟩ :=
      hninth hi6 hi7 hi8
    by_cases hsmall : columnSum i L 9≤13
    · exact hsmall
    · have hi9 : columnSum i L 9=14 := by omega
      exact False.elim (first_growing_one_sixteen_twelve_three_fourteen_actual_impossible
        t L N M V K W v e a p c s f g h i prior.1.1.1 prior.1.2.1
        hHI.1 hHI.2.2.2.2.2 hrestriction.1 prior.1.2.2.1 hi6 hi7 hi8 hi9)
  exact ⟨old,f,g,h,i,hEF,hFG,hGH,hHI,hrestriction,hfourteen,heleven,htwelve,hninth,hnew⟩

end Actual196FirstGrowingOneSixteenTwelveThreeFourteenNinthActual

#print axioms Actual196FirstGrowingOneSixteenTwelveThreeFourteenNinthActual.first_growing_one_sixteen_twelve_three_fourteen_actual_impossible
#print axioms Actual196FirstGrowingOneSixteenTwelveThreeFourteenNinthActual.refine_first_growing_one_sixteen_twelve_three_fourteen_excluded
