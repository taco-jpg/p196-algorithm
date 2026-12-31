import P196.Actual196C2BOneJZeroPositiveBoundaryCoupling
import P196.Actual196C2BOneJZeroFirstGrowingEighthActual
import P196.Actual196FourteenSourceEighteenZeroReturnStructure

/-!
A canonical SAME-C attachment of the positive boundary contradiction.
The complete historical BOneGrowingSixthHistory definition is retained below
under a local name, with zero independent credit for that definition.
No historical construction theorem is imported or assumed accepted.
The supplied actual successor history keeps all its original maps and modes.
The terminal canonical C is identified by its actual time and width before
the two selected coefficients are transported. The original FirstHit
supplier remains a separate prerequisite; no unconditional entrance is asserted.
-/
namespace Actual196C2BOneJZeroPositiveActualBoundary

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FourteenSourceEighteenZeroReturn
open Actual196C2BOneJZeroFirstGrowingEighthActual
open Actual196C2BOneJZeroFirstGrowingPositivePorts
open Actual196C2BOneJZeroPositiveBoundaryCoupling

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-- Exact definition-only reuse from source414853, with the local name changed. -/
def OriginalGrowingSixthHistory
    (t L j u : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d L ∧ 7≤L ∧ j<2 ∧ u<2 ∧
  wordPrefix (columnSum d L) 5=[9,14,18,16,4+j+9*u] ∧ 3≤t ∧
  ∃ e f a,
    SameNongrowingFourStep t L d e L [9,14,18,16] [4,17,8,18] ∧
    SameNongrowingFourStep (t-1) L e f L [4,17,8,18] [2,8,14,8] ∧
    SameNongrowingFourStep (t-2) L f a L [2,8,14,8] [1,4,7,4] ∧
    wordPrefix (columnSum e L) 5=[4,17,8,18,1+j+5*u-j*u] ∧
    wordPrefix (columnSum f L) 5=[2,8,14,8,10+j+3*u-j*u] ∧
    wordPrefix (columnSum a L) 5=[1,4,7,4,5+u] ∧
    DecimalDigits.carry (columnSum e L) 5=0 ∧
    DecimalDigits.carry (columnSum f L) 5=1 ∧
    DecimalDigits.carry (columnSum a L) 5=0 ∧
    DecimalDigits.carry (columnSum e L) (L-5)+j+u=1+2*j*u ∧
    DecimalDigits.carry (columnSum f L) (L-5)+j+u=1+j*u ∧
    DecimalDigits.carry (columnSum a L) (L-5)+j*u=j+u ∧
    11≤L ∧ ∃ v, v<2 ∧
      DecimalDigits.carry (columnSum d L) (L-5)=v ∧
      DecimalDigits.carry (columnSum d L) 6=v ∧
      columnSum a L 5+j*u=7+3*j+3*u+v ∧
      DecimalDigits.carry (columnSum a L) (L-6)+j+u=1+2*j*u ∧
      DecimalDigits.carry (columnSum a L) 6+j*u=j+u

structure OriginalActualSuccessorHistory
    (t K W : Nat) (s : Nat → Nat) : Prop where
  s_actual : Canonical (orbit 196 (t+7)) s W
  earlier : ∃ r u,
    OriginalGrowingSixthHistory (t+6) K 0 u r ∧
    K+1=W ∧ nextWidth (columnSum r K) K=W ∧
    (∀ i, i<W → nextColumns (columnSum r K) K i=columnSum s W i) ∧
    DecimalDigits.carry (columnSum r K) K=1
  terminal_sixth : columnSum s W 5=7 ∨ columnSum s W 5=8

private theorem same_canonical_columns
    (n K V : Nat) (a c : Nat → Nat)
    (ha : Canonical n a K) (hc : Canonical n c V) :
    K=V ∧ ∀ i, i<K → columnSum a K i=columnSum c V i := by
  have hKV : K=V :=
    (DecimalQuantitativeMass.decimalLength_of_canonical n a K ha).symm.trans
      (DecimalQuantitativeMass.decimalLength_of_canonical n c V hc)
  subst V
  have hdigits := DecimalDigits.value_injective a c K ha.2.1 hc.2.1
    (ha.2.2.2.trans hc.2.2.2.symm)
  refine ⟨rfl,?_⟩
  intro i hi
  change a i+a (K-1-i)=c i+c (K-1-i)
  rw [hdigits i hi,hdigits (K-1-i) (by omega)]

theorem first_growing_positive_actual_successor_impossible
    (t L N M V K W v : Nat)
    (e a p c s I H G F : Nat → Nat)
    (actual : FirstGrowingActualFrame t L N M V v e a p c)
    (positive : FirstGrowingPositivePortFrame L N M V v I H G F
      (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V))
    (original : OriginalActualSuccessorHistory t K W s) : False := by
  obtain ⟨r,u,old,hKW,_hRwidth,hRS,hRmode⟩ := original.earlier
  obtain ⟨hRactual,_hK7,_hj,_hu,hRp,_ht,d,b,terminal,hDRstep,hBDstep,hCBstep,
    hDp,hBp,hCp,_hDlo,_hBlo,_hClo,_hDback,_hBback,_hCback5,
    hK11,_z,_hz,_hRback5,_hRlo6,_hCsix,hCback6,_hClo6⟩ := old
  have htime : t+6-2-1=t+3 := by omega
  have hterminal : Canonical (orbit 196 (t+3)) terminal K := by
    simpa only [htime] using hCBstep.1
  obtain ⟨hKV,hcolumns⟩ :=
    same_canonical_columns (orbit 196 (t+3)) K V terminal c
      hterminal actual.c_actual
  subst K
  have hterminal4 : columnSum terminal V 4=5+u :=
    congrArg (fun xs : List Nat => xs.getD 4 0) hCp
  have hc4 : columnSum c V 4=5 :=
    congrArg (fun xs : List Nat => xs.getD 4 0) actual.prefix_C
  have hu0 : u=0 := by
    have hsame := hcolumns 4 (by omega)
    omega
  subst u
  have hcurrent : wordPrefix (columnSum c V) 6=[1,4,7,4,5,7] := by
    simpa only [positive.selected_zero,Nat.add_zero] using actual.prefix_C
  have hterminalPrefix : wordPrefix (columnSum terminal V) 6=[1,4,7,4,5,7] := by
    change [columnSum terminal V 0,columnSum terminal V 1,columnSum terminal V 2,
      columnSum terminal V 3,columnSum terminal V 4,columnSum terminal V 5]=_
    rw [hcolumns 0 (by omega),hcolumns 1 (by omega),hcolumns 2 (by omega),
      hcolumns 3 (by omega),hcolumns 4 (by omega),hcolumns 5 (by omega)]
    exact hcurrent
  rcases hDRstep with ⟨hDactual,_hDsame,_hDwidth,hDR,hDmode,_hRp4,_hDp4,_hDrelation⟩
  rcases hBDstep with ⟨hBactual,_hBsame,_hBwidth,hBD,hBmode,_hDp4',_hBp4,_hBrelation⟩
  rcases hCBstep with ⟨_hCactual,_hCsame,_hCwidth,hCB,hCmode,_hBp4',_hCp4,_hCrelation⟩
  have hsuccessors : OriginalJZeroSuccessorFrame V W
      (columnSum terminal V) (columnSum b V) (columnSum d V)
      (columnSum r V) (columnSum s W) := {
    width := by omega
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
    prefix_R := by
      simpa only [Nat.zero_add,Nat.add_zero,Nat.zero_mul,Nat.mul_zero] using hRp
    back_C_six := by
      simpa only [Nat.zero_add,Nat.add_zero,Nat.zero_mul,Nat.mul_zero] using hCback6
    terminal_sixth := original.terminal_sixth
  }
  have hc := first_growing_positive_terminal_cases L N M V v I H G F
    (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V) positive
  have hsame6 := hcolumns 6 (by omega)
  have hsame7 := hcolumns 7 (by omega)
  have hterminalCases :
      (columnSum terminal V 6=9 ∧
        (columnSum terminal V 7=10 ∨ columnSum terminal V 7=11)) ∨
      columnSum terminal V 6=10 := by
    rw [hsame6,hsame7]
    exact hc
  exact positive_terminal_successor_contradiction V W
    (columnSum terminal V) (columnSum b V) (columnSum d V)
    (columnSum r V) (columnSum s W) hsuccessors hterminalCases

#print axioms first_growing_positive_actual_successor_impossible

end Actual196C2BOneJZeroPositiveActualBoundary
