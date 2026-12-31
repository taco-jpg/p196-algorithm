import P196.Actual196C2BOneEarlierFifthTerminalLift
import P196.Actual196C2BOneGrowingEarlier
import P196.Actual196C2BOneJZeroPositiveActualBoundary

/-!
Derive the sixth history of the SAME actual j=0/u=0 earlier-five chain.
All original canonical times, three nongrowing maps, prefixes and reverse
ports are retained. The extra input is the original growing R-to-S map
and its terminal sixth-column guard. No historical construction theorem
or inverse enumeration is used.
-/
namespace Actual196C2BOneJZeroEarlierActualSixth
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FourteenSourceEighteenZeroReturn
open Actual196C2BOneGrowingEarlier
open Actual196C2BOneJZeroPositiveBoundaryCoupling
open Actual196C2BOneJZeroPositiveActualBoundary
open Actual196C2BOneEarlierFifthTerminalLift

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem fifth_terminal_width
    (K : Nat) (C : Nat → Nat)
    (hK : 7≤K) (ha : Admissible K C)
    (hp : wordPrefix C 5=[1,4,7,4,5])
    (h5 : 7≤C 5) : 11≤K := by
  have h1 : C 1=4 := congrArg (fun xs : List Nat => xs.getD 1 0) hp
  have h3 : C 3=4 := congrArg (fun xs : List Nat => xs.getD 3 0) hp
  have h4 : C 4=5 := congrArg (fun xs : List Nat => xs.getD 4 0) hp
  apply Classical.byContradiction
  intro hn
  have hc : K=7 ∨ K=8 ∨ K=9 ∨ K=10 := by omega
  rcases hc with rfl | rfl | rfl | rfl
  · have hs := ha.2.2.2.1 1 (by decide)
    simp only [Nat.reduceSub] at hs
    omega
  · have hs := ha.2.2.2.1 3 (by decide)
    simp only [Nat.reduceSub] at hs
    omega
  · have hs := ha.2.2.2.1 3 (by decide)
    simp only [Nat.reduceSub] at hs
    omega
  · have hs := ha.2.2.2.1 4 (by decide)
    simp only [Nat.reduceSub] at hs
    omega

theorem jzero_uzero_earlier_fifth_to_sixth
    (t K W : Nat) (r s : Nat → Nat)
    (old : BOneGrowingEarlierHistory t K 0 0 r)
    (hKW : K+1=W)
    (hRS : ∀ i, i<W →
      nextColumns (columnSum r K) K i=columnSum s W i)
    (hRmode : DecimalDigits.carry (columnSum r K) K=1)
    (hterminal : columnSum s W 5=7 ∨ columnSum s W 5=8) :
    OriginalGrowingSixthHistory t K 0 0 r := by
  obtain ⟨hRactual,hK,hj,hu,hRp,ht,d,b,c,hDRstep,hBDstep,hCBstep,
    hDp,hBp,hCp,hDlo,hBlo,hClo,hDback,hBback,hCback⟩ := old
  have hDactual := hDRstep.1
  have hBactual := hBDstep.1
  have hCactual := hCBstep.1
  have hDR := hDRstep.2.2.2.1
  have hBD := hBDstep.2.2.2.1
  have hCB := hCBstep.2.2.2.1
  have hDmode := hDRstep.2.2.2.2.1
  have hBmode := hBDstep.2.2.2.2.1
  have hCmode := hCBstep.2.2.2.2.1
  have hRa := canonical_admissible _ _ _ hRactual
  have hDa := canonical_admissible _ _ _ hDactual
  have hBa := canonical_admissible _ _ _ hBactual
  have hCa := canonical_admissible _ _ _ hCactual
  have hDback5 : DecimalDigits.carry (columnSum d K) (K-5)=1 := by
    simpa only [Nat.add_zero,Nat.mul_zero] using hDback
  have hBback5 : DecimalDigits.carry (columnSum b K) (K-5)=1 := by
    simpa only [Nat.add_zero,Nat.mul_zero] using hBback
  have hCback5 : DecimalDigits.carry (columnSum c K) (K-5)=0 := by
    simpa only [Nat.add_zero,Nat.mul_zero] using hCback
  have hr0 : columnSum r K 0=9 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) hRp
  have hr1 : columnSum r K 1=14 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) hRp
  have hr2 : columnSum r K 2=18 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) hRp
  have hr3 : columnSum r K 3=16 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) hRp
  have hr4 : columnSum r K 4=4 :=
    congrArg (fun xs : List Nat => xs.getD 4 0) hRp
  have hRlo5 : DecimalDigits.carry (columnSum r K) 5=0 := by
    simp only [DecimalDigits.carry,hr0,hr1,hr2,hr3,hr4,
      Nat.reduceAdd,Nat.reduceDiv]
  have hB5 := (positiveBoundaryAccepted% nongrowing_emission)
    (columnSum c K) K 5 hCa (by omega) hCmode
  have hD5 := (positiveBoundaryAccepted% nongrowing_emission)
    (columnSum b K) K 5 hBa (by omega) hBmode
  have hR5 := (positiveBoundaryAccepted% nongrowing_emission)
    (columnSum d K) K 5 hDa (by omega) hDmode
  simp only [Nat.reduceAdd] at hB5 hD5 hR5
  rw [hCB 5 (by omega),hClo] at hB5
  rw [hBD 5 (by omega),hBlo] at hD5
  rw [hDR 5 (by omega),hDlo] at hR5
  have hCr5 := (positiveBoundaryAccepted% reverse_frame)
    (columnSum c K) K 5 hCa (by omega)
  have hBr5 := (positiveBoundaryAccepted% reverse_frame)
    (columnSum b K) K 5 hBa (by omega)
  have hDr5 := (positiveBoundaryAccepted% reverse_frame)
    (columnSum d K) K 5 hDa (by omega)
  have hRr5 := (positiveBoundaryAccepted% reverse_frame)
    (columnSum r K) K 5 hRa (by omega)
  simp only [Nat.reduceAdd] at hCr5 hBr5 hDr5 hRr5
  rw [hCback5] at hCr5
  rw [hBback5] at hBr5
  rw [hDback5] at hDr5
  have hS5 := (positiveBoundaryAccepted% growing_emission)
    (columnSum r K) K 5 hRa (by omega) (by decide) hRmode
  simp only [Nat.reduceSub] at hS5
  rw [hRS 5 (by omega),hRlo5,hr4] at hS5
  have hbits (q : Nat → Nat) (ha : Admissible K q)
      (i : Nat) (hi : i≤K) : DecimalDigits.carry q i<2 := by
    have hbound := DecimalDigits.carry_bounded q K ha.2.2.1 i hi
    omega
  have hcb := hbits (columnSum c K) hCa (K-6) (Nat.sub_le K 6)
  have hbb := hbits (columnSum b K) hBa (K-6) (Nat.sub_le K 6)
  have hdb := hbits (columnSum d K) hDa (K-6) (Nat.sub_le K 6)
  have hnb := hbits (columnSum r K) hRa (K-6) (Nat.sub_le K 6)
  have hv := hbits (columnSum r K) hRa (K-5) (Nat.sub_le K 5)
  obtain ⟨hC5,hC6,hCnext,hRnext,_hRcases⟩ :=
    earlier_fifth_terminal_sixth_lift
      (columnSum c K 5) (columnSum b K 5) (columnSum d K 5)
      (columnSum r K 5) (columnSum s W 5)
      (DecimalDigits.carry (columnSum c K) (K-6))
      (DecimalDigits.carry (columnSum b K) (K-6))
      (DecimalDigits.carry (columnSum d K) (K-6))
      (DecimalDigits.carry (columnSum r K) (K-6))
      (DecimalDigits.carry (columnSum r K) (K-5))
      hcb hbb hdb hnb hv hCr5 hB5 hBr5 hD5 hDr5 hR5 hRr5 hS5 hterminal
  have hClo6 : DecimalDigits.carry (columnSum c K) 6=0 := by
    change SevenColumn.carry (columnSum c K 5)
      (DecimalDigits.carry (columnSum c K) 5)=0
    simpa only [hClo] using hCnext
  have hRlo6 : DecimalDigits.carry (columnSum r K) 6=
      DecimalDigits.carry (columnSum r K) (K-5) := by
    change SevenColumn.carry (columnSum r K 5)
      (DecimalDigits.carry (columnSum r K) 5)=_
    simpa only [hRlo5] using hRnext
  have hK11 : 11≤K := fifth_terminal_width K (columnSum c K) hK hCa
    (by simpa only [Nat.add_zero] using hCp) (by omega)
  refine ⟨hRactual,hK,hj,hu,hRp,ht,d,b,c,hDRstep,hBDstep,hCBstep,
    hDp,hBp,hCp,hDlo,hBlo,hClo,hDback,hBback,hCback,hK11,
    DecimalDigits.carry (columnSum r K) (K-5),hv,rfl,hRlo6,?_,?_,?_⟩
  · simpa only [Nat.add_zero,Nat.mul_zero,Nat.zero_add] using hC5
  · simpa only [Nat.add_zero,Nat.mul_zero,Nat.zero_add] using hC6
  · simpa only [Nat.add_zero,Nat.mul_zero,Nat.zero_add] using hClo6

#print axioms jzero_uzero_earlier_fifth_to_sixth
end Actual196C2BOneJZeroEarlierActualSixth
