import P196.Foundations.LychrelDigitSums

/-! The repeated Q5-to-Q0 branch cannot reach the next A midpoint.
This is one finite conditional gap using the same actual A/E/U rows. -/
namespace P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZeroCenterGap
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem half_boundary_cases (A k : Nat)
    (hBefore : k<A/2) (hNot : ¬ k+1<A/2) :
    A=2*(k+1) ∨ A=2*(k+1)+1 := by
  omega

private theorem incompatible_a_values (x b : Nat)
    (hx : x=5 ∨ x=14) (_hb : b≤1) (heq : x=3+9*b) : False := by
  omega

theorem physical_repeat_zero_center_gap
    (a e u : Nat → Nat) (A E L k : Nat)
    (ha : Admissible A a) (he : Admissible E e) (hu : Admissible L u)
    (hAE : E=A+1) (hEL : L=E+1)
    (heg : carry e E=1)
    (heu : ∀ m, m<L → nextColumns e E m=u m)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hBefore : k<A/2)
    (hAK : a k=5 ∨ a k=14)
    (hAP : a (k+1)=3+9*carry a (A-(k+1)))
    (hEP : e (k+1)=8)
    (hELow : carry e ((k+1)+1)=0)
    (hEBack : carry e (E-(k+1))=0)
    (hULow : carry u ((k+1)+1)=0)
    (hTLow : carry (nextColumns u L) ((k+1)+1)=0)
    (hRLow : carry (nextColumns (nextColumns u L) L) ((k+1)+1)=1)
    (hRBack : carry (nextColumns (nextColumns u L) L) (L-((k+1)+1))=1) :
    k+1<A/2 := by
  apply Classical.byContradiction
  intro hNot
  have hCases := half_boundary_cases A k hBefore hNot
  rcases hCases with hEven | hOdd
  · have hpA : k+1<A := by omega
    have hIndex : A-1-(k+1)=k := by omega
    have hSym := ha.2.2.2.1 (k+1) hpA
    rw [hIndex] at hSym
    have hBit : carry a (A-(k+1))≤1 :=
      carry_bounded a A ha.2.2.1 (A-(k+1)) (Nat.sub_le A (k+1))
    exact incompatible_a_values (a k) _ hAK hBit (hSym.symm.trans hAP)
  · let p := k+1
    let r := p+1
    let T := nextColumns u L
    let R := nextColumns T L
    have hParity : A=2*p+1 := hOdd
    have hrPos : 0<r := Nat.zero_lt_succ p
    have hrE : r<E := by dsimp [r,p]; omega
    have hrL : r<L := by omega
    have hPrev : r-1=p := Nat.add_sub_cancel p 1
    have hEIndex : E-1-r=p := by omega
    have hECenter : E-r=r := by omega
    have hENext : E-p=r+1 := by omega
    have hInner : L-1-r=r := by omega
    have hOuter : L-r=r+1 := by omega
    have heP : e p=8 := hEP
    have heLowR : carry e r=0 := hELow
    have heNextR : carry e (r+1)=0 := by
      have h := hEBack
      change carry e (E-p)=0 at h
      simpa only [hENext] using h
    have heR : e r=8 := by
      have hSym := he.2.2.2.1 r hrE
      rw [hEIndex] at hSym
      exact hSym.trans heP
    have huR : u r=16 := by
      have hEmission := next_column_overflow_interior e E r hrPos hrE
        he.2.2.2.1 heg
      rw [heu r hrL,hPrev,hECenter,heR,heP,heLowR,heNextR] at hEmission
      omega
    have huLowR : carry u r=0 := hULow
    have htLowR : carry T r=0 := hTLow
    have hrLowR : carry R r=1 := hRLow
    have hTAdm : Admissible L T := by
      simpa [nextWidth,hU0] using NormalizationBridge.admissible_next u L hu
    have hTNG : carry T L=0 := hT0
    have htR : T r=12 := by
      have hEmission := folded_emission_no_overflow u L r hrL hu.2.2.2.1 hU0
      change T r=(u r+carry u r)%10+(u r+carry u (L-1-r))%10 at hEmission
      simpa only [hInner,huR,huLowR] using hEmission
    have hrR : R r=4 := by
      have hEmission := folded_emission_no_overflow T L r hrL hTAdm.2.2.2.1 hTNG
      change R r=(T r+carry T r)%10+(T r+carry T (L-1-r))%10 at hEmission
      simpa only [hInner,htR,htLowR] using hEmission
    have hHigh : carry R (r+1)=1 := by
      have h := hRBack
      change carry R (L-r)=1 at h
      simpa only [hOuter] using h
    have hNext : carry R (r+1)=0 := by
      change (R r+carry R r)/10=0
      rw [hrR,hrLowR]
    omega

end P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZeroCenterGap

#print axioms P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZeroCenterGap.physical_repeat_zero_center_gap
