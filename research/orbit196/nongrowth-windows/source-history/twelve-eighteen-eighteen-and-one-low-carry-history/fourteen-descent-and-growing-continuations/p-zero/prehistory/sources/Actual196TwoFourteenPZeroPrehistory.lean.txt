import P196.Actual196TwoFourteenOuterResiduals

/-! Exact predecessor of the p=0 residual, using the checked inverse API. -/
namespace Actual196TwoFourteenPZeroPrehistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196FourteenSourceEighteenZeroReturn
open Actual196TwoFourteenOuterDescent

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem pzero_nongrowing_source
    (z r a b c : Nat) (hz : z < 2) (hr : r < 2)
    (ha : a < 2) (hb : b < 2) (hc : c < 2) (s : List Nat)
    (h : NoOverflow [12,7+9*a,4+2*z+9*b,2+3*z+2*r+9*c] s 0 0) :
    s = [6,3+5*a,10*(1-a)+2+z+4*b,
      10*b+(1+a+3*z+2*r+9*c)/2] := by
  obtain ⟨A,B,C,D,p,q,j,n,hs,hA,hB,hC,hD,hp,hq,hj,hn,
    hy0,hv0,hy1,hv1,hy2,hv2,hy3,hv3⟩ :=
    nongrowing_four_view 12 (7+9*a) (4+2*z+9*b) (2+3*z+2*r+9*c) s h
  obtain ⟨heqA,hportA,_hcarryA⟩ := nongrowing_inverse_unique 12 A 0 0 p
    (by decide) (by decide) (by decide) hA (by decide) hp hy0 hv0
  have hA6 : A = 6 := by simpa using heqA
  have hp0 : p = 0 := by simpa using hportA
  rcases hA6 with rfl
  rcases hp0 with rfl
  change 7+9*a = lowDigit B 0 + lowDigit B q at hv1
  obtain ⟨heqB,hportB,hcarryB⟩ := nongrowing_inverse_unique (7+9*a) B 0 0 q
    (by omega) (by omega) (by omega) hB (by decide) hq hy1 hv1
  have hBform : B = 3+5*a := by omega
  have hqform : q = 1-a := by omega
  change 4+2*z+9*b = lowDigit C (SevenColumn.carry B 0) + lowDigit C j at hv2
  rw [hcarryB] at hv2
  have hy2' : SevenColumn.carry C j = 1-a := hy2.trans hqform
  obtain ⟨heqC,hportC,hcarryC⟩ := nongrowing_inverse_unique (4+2*z+9*b) C 0 (1-a) j
    (by omega) (by omega) (by omega) hC (by decide) hj hy2' hv2
  have hCform : C = 10*(1-a)+2+z+4*b := by omega
  have hjform : j = b := by omega
  change 2+3*z+2*r+9*c =
    lowDigit D (SevenColumn.carry C (SevenColumn.carry B 0)) + lowDigit D n at hv3
  rw [hcarryB,hcarryC] at hv3
  have hy3' : SevenColumn.carry D n = b := hy3.trans hjform
  obtain ⟨heqD,_hportD,_hcarryD⟩ :=
    nongrowing_inverse_unique (2+3*z+2*r+9*c) D (1-a) b n
      (by omega) (by omega) (by omega) hD (by omega) hn hy3' hv3
  have hDform : D = 10*b+(1+a+3*z+2*r+9*c)/2 := by omega
  simpa only [hBform,hCform,hDform] using hs

def PZeroPrevious (t L z r a b c : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
    nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K = 0 ∧
    NoOverflow [12,7+9*a,4+2*z+9*b,2+3*z+2*r+9*c]
      (wordPrefix (columnSum e K) 4) 0 0 ∧
    wordPrefix (columnSum e K) 4 =
      [6,3+5*a,10*(1-a)+2+z+4*b,10*b+(1+a+3*z+2*r+9*c)/2]

theorem actual_pzero_nongrowing_predecessor
    (t L z r a b c : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hz : z < 2) (hr : r < 2) (ha : a < 2) (hb : b < 2) (hc : c < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 =
      [12,7+9*a,4+2*z+9*b,2+3*z+2*r+9*c]) :
    PZeroPrevious t L z r a b c d := by
  obtain ⟨e,K,he,hKL,hw,hcols,ho,hno⟩ :=
    actual_nongrowing_four_relation t L 12 (7+9*a) (4+2*z+9*b)
      (2+3*z+2*r+9*c) d hL hd hp
      (mode_twelve_four (7+9*a) (4+2*z+9*b) (2+3*z+2*r+9*c))
  exact ⟨e,K,he,hKL,hw,hcols,ho,hno,
    pzero_nongrowing_source z r a b c hz hr ha hb hc _ hno⟩

/-- Retain the original interface together with its genuine next predecessor. -/
theorem pzero_actual_source_refined
    (t L J7 z r a b c n7 : Nat) (e7 : Nat → Nat)
    (history : PZeroActualSource t L J7 z r a b c n7 e7) :
    PZeroActualSource t L J7 z r a b c n7 e7 ∧
      PZeroPrevious (t-7) J7 z r a b c e7 := by
  have keep := history
  obtain ⟨he,_hJL,hJ,hz,hr,hports,_hcarry,hprefix⟩ := history
  exact ⟨keep,actual_pzero_nongrowing_predecessor (t-7) J7 z r a b c e7 hJ
    hz hr hports.1 hports.2.1 hports.2.2.1 he hprefix⟩

#print axioms pzero_nongrowing_source
#print axioms actual_pzero_nongrowing_predecessor
#print axioms pzero_actual_source_refined

end Actual196TwoFourteenPZeroPrehistory
