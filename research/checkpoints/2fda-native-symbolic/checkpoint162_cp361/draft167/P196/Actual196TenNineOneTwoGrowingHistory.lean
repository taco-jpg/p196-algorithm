import Lean
import P196.Actual196TwoFourteenOuterOneZeroFiveFamilyTenNineZeroMode

/-!
Continue the surviving actual [10,9,1,2] row on its SAME predecessor.
The accepted generic [5,4,10] obstruction removes its nongrowing mode.
The genuine growing source has prefix [9,9,11,9*z], z<2, with the full
canonical map, strict earlier time, width relation and terminal carry.
Both z values remain. No whole C9 or original196 exclusion is claimed.

The first three nongrowing cells specialize accepted inverse/zero-port
APIs. The first two growing cells reuse the exact accepted TenNineOne
proof scaffold; only the terminal emission2 is new. Its head-ten frame
is imported privately, not copied. The accepted generic five-family
obstruction is reused with zero new generic arithmetic credit.
-/
namespace Actual196TenNineOneTwoGrowingHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (NoOverflow OverflowTail)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneLowFourStepMode
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneGrowingRestriction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "tenTwoPrior%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196TwoFourteenPZeroAOneTenNineOne
    (`Actual196TwoFourteenPZeroAOne ++ n.getId)))

private theorem ten_nine_one_nongrowing_prefix
    (s : List Nat) (h : NoOverflow [10,9,1] s 0 0) :
    s=[5,4,10] := by
  obtain ⟨A,p,_s1,hs0,hA,hp,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨hAe,hp0,hlo0⟩ := nongrowing_inverse_unique 10 A 0 0 p
    (by decide) (by decide) (by decide) hA (by decide) hp hy0 hv0
  have h0 : A=5 := by simpa using hAe
  have hpz : p=0 := by simpa using hp0
  rw [hlo0,hpz] at tail0
  obtain ⟨B,q,_s2,hs1,hB,hq,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨h1,hq1,hlo1⟩ := nine_zero_ports B q hB hq hy1 hv1
  rw [hlo1,hq1] at tail1
  obtain ⟨C,z,s3,hs2,hC,hz,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨hCe,_hz1,_hlo2⟩ := nongrowing_inverse_unique 1 C 0 1 z
    (by decide) (by decide) (by decide) hC (by decide) hz hy2 hv2
  have h2 : C=10 := by simpa using hCe
  have hnil : s3=[] := by cases tail2; rfl
  rw [hs0,hs1,hs2,hnil,h0,h1,h2]

private theorem ten_nine_one_two_growing_source
    (s : List Nat) (h : OverflowTail [9,1,2] s 9 0 1) :
    ∃ z n, z<2 ∧ n<2 ∧ s=[9,11,9*z] ∧
      SevenColumn.carry (9*z) 1=z ∧ SevenColumn.carry (9*z) n=z := by
  obtain ⟨A,p,_s1,hs0,hA,hp,hy0,hv0,tail0⟩ := overflow_uncons h
  change (9+p)/10=1 at hy0
  have hp1 : p=1 := by omega
  change 9=A%10+(9+p)%10 at hv0
  have hdivA := Nat.mod_add_div A 10
  have hA9 : A=9 := by omega
  obtain ⟨B,q,_s2,hs1,hB,hq,hy1,hv1,tail1⟩ := overflow_uncons tail0
  change (A+q)/10=p at hy1
  have hq1 : q=1 := by omega
  rw [hA9,hq1] at hv1
  change 1=B%10 at hv1
  obtain ⟨C,z,s3,hs2,hC,hz,hy2,hv2,tail2⟩ := overflow_uncons tail1
  change (B+z)/10=q at hy2
  have hdivB := Nat.mod_add_div B 10
  have hB11 : B=11 := by omega
  rw [hA9,hB11] at hv2
  change 2=(C+1)%10+(11+z)%10 at hv2
  have hmod : (11+z)%10=1+z := by omega
  rw [hmod] at hv2
  obtain ⟨n,hn,hterminal⟩ := tail2.outer_carry
  change (C+n)/10=z at hterminal
  have hdivC := Nat.mod_add_div (C+1) 10
  have hCeq : C=9*z := by
    have hbits : z=0 ∨ z=1 := by omega
    rcases hbits with hz0 | hz1
    · have hterm0 : (C+n)/10=0 := by simpa only [hz0] using hterminal
      have hC0 : C=0 := by omega
      simpa only [hz0,Nat.mul_zero] using hC0
    · have hC9 : C=9 := by omega
      simpa only [hz1,Nat.mul_one] using hC9
  have hnil : s3=[] := by cases tail2; rfl
  refine ⟨z,n,hz,hn,?_,?_,?_⟩
  · rw [hs0,hs1,hs2,hnil,hA9,hB11,hCeq]
  · rcases (show z=0 ∨ z=1 from by omega) with rfl | rfl <;> decide
  · change (9*z+n)/10=z
    simpa only [hCeq] using hterminal

private theorem nine_nine_eleven_zero_bit_width
    (q : Nat → Nat) (K z : Nat) (ha : Admissible K q)
    (hK : 4≤K) (_hz : z<2)
    (hp : wordPrefix q 4=[9,9,11,9*z]) : 7≤K := by
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hp
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) hp
  have h3 := congrArg (fun s : List Nat => s.getD 3 0) hp
  change q 1=9 at h1
  change q 2=11 at h2
  change q 3=9*z at h3
  by_cases hwide : 7≤K
  · exact hwide
  · exfalso
    have hc : K=4 ∨ K=5 ∨ K=6 := by omega
    rcases hc with hfour | hfive | hsix
    · have hsym := ha.2.2.2.1 1 (by omega)
      have he : q 1=q 2 := by simpa only [hfour] using hsym
      omega
    · have hcenter := ha.2.2.2.2 2 (by omega) (by omega)
      rw [h2] at hcenter
      change 1=0 at hcenter
      omega
    · have hsym := ha.2.2.2.1 2 (by omega)
      have he : q 2=q 3 := by simpa only [hsix] using hsym
      omega

def TenNineOneTwoGrowingHistory
    (t L : Nat) (d : Nat → Nat) : Prop :=
  0<t ∧ 8≤L ∧ ∃ (e : Nat → Nat) (K z n : Nat),
    Canonical (orbit 196 (t-1)) e K ∧ K+1=L ∧ 7≤K ∧ z<2 ∧ n<2 ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ j, j<L → nextColumns (columnSum e K) K j=columnSum d L j) ∧
    DecimalDigits.carry (columnSum e K) K=1 ∧
    wordPrefix (columnSum e K) 4=[9,9,11,9*z] ∧
    OverflowTail [9,1,2] (segment (columnSum e K) 1 3) 9 0 1 ∧
    SevenColumn.carry (9*z) 1=z ∧ SevenColumn.carry (9*z) n=z

theorem actual_ten_nine_one_two_growing_history
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[10,9,1,2]) :
    TenNineOneTwoGrowingHistory t L d := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,hcols⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hw
  have hmax : nextWidth q K≤K+1 := by unfold nextWidth; split <;> omega
  have hK : 4≤K := by omega
  have hip := (image_four q K L d (by omega) hcols).trans hp
  have hb := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
  have ho : DecimalDigits.carry q K=1 := by
    by_cases hz : DecimalDigits.carry q K=0
    · have hKL : K=L := by simpa [nextWidth,hz] using hw
      have hp3 := congrArg (List.take 3) hip
      change wordPrefix (nextColumns q K) 3=[10,9,1] at hp3
      have hno := nongrowing_prefix q K 3 [10,9,1] ha (by omega) hz hp3
      have hs := ten_nine_one_nongrowing_prefix _ hno
      exact False.elim
        (Actual196TwoFourteenOuterOneZero.actual_five_family_five_four_ten_prefix_impossible
          (t-1) K e (by omega) he hs)
    · omega
  have hKL : K+1=L := by simpa [nextWidth,ho] using hw
  obtain ⟨hzero,htail⟩ :=
    (tenTwoPrior% ten_head_growing_four_frame) 9 1 2 q K ha hK ho hip
  obtain ⟨z,n,hz,hn,hs,hlow,hterminal⟩ := ten_nine_one_two_growing_source _ htail
  have h1 := congrArg (fun s : List Nat => s.getD 0 0) hs
  have h2 := congrArg (fun s : List Nat => s.getD 1 0) hs
  have h3 := congrArg (fun s : List Nat => s.getD 2 0) hs
  change q 1=9 at h1
  change q 2=11 at h2
  change q 3=9*z at h3
  have hpq : wordPrefix q 4=[9,9,11,9*z] := by
    rw [prefix_four,hzero,h1,h2,h3]
  have hK7 := nine_nine_eleven_zero_bit_width q K z ha hK hz hpq
  exact ⟨ht,by omega,e,K,z,n,he,hKL,hK7,hz,hn,hw,hcols,ho,hpq,htail,hlow,hterminal⟩

end Actual196TenNineOneTwoGrowingHistory

#print axioms Actual196TenNineOneTwoGrowingHistory.actual_ten_nine_one_two_growing_history
