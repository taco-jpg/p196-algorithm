import P196.Actual196FourteenSourceEighteenZeroReturnStructure
import P196.Actual196BSecondNongrowingRootOneNongrowingUniqueness

/-! A targeted missing incoming branch: actual [14,13,0,0] is impossible.
The proof uses the accepted original nongrowing relation, without a new
inverse table or a replacement reverse-add operation. -/
namespace P196.Actual196NongrowthAdjacency.FourteenThirteenZeroZeroExclusion
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem nongrowing_fourteen_thirteen_zero_zero_impossible
    (s : List Nat) (h : NoOverflow [14,13,0,0] s 0 0) : False := by
  obtain ⟨A,B,C,D,p,q,j,n,_hs,hA,hB,hC,_hD,hp,hq,hj,_hn,
    hy0,hv0,hy1,hv1,hy2,hv2,hy3,hv3⟩ :=
    nongrowing_four_view 14 13 0 0 s h
  obtain ⟨first,port,_low⟩ := nongrowing_inverse_unique 14 A 0 0 p
    (by decide) (by decide) (by decide) hA (by decide) hp hy0 hv0
  have hA7 : A=7 := by simpa using first
  have hp0 : p=0 := by simpa using port
  rcases hA7 with rfl
  rcases hp0 with rfl
  change 13=lowDigit B 0+lowDigit B q at hv1
  obtain ⟨second,port2,_low2⟩ := nongrowing_inverse_unique 13 B 0 0 q
    (by decide) (by decide) (by decide) hB (by decide) hq hy1 hv1
  have hB6 : B=6 := by simpa using second
  have hq1 : q=1 := by simpa using port2
  rcases hB6 with rfl
  rcases hq1 with rfl
  change 0=lowDigit C 0+lowDigit C j at hv2
  have third : C=10 ∧ j=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2
    omega
  rcases third with ⟨rfl,rfl⟩
  change 0=lowDigit D 1+lowDigit D n at hv3
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3
  omega

theorem actual_fourteen_thirteen_zero_zero_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 4≤L)
    (can : Canonical (orbit 196 t) d L)
    (word : wordPrefix (columnSum d L) 4=[14,13,0,0]) : False := by
  have wide : 5≤L := by
    by_cases enough : 5≤L
    · exact enough
    · have eq : L=4 := by omega
      have first := congrArg (fun s : List Nat => s.getD 0 0) word
      have fourth := congrArg (fun s : List Nat => s.getD 3 0) word
      change columnSum d L 0=14 at first
      change columnSum d L 3=0 at fourth
      have mirror := columnSum_symmetric d L 0 (by omega)
      rw [eq] at first fourth mirror
      change columnSum d 4 0=columnSum d 4 3 at mirror
      omega
  obtain ⟨e,K,_can,_join,_width,_map,_mode,no⟩ :=
    actual_nongrowing_four_relation t L 14 13 0 0 d wide can word
      (by
        intro q K admissible _wide hpImage
        have head := congrArg (fun s : List Nat => s.getD 0 0) hpImage
        change nextColumns q K 0=14 at head
        exact forward_head_gt_ten_nongrowing q K admissible (by omega))
  exact nongrowing_fourteen_thirteen_zero_zero_impossible _ no

#print axioms nongrowing_fourteen_thirteen_zero_zero_impossible
#print axioms actual_fourteen_thirteen_zero_zero_impossible
end P196.Actual196NongrowthAdjacency.FourteenThirteenZeroZeroExclusion
