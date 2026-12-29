import Lean
import P196.Direct196Overflow.BTenEighteenZeroNineReturn
import P196.Actual196FourteenSourceNineReturnSlice08
import P196.Actual196NongrowthAdjacency.FiveThirteenShiftedExclusion

/-! SOURCE_ONLY_UNCOMPILED. Root95's all-width29128 exclusion.
The new shifted513 helper is authored separately by M191. Existing CP151
exclusions and generic inverse/growing-balance theorems are reused directly.
Every predecessor used below is the SAME actual canonical predecessor. -/

namespace P196.Actual196NongrowthAdjacency.TwoNineTwelveEightExclusion
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open Actual196FourteenSourceNineReturnSlice
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open P196.Actual196NongrowthAdjacency.FiveThirteenShiftedExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

macro "twoNineEightRoom[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  let space := `Direct196Overflow.BTenEighteenZeroNineReturn
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

private theorem eleven_seven_shifted_nongrowing_source
    (b c : Nat) (hb : b < 2) (hc : c < 2)
    (s : List Nat)
    (h : SevenColumn.NoOverflow [11,7,5+9*b,3+9*c] s 0 0) :
    s = [5,13,12+4*b,1+10*b+4*c] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique (11) a0 0 0 z0
    (by omega) (by omega) (by omega) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 5 := by omega
  have hz0' : z0 = 1 := by omega
  rw [hlow0,hz0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique (7) a1 0 1 z1
    (by omega) (by omega) (by omega) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 13 := by omega
  have hz1' : z1 = 1 := by omega
  rw [hlow1,hz1'] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique (5+9*b) a2 1 1 z2
    (by omega) (by omega) (by omega) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 12+4*b := by omega
  have hz2' : z2 = b := by omega
  rw [hlow2,hz2'] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨heq3,_hport3,_hlow3⟩ := nongrowing_inverse_unique (3+9*c) a3 1 b z3
    (by omega) (by omega) (by omega) ha3 (by decide) hz3 hy3 hv3
  have h3 : a3 = 1+10*b+4*c := by omega
  cases tail3
  rw [hs0,hs1,hs2,hs3,h0,h1,h2,h3]

theorem actual196_eleven_seven_shifted_impossible
    (k W b c : Nat) (d : Nat → Nat) (hW : 7 ≤ W)
    (hb : b < 2) (hc : c < 2)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 4 = [11,7,5+9*b,3+9*c]) :
    False := by
  have hk := actual_width_four_positive k W d (by omega) hcanon
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns k W d hk hcanon
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = W at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 6 ≤ K := by omega
  have hip := (image_four q K W d (by omega) hcols).trans hprefix
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hip
  change nextColumns q K 0 = 11 at h0
  have ho := forward_head_gt_ten_nongrowing q K ha (by omega)
  have hKW : K = W := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_prefix q K 4 [11,7,5+9*b,3+9*c] ha
    (by omega) ho hip
  have hsource := eleven_seven_shifted_nongrowing_source b c hb hc _ hno
  by_cases hc0 : c = 0
  · have hp : wordPrefix (columnSum e K) 4 = [5,13,12+4*b,1+10*b] := by
      simpa only [hc0,Nat.mul_zero,Nat.add_zero] using hsource
    exact actual196_five_thirteen_shifted_impossible (k-1) K b e
      (by omega) hb he hp
  · have hc1 : c = 1 := by omega
    have heq : 1+10*b+4*c = 10*b+5*1 := by omega
    have hp : wordPrefix (columnSum e K) 4 = [5,13,12+4*b,10*b+5*1] := by
      rw [heq] at hsource
      exact hsource
    exact five_thirteen_twelve_plus_restricted_history_impossible
      (k-1) K b 1 e (by omega)
      (actual_five_thirteen_twelve_plus_restricted_history
        (k-1) K b 1 e (by omega) hb (by decide) he hp)

private theorem actual_two_nine_twelve_eight_growing_source
    (t K : Nat) (e : Nat → Nat) (hK : 4 ≤ K)
    (he : Canonical (orbit 196 t) e K)
    (hg : DecimalDigits.carry (columnSum e K) K = 1)
    (hip : wordPrefix (nextColumns (columnSum e K) K) 4 = [2,9,12,8]) :
    ∃ b c : Nat, b < 2 ∧ c < 2 ∧ 7 ≤ K ∧
      wordPrefix (columnSum e K) 4 = [11,7,5+9*b,3+9*c] := by
  let q := columnSum e K
  have ad : Admissible K q := canonical_admissible _ _ _ he
  change DecimalDigits.carry q K = 1 at hg
  change wordPrefix (nextColumns q K) 4 = [2,9,12,8] at hip
  obtain ⟨head,_tail⟩ :=
    growing_four_frame 2 9 12 8 (by decide) (by decide) q K ad hK hg hip
  change q 0 = 11 at head
  have low1 : DecimalDigits.carry q 1 = 1 := by
    change (q 0+0)/10 = 1
    rw [head]
  let a := DecimalDigits.carry q (K-1)
  let b := DecimalDigits.carry q (K-2)
  let c := DecimalDigits.carry q (K-3)
  have abit : a < 2 := by
    have bit := DecimalDigits.carry_bounded q K ad.2.2.1 (K-1) (Nat.sub_le K 1)
    omega
  have bbit : b < 2 := by
    have bit := DecimalDigits.carry_bounded q K ad.2.2.1 (K-2) (Nat.sub_le K 2)
    omega
  have cbit : c < 2 := by
    have bit := DecimalDigits.carry_bounded q K ad.2.2.1 (K-3) (Nat.sub_le K 3)
    omega
  have emitted1 := congrArg (fun xs : List Nat => xs.getD 1 0) hip
  have emitted2 := congrArg (fun xs : List Nat => xs.getD 2 0) hip
  have emitted3 := congrArg (fun xs : List Nat => xs.getD 3 0) hip
  change nextColumns q K 1 = 9 at emitted1
  change nextColumns q K 2 = 12 at emitted2
  change nextColumns q K 3 = 8 at emitted3
  have upper1 : DecimalDigits.carry q (K-1+1) = 1 := by
    rw [show K-1+1=K by omega]
    exact hg
  obtain ⟨second,low2⟩ :=
    growing_actual_interior_balance q K 1 2 7 1 ad
      (by decide) (by omega) hg (by decide) (by decide) (by decide)
      (by simpa using head) low1 upper1 emitted1
  change q 1 = 7+9*a at second
  change DecimalDigits.carry q 2 = a at low2
  have firstTwo : wordPrefix q 2 = [11,7+9*a] := by
    rw [prefix_two,head,second]
  have azero := actual_eleven_seven_port_zero t K a e hK abit he firstTwo
  have second7 : q 1 = 7 := by
    simpa only [azero,Nat.mul_zero,Nat.add_zero] using second
  have low2zero : DecimalDigits.carry q 2 = 0 := by simpa only [azero] using low2
  have upper2 : DecimalDigits.carry q (K-2+1) = 0 := by
    rw [show K-2+1=K-1 by omega]
    exact azero
  obtain ⟨third,low3⟩ :=
    growing_actual_interior_balance q K 2 7 5 0 ad
      (by decide) (by omega) hg (by decide) (by decide) (by decide)
      (by simpa using second7) low2zero upper2 emitted2
  change q 2 = 5+9*b at third
  change DecimalDigits.carry q 3 = b at low3
  have upper3 : DecimalDigits.carry q (K-3+1) = b := by
    rw [show K-3+1=K-2 by omega]
  obtain ⟨fourth,_low4⟩ :=
    growing_actual_interior_balance q K 3 5 3 b ad
      (by decide) (by omega) hg (by decide) (by decide) bbit
      third low3 upper3 emitted3
  change q 3 = 3+9*c at fourth
  have firstThree : wordPrefix q 3 = [11,7,5+9*b] := by
    rw [prefix_three,head,second7,third]
  have room5 := twoNineEightRoom[actual_room_five_of_three] t K 11 7 (5+9*b) e
    he firstThree (by omega) (by omega)
  have notFive : K ≠ 5 := by
    intro five
    have reflected := ad.2.2.2.1 1 (by omega)
    rw [show K-1-1=3 by omega,second7,fourth] at reflected
    omega
  have room6 : 6 ≤ K := by omega
  have notSix : K ≠ 6 := by
    intro six
    have reflected := ad.2.2.2.1 2 (by omega)
    rw [show K-1-2=3 by omega,third,fourth] at reflected
    omega
  refine ⟨b,c,bbit,cbit,by omega,?_⟩
  change wordPrefix q 4 = [11,7,5+9*b,3+9*c]
  rw [prefix_four,head,second7,third,fourth]

/-- Excludes the actual [2,9,12,8] prefix at every time and width.
No entrance width, clock, carry or fourth-cell assumption is added. -/
theorem actual196_two_nine_twelve_eight_impossible
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 4 = [2,9,12,8]) :
    False := by
  have h0 := congrArg (fun xs : List Nat => xs.getD 0 0) hprefix
  have h1 := congrArg (fun xs : List Nat => xs.getD 1 0) hprefix
  have h2 := congrArg (fun xs : List Nat => xs.getD 2 0) hprefix
  change columnSum d W 0 = 2 at h0
  change columnSum d W 1 = 9 at h1
  change columnSum d W 2 = 12 at h2
  have hp3 : wordPrefix (columnSum d W) 3 = [2,9,12] := by
    rw [prefix_three,h0,h1,h2]
  have room := twoNineEightRoom[actual_room_five_of_three] k W 2 9 12 d
    hcanon hp3 (by decide) (by decide)
  have hk := actual_width_four_positive k W d (by omega) hcanon
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns k W d hk hcanon
  let q := columnSum e K
  have ad : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = W at hwidth
  have maxWidth : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have room4 : 4 ≤ K := by omega
  have hip := (image_four q K W d (by omega) hcols).trans hprefix
  have growing : DecimalDigits.carry q K = 1 := by
    by_cases flat : DecimalDigits.carry q K = 0
    · have hip3 := (image_three q K W d (by omega) hcols).trans hp3
      have hno := nongrowing_prefix q K 3 [2,9,12] ad (by omega) flat hip3
      have source := two_nine_twelve_nongrowing_source _ hno
      have priorPositive := actual_width_four_positive (k-1) K e room4 he
      exact False.elim (actual_one_four_sixteen_impossible
        (k-1) K e priorPositive room4 he source)
    · have bit := DecimalDigits.carry_bounded q K ad.2.2.1 K (Nat.le_refl K)
      omega
  obtain ⟨b,c,hb,hc,room7,source⟩ :=
    actual_two_nine_twelve_eight_growing_source (k-1) K e room4 he growing hip
  exact actual196_eleven_seven_shifted_impossible
    (k-1) K b c e room7 hb hc he source

end P196.Actual196NongrowthAdjacency.TwoNineTwelveEightExclusion

#print axioms P196.Actual196NongrowthAdjacency.TwoNineTwelveEightExclusion.actual196_eleven_seven_shifted_impossible
#print axioms P196.Actual196NongrowthAdjacency.TwoNineTwelveEightExclusion.actual196_two_nine_twelve_eight_impossible







