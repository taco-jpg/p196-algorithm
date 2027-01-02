import Lean
import P196.Actual196TwoFourteenPZeroAOneTenFourteenZero
import P196.Actual196NineNineThirteenFifthObstruction
import P196.Actual196CommonSourceHeadEighteenGrowingFrame

/-!
Exclude the fourth-four alternative on the SAME actual C9 ancestry.
The accepted growing-predecessor interfaces for [2,7,7] and [5,12,10],
the accepted [5,17,0] obstruction, and the accepted boundary balances
are invoked by their exact defining identities, with zero new credit.
Every predecessor used below is canonical on the original orbit 196.
No graph, finite search, changed resource limit or extra entrance premise is used.
-/
namespace Actual196FourFourteenFifteenFourObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "fourEndPrior%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196TwoFourteenPZeroAOneNineNineEleven
    (`Actual196TwoFourteenPZeroAOne ++ n.getId)))

macro "fourEndBoundary%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196TwoFourteenPZeroAOneTenFourteenZero
    (`Actual196TwoFourteenPZeroAOne ++ n.getId)))

macro "fourEndTiny%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196FourteenETinyFifthObstruction
    (`Actual196FourteenETinyFifthObstruction ++ n.getId)))

macro "fourEndUpper%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196NineNineThirteenFifthObstruction
    (`Actual196NineNineThirteenFifthObstruction ++ n.getId)))

macro "fourEndNine%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196CommonSourceHeadEighteenGrowingFrame
    (`Actual196CommonSourceHeadEighteenGrowingFrame ++ n.getId)))

private theorem five_twelve_ten_fourteen_growing_false
    (s : List Nat) (h : OverflowTail [12,10,14] s 14 1 1) : False := by
  obtain ⟨A,z,_s1,_hs0,hA,hz,hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨B,w,_s2,_hs1,hB,hw,hy1,he1,tail1⟩ := overflow_uncons tail0
  obtain ⟨C,r,_s3,_hs2,_hC,hr,hy2,he2,_tail2⟩ := overflow_uncons tail1
  obtain ⟨hAeq,hAc⟩ := growing_source_balance 5 7 1 A z w
    (by decide) (by decide) (by decide) hA hz hw hy0 he0 hy1
  rw [hAc,hAeq] at he1
  rw [hAeq] at hy1
  obtain ⟨hBeq,hBc⟩ := growing_source_balance 7 3 z B w r
    (by decide) (by decide) hz hB hw hr hy1 he1 hy2
  rw [hAc,hBc,hBeq] at he2
  rw [hBeq] at hy2
  have hbound := (growing_output_bounds 3 w 14 C r hw hr hy2 he2).2
  omega

private theorem actual_five_twelve_ten_fourteen_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[5,12,10,14]) : False := by
  have hp3 := congrArg (List.take 3) hp
  change wordPrefix (columnSum d L) 3=[5,12,10+5*0] at hp3
  obtain ⟨e,K,he,hKL,_hw,hm,ho⟩ :=
    (fourEndTiny% actual_five_twelve_ten_plus_growing_predecessor)
      t L 0 d (by omega) (by decide) hd hp3
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hip := (image_four q K L d (by omega) hm).trans hp
  exact five_twelve_ten_fourteen_growing_false _
    (growing_four_frame 5 12 10 14 (by decide) (by decide)
      q K ha (by omega) ho hip).2

private theorem eleven_five_two_nine_nongrowing_source
    (s : List Nat) (h : NoOverflow [11,5,2,9] s 0 0) :
    s=[5,12,10,14] := by
  obtain ⟨A,z,_s1,hs0,hA,hz,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A=5 ∧ z=1 ∧ SevenColumn.carry A 0=0 :=
    nongrowing_inverse_unique 11 A 0 0 z
      (by decide) (by decide) (by decide) hA (by decide) hz hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,w,_s2,hs1,hB,hw,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : B=12 ∧ w=1 ∧ SevenColumn.carry B 0=1 :=
    nongrowing_inverse_unique 5 B 0 1 w
      (by decide) (by decide) (by decide) hB (by decide) hw hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨C,r,_s3,hs2,hC,hr,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 : C=10 ∧ r=1 ∧ SevenColumn.carry C 1=1 :=
    nongrowing_inverse_unique 2 C 1 1 r
      (by decide) (by decide) (by decide) hC (by decide) hr hy2 he2
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨D,u,_s4,hs3,hD,hu,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨hD14,_hu0,_hDc⟩ :=
    (fourEndBoundary% nine_lower_one_one_boundary) D u hD hu hy3 he3
  cases tail3
  rw [hs0,hs1,hs2,hs3,h0.1,h1.1,h2.1,hD14]

private theorem actual_eleven_five_two_nine_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[11,5,2,9]) : False := by
  obtain ⟨e,K,he,hKL,_hw,_hm,_ho,hno⟩ :=
    actual_nongrowing_four_relation t L 11 5 2 9 d hL hd hp (by
      intro q K ha _hK hip
      have hhead := congrArg (fun xs : List Nat => xs.headD 0) hip
      change nextColumns q K 0=11 at hhead
      exact forward_head_gt_ten_nongrowing q K ha (by omega))
  have hs := eleven_five_two_nine_nongrowing_source _ hno
  exact actual_five_twelve_ten_fourteen_impossible (t-1) K e (by omega) he hs

private theorem eleven_fourteen_two_nongrowing_source
    (s : List Nat) (h : NoOverflow [11,14,2] s 0 0) :
    s=[5,17,0] := by
  obtain ⟨A,z,_s1,hs0,hA,hz,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A=5 ∧ z=1 ∧ SevenColumn.carry A 0=0 :=
    nongrowing_inverse_unique 11 A 0 0 z
      (by decide) (by decide) (by decide) hA (by decide) hz hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,w,_s2,hs1,hB,hw,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : B=17 ∧ w=0 ∧ SevenColumn.carry B 0=1 :=
    nongrowing_inverse_unique 14 B 0 1 w
      (by decide) (by decide) (by decide) hB (by decide) hw hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨C,r,_s3,hs2,hC,hr,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 : C=0 ∧ r=1 ∧ SevenColumn.carry C 1=0 :=
    nongrowing_inverse_unique 2 C 1 0 r
      (by decide) (by decide) (by decide) hC (by decide) hr hy2 he2
  cases tail2
  rw [hs0,hs1,hs2,h0.1,h1.1,h2.1]

private theorem actual_eleven_fourteen_two_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 4≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[11,14,2]) : False := by
  have ht := actual_width_four_positive t L d hL hd
  obtain ⟨e,K,he,hw,hm⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hw
  have hmax : nextWidth q K≤K+1 := by unfold nextWidth; split <;> omega
  have hK : 3≤K := by omega
  have hip := (image_three q K L d (by omega) hm).trans hp
  have hhead := congrArg (fun xs : List Nat => xs.headD 0) hip
  change nextColumns q K 0=11 at hhead
  have ho := forward_head_gt_ten_nongrowing q K ha (by omega)
  have hKL : K=L := by simpa [nextWidth,ho] using hw
  have hno := nongrowing_prefix q K 3 [11,14,2] ha hK ho hip
  have hs := eleven_fourteen_two_nongrowing_source _ hno
  exact (fourEndUpper% actual_five_seventeen_bit_impossible)
    (t-1) K 0 e (by omega) (by decide) he hs

private theorem two_seven_seven_twelve_growing_source
    (s : List Nat) (h : OverflowTail [7,7,12] s 11 1 1) :
    ∃ z, z<2 ∧ s=[5+9*z,2,9] := by
  obtain ⟨A,z,_s1,hs0,hA,hz,hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨B,w,_s2,hs1,hB,hw,hy1,he1,tail1⟩ := overflow_uncons tail0
  obtain ⟨C,r,_s3,hs2,hC,hr,hy2,he2,tail2⟩ := overflow_uncons tail1
  obtain ⟨u,hu,hy3⟩ := tail2.outer_carry
  obtain ⟨hAeq,hAc⟩ := growing_source_balance 2 5 1 A z w
    (by decide) (by decide) (by decide) hA hz hw hy0 he0 hy1
  rw [hAc,hAeq] at he1
  rw [hAeq] at hy1
  obtain ⟨hBeq,hBc⟩ := growing_source_balance 5 2 z B w r
    (by decide) (by decide) hz hB hw hr hy1 he1 hy2
  rw [hAc,hBc,hBeq] at he2
  obtain ⟨hw0,_hr1,hC9,_hu1,_hCc⟩ :=
    (fourEndNine% growing_top_source_nine) 2 w C r u
      (by decide) (by decide) hw hC hr hu he2 hy3
  refine ⟨z,hz,?_⟩
  cases tail2
  rw [hs0,hs1,hs2,hAeq,hBeq,hw0,hC9]
  all_goals rfl

private theorem actual_two_seven_seven_twelve_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[2,7,7,12]) : False := by
  have ht :=
    Actual196FourteenSourceNineReturnSlice.actual_width_five_three
      t L d (by omega) hd
  have hp3 := congrArg (List.take 3) hp
  change wordPrefix (columnSum d L) 3=[2,7,7] at hp3
  obtain ⟨e,K,he,hKL,_hw,hm,ho⟩ :=
    (fourEndPrior% actual_two_seven_seven_growing_predecessor)
      t L d (by omega) (by omega) hd hp3
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hip := (image_four q K L d (by omega) hm).trans hp
  obtain ⟨hq0,htail⟩ := growing_four_frame 2 7 7 12
    (by decide) (by decide) q K ha (by omega) ho hip
  change q 0=11 at hq0
  obtain ⟨z,hz,hs⟩ := two_seven_seven_twelve_growing_source _ htail
  have hq1 := congrArg (fun xs : List Nat => xs.getD 0 0) hs
  have hq2 := congrArg (fun xs : List Nat => xs.getD 1 0) hs
  have hq3 := congrArg (fun xs : List Nat => xs.getD 2 0) hs
  change q 1=5+9*z at hq1
  change q 2=2 at hq2
  change q 3=9 at hq3
  have hpq : wordPrefix q 4=[11,5+9*z,2,9] := by
    rw [prefix_four,hq0,hq1,hq2,hq3]
  have hcases : z=0 ∨ z=1 := by omega
  rcases hcases with hz0 | hz1
  · have hp0 : wordPrefix q 4=[11,5,2,9] := by
      simpa only [hz0,Nat.mul_zero,Nat.add_zero] using hpq
    exact actual_eleven_five_two_nine_impossible (t-1) K e (by omega) he hp0
  · have hp1 := congrArg (List.take 3) hpq
    change wordPrefix q 3=[11,5+9*z,2] at hp1
    have hp14 : wordPrefix q 3=[11,14,2] := by
      simpa only [hz1,Nat.mul_one] using hp1
    exact actual_eleven_fourteen_two_impossible (t-1) K e (by omega) he hp14

private theorem four_fourteen_fifteen_four_growing_false
    (s : List Nat) (h : OverflowTail [14,15,4] s 13 1 1) : False := by
  obtain ⟨A,z,_s1,_hs0,hA,hz,_hy,he,tail0⟩ := overflow_uncons h
  obtain ⟨r,hr,hrev⟩ := tail0.outer_carry
  have hbad := (fourEndNine% growing_top_source_nine) 4 1 A z r
    (by decide) (by decide) (by decide) hA hz hr he hrev
  omega

private theorem four_fourteen_fifteen_four_nongrowing_source
    (s : List Nat) (h : NoOverflow [4,14,15,4] s 0 0) :
    s=[2,7,7,12] := by
  obtain ⟨A,z,_s1,hs0,hA,hz,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A=2 ∧ z=0 ∧ SevenColumn.carry A 0=0 :=
    nongrowing_inverse_unique 4 A 0 0 z
      (by decide) (by decide) (by decide) hA (by decide) hz hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,w,_s2,hs1,hB,hw,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : B=7 ∧ w=0 ∧ SevenColumn.carry B 0=0 :=
    nongrowing_inverse_unique 14 B 0 0 w
      (by decide) (by decide) (by decide) hB (by decide) hw hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨C,r,_s3,hs2,hC,hr,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 : C=7 ∧ r=1 ∧ SevenColumn.carry C 0=0 :=
    nongrowing_inverse_unique 15 C 0 0 r
      (by decide) (by decide) (by decide) hC (by decide) hr hy2 he2
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨D,u,_s4,hs3,hD,hu,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  have h3 : D=12 ∧ u=0 ∧ SevenColumn.carry D 0=1 :=
    nongrowing_inverse_unique 4 D 0 1 u
      (by decide) (by decide) (by decide) hD (by decide) hu hy3 he3
  cases tail3
  rw [hs0,hs1,hs2,hs3,h0.1,h1.1,h2.1,h3.1]

theorem actual_four_fourteen_fifteen_four_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[4,14,15,4]) : False := by
  have hL6 : 6≤L := by
    have ha := canonical_admissible _ _ _ hd
    have h1 := congrArg (fun xs : List Nat => xs.getD 1 0) hp
    have h3 := congrArg (fun xs : List Nat => xs.getD 3 0) hp
    change columnSum d L 1=14 at h1
    change columnSum d L 3=4 at h3
    by_cases hL5 : L=5
    · have hsym := ha.2.2.2.1 1 (by omega)
      have hidx : L-1-1=3 := by omega
      rw [hidx] at hsym
      omega
    · omega
  obtain ⟨e,K,he,hKL,_hw,_hm,_ho,hno⟩ :=
    actual_nongrowing_four_relation t L 4 14 15 4 d hL hd hp (by
      intro q K ha hK hip
      exact short_forward_nongrowing 4 [14,15,4]
        (by decide) (by decide) four_fourteen_fifteen_four_growing_false
        q K ha (by change 4≤K; omega) hip)
  have hs := four_fourteen_fifteen_four_nongrowing_source _ hno
  exact actual_two_seven_seven_twelve_impossible (t-1) K e (by omega) he hs

end Actual196FourFourteenFifteenFourObstruction

#print axioms Actual196FourFourteenFifteenFourObstruction.actual_four_fourteen_fifteen_four_impossible
