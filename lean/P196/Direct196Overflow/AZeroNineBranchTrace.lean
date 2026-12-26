import P196.Direct196Overflow.AZeroForkOneHighINext
import P196.Direct196Overflow.AZeroFourteenNineZero

/-! A single original physical history joining the local stages.
Only the G9 choices at offsets 0, 2 and 6 are hypotheses. The other G9
columns and all intermediate profiles are forced on these same rows. -/
namespace Direct196Overflow.AZeroNineBranchTrace
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroFullColumns
open Direct196Overflow.AZeroZeroDelayFourteen
open Direct196Overflow.AZeroFourteenNineNext
open Direct196Overflow.AZeroFourteenNineForced
open Direct196Overflow.AZeroFourteenNineZero
open Direct196Overflow.AZeroFourteenNineForkFour
open Direct196Overflow.AZeroFourteenNineForkNext
open Direct196Overflow.AZeroFourteenNineForkZero
open Direct196Overflow.AZeroForkZeroNineNext
open Direct196Overflow.AZeroForkNineHighNext
open Direct196Overflow.AZeroForkNineLowNext
open Direct196Overflow.AZeroForkOneNineNext
open Direct196Overflow.AZeroForkOneHighINext
set_option autoImplicit false
set_option Elab.async false

def NineBranchTrace (s : Nat → Nat → State) (a : Nat → Nat → Nat) : Prop :=
  FourteenNineColumn (s 0) (a 0) ∧
  FourteenNineForcedColumn (s 1) (a 1) ∧
  ForkZeroNineColumn (s 2) (a 2) ∧
  ForkNineForcedColumn (s 3) (a 3) ∧
  ForkNineHighColumn (s 4) (a 4) ∧
  ForkNineLowColumn (s 5) (a 5) ∧
  ForkOneNineColumn (s 6) (a 6) ∧
  ForkOneHighIColumn (s 7) (a 7) ∧
  ForkOneHighIFollower (s 8) (s 7 6).high ∧
  ((s 7 6).high = 0 → (s 7 1).high = 0 ∧
    (s 8 1).low = 0 ∧ (s 8 1).high = 1 ∧ (s 8 1).delay.toNat = 8) ∧
  (s 8 1).low = (s 7 1).high ∧
  (∀ c, c < 7 → (s c 6).high = 0)

theorem physical_fourteen_nine_branch_nine_columns :
    ∀ (W : Nat → Nat) (q : Nat → Nat → Nat) (j : Nat)
    (_ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (_hcols : ∀ r, r < 10 → ∀ i, i < W (r+1) →
      q (r+1) i = nextColumns (q r) (W r) i)
    (_hfit : ∀ r, 1 ≤ r → r < 11 → j+8 < W r)
    (_hwidthHG : W 6 ≤ W 7)
    (_hs : FourteenSurvivor (fun r => actualState (W r) (q r) j))
    (_hb : ∀ c, c < 9 → q 10 (j+c) = 0 ∨ q 10 (j+c) = 11)
    (_hg0 : q 7 j = 9) (_hg2 : q 7 (j+2) = 9) (_hg6 : q 7 (j+6) = 9),
    NineBranchTrace
      (fun c r => actualState (W r) (q r) (j+c))
      (fun c r => q r (j+c)) := by
  intro W q j ha hcols hfit hwidthHG hs hb hg0 hg2 hg6
  let s : Nat → Nat → State := fun c r => actualState (W r) (q r) (j+c)
  let a : Nat → Nat → Nat := fun c r => q r (j+c)
  change NineBranchTrace s a
  have fit : ∀ c, c < 8 → ∀ r, 1 ≤ r → r < 11 → (j+c)+1 < W r := by
    intro c hc r hr hr11
    have ff := hfit r hr hr11
    omega
  have first : (s 0 6).high = 0 ∧
      FourteenNineColumn (s 0) (a 0) ∧ FourteenNineSurvivor (s 1) := by
    simpa only [s,a,Nat.add_zero,Nat.add_assoc,Nat.reduceAdd] using
      physical_fourteen_survivor_nine_two_columns W q j ha hcols
        (fit 0 (by decide)) hs (hb 0 (by decide)) hg0
  have second : (s 1 6).high = 0 ∧
      FourteenNineForcedColumn (s 1) (a 1) ∧ FourteenNineFork (s 2) 0 := by
    simpa only [s,a,Nat.add_assoc,Nat.reduceAdd] using
      physical_fourteen_nine_survivor_two_columns_zero W q (j+1) ha hcols
        (fit 1 (by decide)) first.2.2 (hb 1 (by decide))
        (by simpa only [Nat.add_assoc,Nat.reduceAdd] using hb 2 (by decide))
  have forkCover : ForkZeroFixedContinuation (s 2) (s 3) (a 2) := by
    simpa only [s,a,Nat.add_assoc,Nat.reduceAdd] using
      physical_fork_zero_two_columns_zero_cover W q (j+2) ha hcols
        (fit 2 (by decide)) hwidthHG second.2.2 (hb 2 (by decide))
        (by simpa only [Nat.add_assoc,Nat.reduceAdd] using hb 3 (by decide))
  obtain ⟨thirdH,thirdCases⟩ := forkCover
  have third : ForkZeroNineColumn (s 2) (a 2) ∧ ForkZeroNineSurvivor (s 3) 0 := by
    rcases thirdCases with four | nine
    · rcases four.1 with ⟨_p,_l,_k,_jj,_i,_h,g4,_f,_e,_d⟩
      have g9 : a 2 7 = 9 := hg2
      omega
    · exact nine
  have fourth : (s 3 6).high = 0 ∧
      ForkNineForcedColumn (s 3) (a 3) ∧ ForkNineHighFollower (s 4) := by
    simpa only [s,a,Nat.add_assoc,Nat.reduceAdd] using
      physical_fork_nine_zero_two_columns W q (j+3) ha hcols
        (fit 3 (by decide)) third.2 (hb 3 (by decide))
        (by simpa only [Nat.add_assoc,Nat.reduceAdd] using hb 4 (by decide))
  have fifth : (s 4 6).high = 0 ∧
      ForkNineHighColumn (s 4) (a 4) ∧ ForkNineLowFollower (s 5) := by
    simpa only [s,a,Nat.add_assoc,Nat.reduceAdd] using
      physical_fork_nine_high_two_columns W q (j+4) ha hcols
        (fit 4 (by decide)) hwidthHG fourth.2.2 (hb 4 (by decide))
        (by simpa only [Nat.add_assoc,Nat.reduceAdd] using hb 5 (by decide))
  have sixth : (s 5 6).high = 0 ∧
      ForkNineLowColumn (s 5) (a 5) ∧ ForkNineOneFollower (s 6) := by
    simpa only [s,a,Nat.add_assoc,Nat.reduceAdd] using
      physical_fork_nine_low_two_columns W q (j+5) ha hcols
        (fit 5 (by decide)) fifth.2.2 (hb 5 (by decide))
        (by simpa only [Nat.add_assoc,Nat.reduceAdd] using hb 6 (by decide))
  have seventh : (s 6 6).high = 0 ∧
      ForkOneNineColumn (s 6) (a 6) ∧ ForkOneNineFollower (s 7) 0 := by
    simpa only [s,a,Nat.add_assoc,Nat.reduceAdd] using
      physical_fork_one_first_nine_two_columns W q (j+6) ha hcols
        (fit 6 (by decide)) sixth.2.2
        (by
          intro c hc
          simpa only [Nat.add_assoc] using hb (6+c) (by omega))
        hg6
  have eighth : (s 8 1).low = (s 7 1).high ∧
      ForkOneHighIColumn (s 7) (a 7) ∧
      ForkOneHighIFollower (s 8) (s 7 6).high ∧
      ((s 7 6).high = 0 → (s 7 1).high = 0 ∧ (s 8 1).low = 0 ∧
        (s 8 1).high = 1 ∧ (s 8 1).delay.toNat = 8) := by
    simpa only [s,a,Nat.add_assoc,Nat.reduceAdd] using
      physical_fork_one_high_i_two_columns W q (j+7) ha hcols
        (fit 7 (by decide)) seventh.2.2 (hb 7 (by decide))
        (by simpa only [Nat.add_assoc,Nat.reduceAdd] using hb 8 (by decide))
  refine ⟨first.2.1,second.2.1,third.1,fourth.2.1,fifth.2.1,sixth.2.1,
    seventh.2.1,eighth.2.1,eighth.2.2.1,eighth.2.2.2,eighth.1,?_⟩
  intro c hc
  have cases : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact first.1
  · exact second.1
  · exact thirdH
  · exact fourth.1
  · exact fifth.1
  · exact sixth.1
  · exact seventh.1

#print axioms Direct196Overflow.AZeroNineBranchTrace.physical_fourteen_nine_branch_nine_columns
end Direct196Overflow.AZeroNineBranchTrace
