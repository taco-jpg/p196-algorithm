import P196.Actual196TwoFourteenOuterMiddleRows

/-!
Existing R24 growing-history declarations copied from exact source
970b286de351377a5eec639910a38691d8fcc907.  Every supplied actual row,
full-width forward equality, source-nine/source-fourteen distinction,
terminal carry and small-width alternative is preserved.
-/
namespace Actual196TwoFourteenOuterAncestry

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowReturnObstruction
open Actual196BSecondNongrowingRootOneLowFourStepMode
open Actual196FourteenSourceNineReturnSlice
  (growing_actual_interior_balance first_three_of_four FiveTwelveGrowingPorts)
open Actual196FourteenSourceEighteenZeroReturn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem actual_five_seven_nine_fourteen_growing_predecessor
    (t L : Nat) (d : Nat → Nat) (hL : 7 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [5,7,9,14]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K+1 = L ∧ 6 ≤ K ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 1 := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have hadm : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 6 ≤ K := by omega
  have hshort := first_three_of_four (columnSum d L) 5 7 9 14 hp
  have hip := (image_three q K L d (by omega) hcols).trans hshort
  have ho : DecimalDigits.carry q K = 1 := by
    by_cases hz : DecimalDigits.carry q K = 0
    · have hno := nongrowing_prefix q K 3 [5,7,9] hadm (by omega) hz hip
      have hsource := five_seven_nine_nongrowing_source _ hno
      exact False.elim (actual_two_thirteen_even_large_impossible (t-1) K 0 e
        (by omega) (by decide) he hsource)
    · have hb := DecimalDigits.carry_bounded q K hadm.2.2.1 K (Nat.le_refl K)
      omega
  have hKL : K+1 = L := by simpa [nextWidth,ho] using hwidth
  exact ⟨e,K,he,hKL,hK,hwidth,hcols,ho⟩

theorem five_seven_nine_fourteen_growing_source
    (q : Nat → Nat) (K : Nat) (hadm : Admissible K q) (hK : 4 ≤ K)
    (ho : DecimalDigits.carry q K = 1)
    (hp : wordPrefix (nextColumns q K) 4 = [5,7,9,14]) :
    ∃ p z r n, FiveTwelveGrowingPorts q K p z r n ∧
      DecimalDigits.carry q 4 = r ∧
      wordPrefix q 4 = [14,2+9*p,7+9*z,7+9*r] := by
  obtain ⟨h0,_tail⟩ := growing_four_frame 5 7 9 14
    (by decide) (by decide) q K hadm hK ho hp
  change q 0 = 14 at h0
  have hc1 : DecimalDigits.carry q 1 = 1 := by
    change (q 0+0)/10 = 1
    rw [h0]
  let p := DecimalDigits.carry q (K-1)
  let z := DecimalDigits.carry q (K-2)
  let r := DecimalDigits.carry q (K-3)
  let n := DecimalDigits.carry q (K-4)
  have hpbit : p < 2 := by
    have hb := DecimalDigits.carry_bounded q K hadm.2.2.1 (K-1) (by omega)
    dsimp [p]
    omega
  have hzbit : z < 2 := by
    have hb := DecimalDigits.carry_bounded q K hadm.2.2.1 (K-2) (by omega)
    dsimp [z]
    omega
  have hrbit : r < 2 := by
    have hb := DecimalDigits.carry_bounded q K hadm.2.2.1 (K-3) (by omega)
    dsimp [r]
    omega
  have hnbit : n < 2 := by
    have hb := DecimalDigits.carry_bounded q K hadm.2.2.1 (K-4) (by omega)
    dsimp [n]
    omega
  have he1 := congrArg (fun s : List Nat => s.getD 1 0) hp
  have he2 := congrArg (fun s : List Nat => s.getD 2 0) hp
  have he3 := congrArg (fun s : List Nat => s.getD 3 0) hp
  change nextColumns q K 1 = 7 at he1
  change nextColumns q K 2 = 9 at he2
  change nextColumns q K 3 = 14 at he3
  have hi1 : K-1+1 = K := by omega
  have hupper1 : DecimalDigits.carry q (K-1+1) = 1 := by
    rw [hi1]
    exact ho
  obtain ⟨h1,hc2⟩ := growing_actual_interior_balance q K 1 5 2 1 hadm
    (by decide) (by omega) ho (by decide) (by decide) (by decide)
    (by simpa using h0) hc1 hupper1 he1
  change q 1 = 2+9*p at h1
  change DecimalDigits.carry q 2 = p at hc2
  have hi2 : K-2+1 = K-1 := by omega
  have hupper2 : DecimalDigits.carry q (K-2+1) = p := by
    rw [hi2]
  obtain ⟨h2,hc3⟩ := growing_actual_interior_balance q K 2 2 7 p hadm
    (by decide) (by omega) ho (by decide) (by decide) hpbit
    h1 hc2 hupper2 he2
  change q 2 = 7+9*z at h2
  change DecimalDigits.carry q 3 = z at hc3
  have hi3 : K-3+1 = K-2 := by omega
  have hupper3 : DecimalDigits.carry q (K-3+1) = z := by
    rw [hi3]
  obtain ⟨h3,hc4⟩ := growing_actual_interior_balance q K 3 7 7 z hadm
    (by decide) (by omega) ho (by decide) (by decide) hzbit
    h2 hc3 hupper3 he3
  change q 3 = 7+9*r at h3
  change DecimalDigits.carry q 4 = r at hc4
  have hi23 : K-1-2 = K-3 := by omega
  have hi34 : K-1-3 = K-4 := by omega
  have hreverse2 := (folded_carry_transition q K 2 (by omega) hadm.2.2.2.1).2
  rw [hi23] at hreverse2
  have hport2 : SevenColumn.carry (q 2) r = z := hreverse2.symm
  have hreverse3 := (folded_carry_transition q K 3 (by omega) hadm.2.2.2.1).2
  rw [hi34] at hreverse3
  have hterminal : SevenColumn.carry (q 3) n = r := hreverse3.symm
  have hports : FiveTwelveGrowingPorts q K p z r n :=
    ⟨hpbit,hzbit,hrbit,hnbit,rfl,rfl,rfl,rfl,hc1,hc2,hc3,hport2,hterminal⟩
  have hsource : wordPrefix q 4 = [14,2+9*p,7+9*z,7+9*r] := by
    rw [prefix_four,h0,h1,h2,h3]
  exact ⟨p,z,r,n,hports,hc4,hsource⟩

theorem five_seven_nine_growing_source_small_widths
    (K p z r n : Nat) (e : Nat → Nat)
    (hports : FiveTwelveGrowingPorts (columnSum e K) K p z r n)
    (hsource : wordPrefix (columnSum e K) 4 = [14,2+9*p,7+9*z,7+9*r]) :
    (K = 6 → z = r ∧ n = p) ∧ (K = 7 → r = 1 ∧ n = z) := by
  obtain ⟨_hp,_hz,hr,_hn,_hpeq,_hzeq,hreq,hneq,_hc1,hc2,hc3,_hport2,_hterminal⟩ := hports
  constructor
  · intro h6
    have hidxr : K-3 = 3 := by omega
    have hidxn : K-4 = 2 := by omega
    rw [hidxr,hc3] at hreq
    rw [hidxn,hc2] at hneq
    exact ⟨hreq.symm,hneq⟩
  · intro h7
    have h3 := congrArg (fun s : List Nat => s.getD 3 0) hsource
    change columnSum e K 3 = 7+9*r at h3
    have hcenter : columnSum e K 3 = 2*e 3 := by
      simpa only [h7] using (FoldedDecimal.odd_center_input e 3)
    have hidxn : K-4 = 3 := by omega
    rw [hidxn,hc3] at hneq
    exact ⟨by omega,hneq⟩

def FiveSevenNineFourteenGrowingHistory (t L : Nat) (d : Nat → Nat) : Prop :=
  wordPrefix (columnSum d L) 4 = [5,7,9,14] ∧ 7 ≤ L ∧
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K+1 = L ∧ 6 ≤ K ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 1 ∧
      ∃ p z r n, FiveTwelveGrowingPorts (columnSum e K) K p z r n ∧
        DecimalDigits.carry (columnSum e K) 4 = r ∧
        wordPrefix (columnSum e K) 4 = [14,2+9*p,7+9*z,7+9*r] ∧
        (K = 6 → z = r ∧ n = p) ∧ (K = 7 → r = 1 ∧ n = z)

theorem actual_five_seven_nine_fourteen_growing_history
    (t L : Nat) (d : Nat → Nat) (hL : 7 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [5,7,9,14]) :
    FiveSevenNineFourteenGrowingHistory t L d := by
  obtain ⟨e,K,he,hKL,hK,hwidth,hcols,ho⟩ :=
    actual_five_seven_nine_fourteen_growing_predecessor t L d hL hd hp
  let q := columnSum e K
  have hadm : Admissible K q := canonical_admissible _ _ _ he
  have hip := (image_four q K L d (by omega) hcols).trans hp
  obtain ⟨p,z,r,n,hports,hc4,hsource⟩ :=
    five_seven_nine_fourteen_growing_source q K hadm (by omega) ho hip
  obtain ⟨h6,h7⟩ := five_seven_nine_growing_source_small_widths K p z r n e hports hsource
  exact ⟨hp,hL,e,K,he,hKL,hK,hwidth,hcols,ho,p,z,r,n,hports,hc4,hsource,h6,h7⟩

def TenFifteenNineFurtherHistory (t L : Nat) (d : Nat → Nat) : Prop :=
  wordPrefix (columnSum d L) 4 = [10,15,9,8] ∧ 7 ≤ L ∧
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      wordPrefix (columnSum e K) 4 = [5,7,9,14] ∧
      FiveSevenNineNongrowingPorts (columnSum e K) K ∧
      FiveSevenNineFourteenGrowingHistory (t-1) K e

theorem actual_ten_fifteen_nine_further_history
    (t L : Nat) (d : Nat → Nat) (hL : 7 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [10,15,9,8]) :
    TenFifteenNineFurtherHistory t L d := by
  obtain ⟨e,K,he,hKL,hwidth,hcols,ho,hsource,hports⟩ :=
    actual_ten_fifteen_nine_eight_nongrowing_predecessor t L d hL hd hp
  have hfurther := actual_five_seven_nine_fourteen_growing_history (t-1) K e
    (by omega) he hsource
  exact ⟨hp,hL,e,K,he,hKL,hwidth,hcols,ho,hsource,hports,hfurther⟩

def OneSevenFiveEighteenFurtherHistory (t L : Nat) (d : Nat → Nat) : Prop :=
  wordPrefix (columnSum d L) 4 = [1,7,5,18] ∧ 8 ≤ L ∧
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K+1 = L ∧ 7 ≤ K ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 1 ∧
      ∃ n, OneSevenFiveGrowingPorts (columnSum e K) K n ∧
        wordPrefix (columnSum e K) 4 = [10,15,9,8] ∧ (K = 7 → n = 1) ∧
        TenFifteenNineFurtherHistory (t-1) K e

theorem refine_one_seven_five_eighteen_further_history
    (t L : Nat) (d : Nat → Nat)
    (history : OneSevenFiveEighteenGrowingHistory t L d) :
    OneSevenFiveEighteenFurtherHistory t L d := by
  obtain ⟨hp,hL,e,K,he,hKL,hK,hwidth,hcols,ho,n,hports,hsource,hcenter⟩ := history
  have hfurther := actual_ten_fifteen_nine_further_history (t-1) K e hK he hsource
  exact ⟨hp,hL,e,K,he,hKL,hK,hwidth,hcols,ho,n,hports,hsource,hcenter,hfurther⟩

theorem one_seven_five_eighteen_further_preserves_growing_history
    (t L : Nat) (d : Nat → Nat)
    (history : OneSevenFiveEighteenFurtherHistory t L d) :
    OneSevenFiveEighteenGrowingHistory t L d := by
  obtain ⟨hp,hL,e,K,he,hKL,hK,hwidth,hcols,ho,n,hports,hsource,hcenter,_hfurther⟩ := history
  exact ⟨hp,hL,e,K,he,hKL,hK,hwidth,hcols,ho,n,hports,hsource,hcenter⟩

theorem actual_one_seven_five_eighteen_further_history
    (t L : Nat) (d : Nat → Nat) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [1,7,5,18]) :
    OneSevenFiveEighteenFurtherHistory t L d := by
  exact refine_one_seven_five_eighteen_further_history t L d
    (actual_one_seven_five_eighteen_growing_history t L d hL hd hp)

def TwoFourteenFurtherIncomingHistory (t L : Nat) (d : Nat → Nat) : Prop :=
  wordPrefix (columnSum d L) 4 = [2,14,11,17] ∧ 8 ≤ L ∧
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      wordPrefix (columnSum e K) 4 = [1,7,5,18] ∧
      TwoFourteenNongrowingPorts (columnSum e K) K ∧
      OneSevenFiveEighteenFurtherHistory (t-1) K e

theorem refine_two_fourteen_further_incoming_history
    (t L : Nat) (d : Nat → Nat)
    (history : TwoFourteenIncomingHistory t L d) :
    TwoFourteenFurtherIncomingHistory t L d := by
  obtain ⟨hp,hL,e,K,he,hKL,hwidth,hcols,ho,hsource,hports,hnext⟩ := history
  have hnext' := refine_one_seven_five_eighteen_further_history (t-1) K e hnext
  exact ⟨hp,hL,e,K,he,hKL,hwidth,hcols,ho,hsource,hports,hnext'⟩

theorem two_fourteen_further_incoming_preserves_history
    (t L : Nat) (d : Nat → Nat)
    (history : TwoFourteenFurtherIncomingHistory t L d) :
    TwoFourteenIncomingHistory t L d := by
  obtain ⟨hp,hL,e,K,he,hKL,hwidth,hcols,ho,hsource,hports,hnext⟩ := history
  have hnext' := one_seven_five_eighteen_further_preserves_growing_history (t-1) K e hnext
  exact ⟨hp,hL,e,K,he,hKL,hwidth,hcols,ho,hsource,hports,hnext'⟩

theorem actual_two_fourteen_further_incoming_history
    (t L : Nat) (d : Nat → Nat) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [2,14,11,17]) :
    TwoFourteenFurtherIncomingHistory t L d := by
  exact refine_two_fourteen_further_incoming_history t L d
    (actual_two_fourteen_incoming_history t L d hL hd hp)

#print axioms actual_five_seven_nine_fourteen_growing_predecessor
#print axioms five_seven_nine_fourteen_growing_source
#print axioms five_seven_nine_growing_source_small_widths
#print axioms actual_five_seven_nine_fourteen_growing_history
#print axioms actual_ten_fifteen_nine_further_history
#print axioms refine_one_seven_five_eighteen_further_history
#print axioms one_seven_five_eighteen_further_preserves_growing_history
#print axioms actual_one_seven_five_eighteen_further_history
#print axioms refine_two_fourteen_further_incoming_history
#print axioms two_fourteen_further_incoming_preserves_history
#print axioms actual_two_fourteen_further_incoming_history

end Actual196TwoFourteenOuterAncestry
