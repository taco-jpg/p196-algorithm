import P196.Actual196BSecondNongrowingRootOneLowFifthFirstPort

/-!
Dependency-ordered defining slice of existing source-nine obstruction proofs.
Every copied declaration is attributed below and in the complete slice ledger.
Public visibility permits cross-file reuse only. These reused proofs are not
new discoveries. Native strict/replay/imported-endpoint checks remain pending.
-/
namespace Actual196FourteenSourceNineReturnSlice

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneLowFourStepMode
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowReturnObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

-- Existing declaration: P196.Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons
-- Source 55c84f3e6bae617b5e957d18e7bb886be007a471.
theorem nongrowing_uncons
    {v x y : Nat} {p s : List Nat}
    (h : NoOverflow (v :: p) s x y) :
    ∃ a z r, s = a :: r ∧ a < 19 ∧ z < 2 ∧
      SevenColumn.carry a z = y ∧
      v = lowDigit a x + lowDigit a z ∧
      NoOverflow p r (SevenColumn.carry a x) z := by
  cases h with
  | cons ha hz hy hv tail => exact ⟨_,_,_,rfl,ha,hz,hy,hv,tail⟩

-- Existing declaration: P196.Actual196FourteenSourceEighteenZeroReturn.overflow_uncons
-- Source 55c84f3e6bae617b5e957d18e7bb886be007a471.
theorem overflow_uncons
    {v prev x y : Nat} {p s : List Nat}
    (h : OverflowTail (v :: p) s prev x y) :
    ∃ a z r, s = a :: r ∧ a < 19 ∧ z < 2 ∧
      SevenColumn.carry prev z = y ∧
      v = lowDigit a x + lowDigit prev z ∧
      OverflowTail p r a (SevenColumn.carry a x) z := by
  cases h with
  | cons ha hz hy hv tail => exact ⟨_,_,_,rfl,ha,hz,hy,hv,tail⟩

-- Existing declaration: P196.Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix
-- Source 55c84f3e6bae617b5e957d18e7bb886be007a471.
theorem nongrowing_prefix
    (q : Nat → Nat) (K n : Nat) (p : List Nat)
    (ha : Admissible K q) (hK : n ≤ K)
    (ho : DecimalDigits.carry q K = 0)
    (hp : wordPrefix (nextColumns q K) n = p) :
    NoOverflow p (wordPrefix q n) 0 0 := by
  have h := actual_noOverflow q K 0 n ha (by omega) ho
  simp only [Nat.sub_zero] at h
  rw [ho] at h
  change NoOverflow (wordPrefix (nextColumns q K) n) (wordPrefix q n) 0 0 at h
  rw [hp] at h
  exact h

-- Existing declaration: P196.Actual196FourteenSourceEighteenZeroReturn.short_forward_nongrowing
-- Source 55c84f3e6bae617b5e957d18e7bb886be007a471.
theorem short_forward_nongrowing
    (v : Nat) (p : List Nat) (hv1 : 1 ≤ v) (hv9 : v ≤ 9)
    (hdead : ∀ s, OverflowTail p s (v+9) 1 1 → False)
    (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : p.length+1 ≤ K)
    (hp : wordPrefix (nextColumns q K) (p.length+1) = v :: p) :
    DecimalDigits.carry q K = 0 := by
  by_cases ho : DecimalDigits.carry q K = 0
  · exact ho
  · have hb := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K = 1 := by omega
    have htail := actual_overflowTail q K 1 p.length ha (by decide) (by omega) ho1
    have hidx : K-1+1 = K := by omega
    rw [Nat.sub_self,hidx,ho1] at htail
    change OverflowTail (segment (nextColumns q K) 1 p.length)
      (segment q 1 p.length) (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
    have hhead := congrArg (fun s : List Nat => s.headD 0) hp
    change nextColumns q K 0 = v at hhead
    have hemit := folded_emission_overflow q K 0 ha.1 ho1
    have hout : nextColumns q K 0 = 1 + SevenColumn.lowDigit (q 0) 0 := by
      simpa only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false,ho1,
        DecimalDigits.carry,SevenColumn.lowDigit,Nat.add_comm] using hemit
    have houter : v = 1 + SevenColumn.lowDigit (q 0) 0 := hhead.symm.trans hout
    have hq0 : q 0 < 19 := by
      have hh := ha.2.2.1 0 ha.1
      omega
    obtain ⟨z,hz,hy⟩ := htail.outer_carry
    obtain ⟨_hv,heq⟩ := overflowFirst_eq hq0 hz hy houter
    have hzero : q 0 = v+9 := by
      simpa only [overflowFirst,if_pos hv9] using heq.symm
    have hlow : SevenColumn.carry (v+9) 0 = 1 := by
      simp only [SevenColumn.carry]
      omega
    have hrest := congrArg List.tail hp
    change segment (nextColumns q K) 1 p.length = p at hrest
    rw [hrest,hzero,hlow] at htail
    exact False.elim (hdead _ htail)

-- Existing declaration: P196.Actual196FourteenSourceEighteenZeroReturn.prefix_two
-- Source 55c84f3e6bae617b5e957d18e7bb886be007a471.
theorem prefix_two (q : Nat → Nat) :
    wordPrefix q 2 = [q 0,q 1] := by
  rw [wordPrefix_eq_range_map]
  rfl

-- Existing declaration: P196.Actual196FourteenSourceEighteenZeroReturn.image_two
-- Source 55c84f3e6bae617b5e957d18e7bb886be007a471.
theorem image_two
    (q : Nat → Nat) (K L : Nat) (d : Nat → Nat)
    (hL : 2 ≤ L)
    (hcols : ∀ i, i < L → nextColumns q K i = columnSum d L i) :
    wordPrefix (nextColumns q K) 2 = wordPrefix (columnSum d L) 2 := by
  rw [prefix_two,prefix_two,hcols 0 (by omega),hcols 1 (by omega)]

-- Existing declaration: P196.Actual196FourteenSourceEighteenZeroReturn.prefix_three
-- Source 55c84f3e6bae617b5e957d18e7bb886be007a471.
theorem prefix_three (q : Nat → Nat) :
    wordPrefix q 3 = [q 0,q 1,q 2] := by
  rw [wordPrefix_eq_range_map]
  rfl

-- Existing declaration: P196.Actual196FourteenSourceEighteenZeroReturn.image_three
-- Source 55c84f3e6bae617b5e957d18e7bb886be007a471.
theorem image_three
    (q : Nat → Nat) (K L : Nat) (d : Nat → Nat)
    (hL : 3 ≤ L)
    (hcols : ∀ i, i < L → nextColumns q K i = columnSum d L i) :
    wordPrefix (nextColumns q K) 3 = wordPrefix (columnSum d L) 3 := by
  rw [prefix_three,prefix_three,hcols 0 (by omega),hcols 1 (by omega),
    hcols 2 (by omega)]

-- Existing declaration: P196.Actual196FourteenSourceEighteenZeroReturn.prefix_four
-- Source 55c84f3e6bae617b5e957d18e7bb886be007a471.
theorem prefix_four (q : Nat → Nat) :
    wordPrefix q 4 = [q 0,q 1,q 2,q 3] := by
  rw [wordPrefix_eq_range_map]
  rfl

-- Existing declaration: P196.Actual196FourteenSourceEighteenZeroReturn.image_four
-- Source 55c84f3e6bae617b5e957d18e7bb886be007a471.
theorem image_four
    (q : Nat → Nat) (K L : Nat) (d : Nat → Nat)
    (hL : 4 ≤ L)
    (hcols : ∀ i, i < L → nextColumns q K i = columnSum d L i) :
    wordPrefix (nextColumns q K) 4 = wordPrefix (columnSum d L) 4 := by
  rw [prefix_four,prefix_four,hcols 0 (by omega),hcols 1 (by omega),
    hcols 2 (by omega),hcols 3 (by omega)]

-- Existing declaration: P196.Actual196FourteenSourceEighteenZeroReturn.forward_head_gt_ten_nongrowing
-- Source 55c84f3e6bae617b5e957d18e7bb886be007a471.
theorem forward_head_gt_ten_nongrowing
    (q : Nat → Nat) (K : Nat) (ha : Admissible K q)
    (hhead : 10 < nextColumns q K 0) :
    DecimalDigits.carry q K = 0 := by
  by_cases ho : DecimalDigits.carry q K = 0
  · exact ho
  · have hc := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K = 1 := by omega
    have hemit := folded_emission_overflow q K 0 ha.1 ho1
    have houter : nextColumns q K 0 = 1 + SevenColumn.lowDigit (q 0) 0 := by
      simpa only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false,ho1,
        DecimalDigits.carry,SevenColumn.lowDigit,Nat.add_comm] using hemit
    simp only [SevenColumn.lowDigit] at houter
    omega

-- Existing declaration: P196.Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive
-- Source 55c84f3e6bae617b5e957d18e7bb886be007a471.
theorem actual_width_four_positive
    (t L : Nat) (d : Nat → Nat)
    (hL : 4 ≤ L) (hd : Canonical (orbit 196 t) d L) : 0 < t := by
  obtain ⟨e,W,he,_hl,hu⟩ := DecimalWidthGrowth.numeric196_width_bounds t
  have hW : L = W :=
    (DecimalQuantitativeMass.decimalLength_of_canonical _ _ _ hd).symm.trans
      (DecimalQuantitativeMass.decimalLength_of_canonical _ _ _ he)
  rw [← hW] at hu
  omega

-- Existing declaration: P196.Actual196FourteenSourceEighteenZeroReturn.growing_four_frame
-- Source 55c84f3e6bae617b5e957d18e7bb886be007a471.
theorem growing_four_frame
    (v a b c : Nat) (hv1 : 1 ≤ v) (hv9 : v ≤ 9)
    (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 4 ≤ K)
    (ho : DecimalDigits.carry q K = 1)
    (hp : wordPrefix (nextColumns q K) 4 = [v,a,b,c]) :
    q 0 = v+9 ∧
      OverflowTail [a,b,c] (segment q 1 3) (v+9) 1 1 := by
  have htail := actual_overflowTail q K 1 3 ha (by decide) (by omega) ho
  have hidx : K-1+1 = K := by omega
  rw [Nat.sub_self,hidx,ho] at htail
  change OverflowTail (segment (nextColumns q K) 1 3) (segment q 1 3)
    (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
  have hhead := congrArg (fun s : List Nat => s.headD 0) hp
  change nextColumns q K 0 = v at hhead
  have hemit := folded_emission_overflow q K 0 ha.1 ho
  have hout : nextColumns q K 0 = 1 + SevenColumn.lowDigit (q 0) 0 := by
    simpa only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false,ho,
      DecimalDigits.carry,SevenColumn.lowDigit,Nat.add_comm] using hemit
  have houter : v = 1 + SevenColumn.lowDigit (q 0) 0 := hhead.symm.trans hout
  have hq0 : q 0 < 19 := by
    have hh := ha.2.2.1 0 ha.1
    omega
  obtain ⟨z,hz,hy⟩ := htail.outer_carry
  obtain ⟨_hv,heq⟩ := overflowFirst_eq hq0 hz hy houter
  have hzero : q 0 = v+9 := by
    simpa only [overflowFirst,if_pos hv9] using heq.symm
  have hport : SevenColumn.carry (v+9) 0 = 1 := by
    simp only [SevenColumn.carry]
    omega
  have hrest := congrArg List.tail hp
  change segment (nextColumns q K) 1 3 = [a,b,c] at hrest
  rw [hrest,hzero,hport] at htail
  exact ⟨hzero,htail⟩

-- Existing declaration: P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalNongrowingRemainingSecondPort.FiveTwelveGrowingPorts
-- Source 34e148d2c1461941f2fdfa3de38b2ec84aa83685.
def FiveTwelveGrowingPorts (q : Nat → Nat) (K p z r n : Nat) : Prop :=
  p < 2 ∧ z < 2 ∧ r < 2 ∧ n < 2 ∧
    p = DecimalDigits.carry q (K-1) ∧ z = DecimalDigits.carry q (K-2) ∧
    r = DecimalDigits.carry q (K-3) ∧ n = DecimalDigits.carry q (K-4) ∧
    DecimalDigits.carry q 1 = 1 ∧ DecimalDigits.carry q 2 = p ∧
    DecimalDigits.carry q 3 = z ∧
    SevenColumn.carry (q 2) r = z ∧ SevenColumn.carry (q 3) n = r

-- Existing declaration: P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalNongrowingRemainingGrowingZeroSmallAncestryNongrowingGrowingSources.TwoNineGrowingSourceCases
-- Source e617414041902c7841c690cbfaf91bd0a54feb64.
def TwoNineGrowingSourceCases (a p z r n : Nat) (q : Nat → Nat) : Prop :=
  (a = 0 ∧ z = 1 ∧ r = 0 ∧ n = 0 ∧
    wordPrefix q 4 = [11,7+9*p,12,9] ∧ DecimalDigits.carry q 4 = 1) ∨
  (a = 1 ∧ wordPrefix q 4 = [11,7+9*p,5+9*z,2+9*r] ∧
    DecimalDigits.carry q 4 = r)

-- Existing declaration: P196.Actual196AZeroElevenSevenGrowingHistory.FiveThirteenFifteenFourteenGrowingHistory
-- Source 2325f79db84ab1ee6b3a053c82ffc589b401c841.
def FiveThirteenFifteenFourteenGrowingHistory
    (t L : Nat) (d : Nat → Nat) : Prop :=
  wordPrefix (columnSum d L) 4 = [5,13,15,14] ∧ 8 ≤ L ∧
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K+1 = L ∧ 7 ≤ K ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 1 ∧
      ∃ p z r n, FiveTwelveGrowingPorts (columnSum e K) K p z r n ∧
        DecimalDigits.carry (columnSum e K) 4 = r ∧
        wordPrefix (columnSum e K) 4 = [14,8+9*p,7+9*z,7+9*r] ∧
        (K = 7 → r = 1 ∧ n = z)

-- Existing declaration: P196.Actual196AZeroElevenSevenGrowingHistory.ElevenSevenTwelveNineGrowingHistory
-- Source 2325f79db84ab1ee6b3a053c82ffc589b401c841.
def ElevenSevenTwelveNineGrowingHistory
    (t L : Nat) (d : Nat → Nat) : Prop :=
  wordPrefix (columnSum d L) 4 = [11,7,12,9] ∧ 8 ≤ L ∧
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      wordPrefix (columnSum e K) 4 = [5,13,15,14] ∧
      FiveThirteenFifteenFourteenGrowingHistory (t-1) K e

-- Existing declaration: P196.Actual196AZeroElevenSevenGrowingHistory.TwoNineZeroGrowingHistory
-- Source 2325f79db84ab1ee6b3a053c82ffc589b401c841.
def TwoNineZeroGrowingHistory
    (t L : Nat) (d : Nat → Nat) : Prop :=
  wordPrefix (columnSum d L) 4 = [2,9,10,2] ∧ 9 ≤ L ∧
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K+1 = L ∧ 8 ≤ K ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 1 ∧
      ∃ z r n, FiveTwelveGrowingPorts (columnSum e K) K 0 z r n ∧
        wordPrefix (columnSum e K) 2 = [11,7] ∧
        TwoNineGrowingSourceCases 0 0 z r n (columnSum e K) ∧
        ElevenSevenTwelveNineGrowingHistory (t-1) K e

-- Existing declaration: P196.Actual196AZeroElevenSevenExclusion.first_three_of_four
-- Source f1d2e4f6253f4cd2f812d7861ddf56f7b6ed0dfa.
theorem first_three_of_four
    (q : Nat → Nat) (a b c v : Nat)
    (hp : wordPrefix q 4 = [a,b,c,v]) :
    wordPrefix q 3 = [a,b,c] := by
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hp
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hp
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) hp
  change q 0 = a at h0
  change q 1 = b at h1
  change q 2 = c at h2
  rw [prefix_three,h0,h1,h2]

-- Existing declaration: P196.Actual196AZeroElevenSevenExclusion.fourteen_eight_seven_nongrowing_source
-- Source f1d2e4f6253f4cd2f812d7861ddf56f7b6ed0dfa.
theorem fourteen_eight_seven_nongrowing_source
    (p z : Nat) (hp : p < 2) (hz : z < 2) (s : List Nat)
    (h : NoOverflow [14,8+9*p,7+9*z] s 0 0) :
    s = [7,4+4*p,3+5*z+10*p] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 14 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 7 := by simpa using heq0
  have hz0' : z0 = 0 := by simpa using hport0
  rw [hlow0,hz0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique (8+9*p) a1 0 0 z1
    (by omega) (by omega) (by omega) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 4+4*p := by omega
  have hz1' : z1 = p := by omega
  rw [hlow1,hz1'] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,_hport2,_hlow2⟩ := nongrowing_inverse_unique (7+9*z) a2 0 p z2
    (by omega) (by omega) (by omega) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 3+5*z+10*p := by omega
  cases tail2
  rw [hs0,hs1,hs2,h0,h1,h2]

-- Existing declaration: P196.Actual196AZeroElevenSevenExclusion.seven_four_growing_impossible
-- Source f1d2e4f6253f4cd2f812d7861ddf56f7b6ed0dfa.
theorem seven_four_growing_impossible
    (v : Nat) (s : List Nat) (h : OverflowTail [4,v] s 16 1 1) : False := by
  obtain ⟨a,z,_s1,_hs,_ha,hz,hy,hv,_tail⟩ := overflow_uncons h
  have hb := growing_output_bounds 7 1 4 a z (by decide) hz hy hv
  omega

-- Existing declaration: P196.Actual196AZeroElevenSevenExclusion.seven_four_three_plus_nongrowing_source
-- Source f1d2e4f6253f4cd2f812d7861ddf56f7b6ed0dfa.
theorem seven_four_three_plus_nongrowing_source
    (z : Nat) (hz : z < 2) (s : List Nat)
    (h : NoOverflow [7,4,3+5*z] s 0 0) :
    s = [3,12,1+2*z] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 7 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 3 := by simpa using heq0
  have hz0' : z0 = 1 := by simpa using hport0
  rw [hlow0,hz0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 4 a1 0 1 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 12 := by simpa using heq1
  have hz1' : z1 = 0 := by simpa using hport1
  rw [hlow1,hz1'] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,_hport2,_hlow2⟩ := nongrowing_inverse_unique (3+5*z) a2 1 0 z2
    (by omega) (by omega) (by omega) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 1+2*z := by omega
  cases tail2
  rw [hs0,hs1,hs2,h0,h1,h2]

-- Existing declaration: P196.Actual196AZeroElevenSevenExclusion.three_twelve_growing_third_lower
-- Source f1d2e4f6253f4cd2f812d7861ddf56f7b6ed0dfa.
theorem three_twelve_growing_third_lower
    (v : Nat) (s : List Nat) (h : OverflowTail [12,v] s 12 1 1) :
    8 ≤ v := by
  obtain ⟨a,z,_s1,_hs,ha,hz,_hy,hv,tail⟩ := overflow_uncons h
  obtain ⟨b,w,_s2,_hs2,_hb,hw,hy2,hv2,_tail2⟩ := overflow_uncons tail
  have hmod := Nat.mod_lt (a+1) (by decide : 0 < 10)
  have hzCases : z = 0 ∨ z = 1 := by omega
  rcases hzCases with hz0 | hz1
  · rw [hz0] at hv
    change 12 = (a+1)%10+2 at hv
    omega
  · rw [hz1] at hv hy2
    change 12 = (a+1)%10+3 at hv
    change (a+w)/10 = 1 at hy2
    have hdivision := Nat.mod_add_div (a+1) 10
    have hreverse := Nat.mod_add_div (a+w) 10
    have ha18 : a = 18 := by omega
    rw [ha18] at hv2
    change v = (b+1)%10+(18+w)%10 at hv2
    have hwCases : w = 0 ∨ w = 1 := by omega
    rcases hwCases with hw0 | hw1
    · rw [hw0] at hv2
      change v = (b+1)%10+8 at hv2
      omega
    · rw [hw1] at hv2
      change v = (b+1)%10+9 at hv2
      omega

-- Existing declaration: P196.Actual196AZeroElevenSevenExclusion.three_twelve_nongrowing_prefix
-- Source f1d2e4f6253f4cd2f812d7861ddf56f7b6ed0dfa.
theorem three_twelve_nongrowing_prefix
    (v : Nat) (s : List Nat) (h : NoOverflow [3,12,v] s 0 0) :
    ∃ u, s = [1,16,u] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 3 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 1 := by simpa using heq0
  have hz0' : z0 = 1 := by simpa using hport0
  rw [hlow0,hz0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,_hport1,_hlow1⟩ := nongrowing_inverse_unique 12 a1 0 1 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 16 := by simpa using heq1
  obtain ⟨a2,_z2,_s3,hs2,_ha2,_hz2,_hy2,_hv2,tail2⟩ := nongrowing_uncons tail1
  cases tail2
  exact ⟨a2,by rw [hs0,hs1,hs2,h0,h1]⟩

-- Existing declaration: P196.Actual196SevenHighIncomingGrowth.nongrowth_front_equations
-- Source c7560107022e2f1ea89cd531c5076bee708d6036.
theorem nongrowth_front_equations (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 2 ≤ L)
    (hg : DecimalDigits.carry q L = 0) :
    nextColumns q L 0 = 2 * q 0 + DecimalDigits.carry q (L - 1) ∧
      nextColumns q L 1 +
          10 * (q 1 / 10 + DecimalDigits.carry q (L - 1)) =
        2 * q 1 + DecimalDigits.carry q (L - 2) ∧
      DecimalDigits.carry q (L - 1) =
        (q 1 + DecimalDigits.carry q (L - 2)) / 10 := by
  have hc0 : DecimalDigits.carry q 0 = 0 := rfl
  have htop := (folded_carry_transition q L 0 ha.1 ha.2.2.2.1).2
  simp only [Nat.sub_zero, hg] at htop
  have hc1 : DecimalDigits.carry q 1 = 0 := by
    change (q 0 + 0) / 10 = 0
    omega
  have hc2 : DecimalDigits.carry q 2 = q 1 / 10 := by
    change (q 1 + DecimalDigits.carry q 1) / 10 = q 1 / 10
    rw [hc1, Nat.add_zero]
  have he0 := next_column_no_overflow q L 0 ha.1 ha.2.2.2.1 hg
  simp only [Nat.zero_add, Nat.sub_zero, hc0, hc1, hg,
    Nat.add_zero, Nat.mul_zero] at he0
  have he1 := next_column_no_overflow q L 1 (by omega) ha.2.2.2.1 hg
  have hp1 := (folded_carry_transition q L 1 (by omega) ha.2.2.2.1).2
  have hind : L - 1 - 1 = L - 2 := by omega
  simp only [Nat.reduceAdd, hc1, hc2, hind, Nat.add_zero] at he1 hp1
  exact ⟨he0, he1, hp1⟩

-- Existing declaration: P196.Actual196SevenHighIncomingGrowth.actual_one_large_impossible
-- Source c7560107022e2f1ea89cd531c5076bee708d6036.
theorem actual_one_large_impossible (t L : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hL : 3 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hzero : columnSum d L 0 = 1)
    (hsecond : 11 ≤ columnSum d L 1) : False := by
  obtain ⟨e,K,he,hwidth,hcols,ho⟩ :=
    actual_head_one_growing_predecessor t L d ht (by omega) hd hzero
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  change DecimalDigits.carry q K = 1 at ho
  have hKL : K+1 = L := by simpa [nextWidth,ho] using hwidth
  have hip : wordPrefix (nextColumns q K) 2 = [1,columnSum d L 1] := by
    rw [image_two q K L d (by omega) hcols,prefix_two,hzero]
  have hdead : ∀ s, OverflowTail [columnSum d L 1] s 10 1 1 → False := by
    intro s htail
    obtain ⟨a,z,_s,_heq,_ha,hz,_hy,hv,_tail⟩ := overflow_uncons htail
    simp only [SevenColumn.lowDigit] at hv
    omega
  have hn := short_forward_nongrowing 1 [columnSum d L 1]
    (by decide) (by decide) hdead q K ha (by change 2 ≤ K; omega) hip
  omega

end Actual196FourteenSourceNineReturnSlice
