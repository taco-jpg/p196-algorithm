import P196.Actual196BandP1SurvivorIncoming

/-!
Terminal histories of the two remaining p=1 nongrowing alternatives.
The direct pending source is retained by its exact author locator.
The already checked Slice06 actual [11,18] exclusion is reused unchanged.
No complete band exclusion or actual occurrence is asserted.
-/
namespace Actual196BandP1TerminalHistories

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneLowFourStepMode
open Actual196BandP1SurvivorIncoming

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

-- The first-column calculation is the existing Slice06 proof with its unused
-- later coefficients generalized; no new [11,18] exclusion is claimed.
private theorem two_eleven_growing_second
    (v w : Nat) (s : List Nat)
    (h : OverflowTail [11,v,w] s 11 1 1) : s.headD 0 = 18 := by
  obtain ⟨a,z,_s1,hs1,ha,hz,_hy,hv,tail1⟩ := overflow_uncons h
  obtain ⟨r,hr,hreverse⟩ := tail1.outer_carry
  have hsum := Nat.mod_add_div (a+1) 10
  have hrev := Nat.mod_add_div (a+r) 10
  have heq : a = 18 := by
    have hz' : z = 0 ∨ z = 1 := by omega
    rcases hz' with hz0 | hz1
    · rw [hz0] at hv
      change 11 = (a+1)%10+1 at hv
      omega
    · rw [hz1] at hv hreverse
      change 11 = (a+1)%10+2 at hv
      change (a+r)/10 = 1 at hreverse
      omega
  rw [hs1]
  change a = 18
  exact heq

theorem actual_two_eleven_four_nongrowing_predecessor
    (t L v w : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [2,11,v,w]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      NoOverflow [2,11,v,w] (wordPrefix (columnSum e K) 4) 0 0 := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hwidth,hcols⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 4 ≤ K := by omega
  have hip := (image_four q K L d (by omega) hcols).trans hp
  by_cases ho : DecimalDigits.carry q K = 0
  · have hKL : K = L := by simpa [nextWidth,ho] using hwidth
    exact ⟨e,K,he,hKL,hwidth,hcols,ho,
      nongrowing_prefix q K 4 [2,11,v,w] ha hK ho hip⟩
  · have hb := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K = 1 := by omega
    obtain ⟨h0,htail⟩ :=
      Actual196FourteenSourceEighteenZeroReturn.growing_four_frame
        2 11 v w (by decide) (by decide) q K ha hK ho1 hip
    have h1 := two_eleven_growing_second v w _ htail
    change q 1 = 18 at h1
    have hs : wordPrefix q 2 = [11,18] := by
      change [q 0,q 1] = [11,18]
      rw [h0,h1]
    exact False.elim
      (Actual196FourteenSourceNineReturnSlice.actual_eleven_eighteen_impossible
        (t-1) K e hK he hs)

private theorem five_two_forward_nongrowing
    (v w : Nat) (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 4 ≤ K)
    (hp : wordPrefix (nextColumns q K) 4 = [5,2,v,w]) :
    DecimalDigits.carry q K = 0 := by
  apply short_forward_nongrowing 5 [2,v,w] (by decide) (by decide) ?_
    q K ha (by change 4 ≤ K; exact hK) hp
  intro s h
  obtain ⟨a,z,_s1,_hs1,_ha,hz,hy,hv,_tail1⟩ := overflow_uncons h
  have hb := growing_output_bounds 5 1 2 a z (by decide) hz hy hv
  omega

private theorem actual_one_five_dead_four
    (t L a b : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [1,5,a,b])
    (hdead : ∀ s, OverflowTail [5,a,b] s 10 1 1 → False) : False := by
  have ht := actual_width_four_positive t L d (by omega) hd
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hp
  change columnSum d L 0 = 1 at h0
  obtain ⟨e,K,he,hw,hcols,ho⟩ :=
    actual_head_one_growing_predecessor t L d ht (by omega) hd h0
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hw
  change DecimalDigits.carry q K = 1 at ho
  have hKL : K+1 = L := by simpa [nextWidth,ho] using hw
  have hip := (image_four q K L d (by omega) hcols).trans hp
  obtain ⟨_h0,htail⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.growing_four_frame
      1 5 a b (by decide) (by decide) q K ha (by omega) ho hip
  exact hdead _ htail

private theorem one_five_twelve_small_growing_impossible
    (v : Nat) (hv : v < 7) (s : List Nat)
    (h : OverflowTail [5,12,v] s 10 1 1) : False := by
  obtain ⟨a,z,_s1,_hs1,ha,hz,hy1,hv1,tail1⟩ := overflow_uncons h
  obtain ⟨b,w,_s2,_hs2,hb,hw,hy2,hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨c,u,_s3,_hs3,_hc,hu,hy3,hv3,_tail3⟩ := overflow_uncons tail2
  obtain ⟨heq1,hlow1⟩ := growing_source_balance 1 4 1 a z w
    (by decide) (by decide) (by decide) ha hz hw hy1 hv1 hy2
  rw [hlow1,heq1] at hv2
  rw [heq1] at hy2
  obtain ⟨heq2,hlow2⟩ := growing_source_balance 4 8 z b w u
    (by decide) (by decide) hz hb hw hu hy2 hv2 hy3
  rw [hlow1,hlow2,heq2] at hv3
  rw [heq2] at hy3
  have hbound := growing_output_bounds 8 w v c u hw hu hy3 hv3
  omega

theorem actual_one_five_twelve_small_impossible
    (t L v : Nat) (d : Nat → Nat) (hL : 5 ≤ L) (hv : v < 7)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [1,5,12,v]) : False :=
  actual_one_five_dead_four t L 12 v d hL hd hp
    (one_five_twelve_small_growing_impossible v hv)

private theorem one_five_thirteen_small_growing_impossible
    (v : Nat) (hv : v < 8) (s : List Nat)
    (h : OverflowTail [5,13,v] s 10 1 1) : False := by
  obtain ⟨a,z,_s1,_hs1,ha,hz,hy1,hv1,tail1⟩ := overflow_uncons h
  obtain ⟨b,w,_s2,_hs2,hb,hw,hy2,hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨c,u,_s3,_hs3,_hc,hu,hy3,hv3,_tail3⟩ := overflow_uncons tail2
  obtain ⟨heq1,hlow1⟩ := growing_source_balance 1 4 1 a z w
    (by decide) (by decide) (by decide) ha hz hw hy1 hv1 hy2
  rw [hlow1,heq1] at hv2
  rw [heq1] at hy2
  rw [hlow1] at hv3
  change (4+9*z+w)/10 = z at hy2
  change 13 = (b+z)%10 + (4+9*z+w)%10 at hv2
  change (b+u)/10 = w at hy3
  change v = (c+(b+z)/10)%10 + (b+u)%10 at hv3
  have hz' : z = 0 ∨ z = 1 := by omega
  have hw' : w = 0 ∨ w = 1 := by omega
  rcases hz' with rfl | rfl <;> rcases hw' with rfl | rfl <;> omega

theorem actual_one_five_thirteen_small_impossible
    (t L v : Nat) (d : Nat → Nat) (hL : 5 ≤ L) (hv : v < 8)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [1,5,13,v]) : False :=
  actual_one_five_dead_four t L 13 v d hL hd hp
    (one_five_thirteen_small_growing_impossible v hv)

private theorem one_five_fourteen_large_growing_impossible
    (v : Nat) (hv : 10 ≤ v) (s : List Nat)
    (h : OverflowTail [5,14,v] s 10 1 1) : False := by
  obtain ⟨a,z,_s1,_hs1,ha,hz,hy1,hv1,tail1⟩ := overflow_uncons h
  obtain ⟨b,w,_s2,_hs2,hb,hw,hy2,hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨c,u,_s3,_hs3,_hc,hu,hy3,hv3,_tail3⟩ := overflow_uncons tail2
  obtain ⟨heq1,hlow1⟩ := growing_source_balance 1 4 1 a z w
    (by decide) (by decide) (by decide) ha hz hw hy1 hv1 hy2
  rw [hlow1,heq1] at hv2
  rw [heq1] at hy2
  rw [hlow1] at hv3
  change (4+9*z+w)/10 = z at hy2
  change 14 = (b+z)%10 + (4+9*z+w)%10 at hv2
  change (b+u)/10 = w at hy3
  change v = (c+(b+z)/10)%10 + (b+u)%10 at hv3
  have hz' : z = 0 ∨ z = 1 := by omega
  have hw' : w = 0 ∨ w = 1 := by omega
  rcases hz' with rfl | rfl <;> rcases hw' with rfl | rfl <;> omega

theorem actual_one_five_fourteen_large_impossible
    (t L v : Nat) (d : Nat → Nat) (hL : 5 ≤ L) (hv : 10 ≤ v)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [1,5,14,v]) : False :=
  actual_one_five_dead_four t L 14 v d hL hd hp
    (one_five_fourteen_large_growing_impossible v hv)

private theorem two_eleven_four_five_nongrowing_source
    (s : List Nat) (h : NoOverflow [2,11,4,5] s 0 0) :
    s = [1,5,12,2] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ :=
    nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ :=
    nongrowing_inverse_unique (2) a0 (0) (0) z0
      (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 1 := by simpa using heq0
  have hz0eq : z0 = 0 := by simpa using hport0
  rw [hlow0,hz0eq] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ :=
    nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ :=
    nongrowing_inverse_unique (11) a1 (0) (0) z1
      (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 5 := by simpa using heq1
  have hz1eq : z1 = 1 := by simpa using hport1
  rw [hlow1,hz1eq] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ :=
    nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ :=
    nongrowing_inverse_unique (4) a2 (0) (1) z2
      (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 12 := by simpa using heq2
  have hz2eq : z2 = 0 := by simpa using hport2
  rw [hlow2,hz2eq] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ :=
    nongrowing_uncons tail2
  obtain ⟨heq3,_hport3,_hlow3⟩ :=
    nongrowing_inverse_unique (5) a3 (1) (0) z3
      (by decide) (by decide) (by decide) ha3 (by decide) hz3 hy3 hv3
  have h3 : a3 = 2 := by simpa using heq3
  cases tail3
  rw [hs0,hs1,hs2,hs3,h0,h1,h2,h3]

private theorem two_eleven_nine_four_nongrowing_sources
    (s : List Nat) (h : NoOverflow [2,11,9,4] s 0 0) :
    s = [1,5,9,12] ∨ s = [1,5,14,11] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ :=
    nongrowing_inverse_unique 2 a0 0 0 z0
      (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 1 := by simpa using heq0
  have hz0eq : z0 = 0 := by simpa using hport0
  rw [hlow0,hz0eq] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ :=
    nongrowing_inverse_unique 11 a1 0 0 z1
      (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 5 := by simpa using heq1
  have hz1eq : z1 = 1 := by simpa using hport1
  rw [hlow1,hz1eq] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  have hcases : (a2 = 9 ∧ a3 = 12) ∨ (a2 = 14 ∧ a3 = 11) := by
    have hz2' : z2 = 0 ∨ z2 = 1 := by omega
    have hz3' : z3 = 0 ∨ z3 = 1 := by omega
    rcases hz2' with rfl | rfl <;> rcases hz3' with rfl | rfl <;>
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2 hy3 hv3 <;> omega
  cases tail3
  rcases hcases with ⟨h2,h3⟩ | ⟨h2,h3⟩ <;>
    simp [hs0,hs1,hs2,hs3,h0,h1,h2,h3]

private theorem two_eleven_six_nine_fourteen_nongrowing_sources
    (w : Nat) (hw : w = 9 ∨ w = 14) (s : List Nat)
    (h : NoOverflow [2,11,6,w] s 0 0) :
    (w = 9 ∧ s = [1,5,13,4]) ∨
    (w = 9 ∧ s = [1,5,13,9]) ∨
    (w = 14 ∧ s = [1,5,13,6]) := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ :=
    nongrowing_inverse_unique 2 a0 0 0 z0
      (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 1 := by simpa using heq0
  have hz0eq : z0 = 0 := by simpa using hport0
  rw [hlow0,hz0eq] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ :=
    nongrowing_inverse_unique 11 a1 0 0 z1
      (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 5 := by simpa using heq1
  have hz1eq : z1 = 1 := by simpa using hport1
  rw [hlow1,hz1eq] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ :=
    nongrowing_inverse_unique 6 a2 0 1 z2
      (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 13 := by simpa using heq2
  have hz2eq : z2 = 0 := by simpa using hport2
  rw [hlow2,hz2eq] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  have hcases : (w = 9 ∧ a3 = 4) ∨ (w = 9 ∧ a3 = 9) ∨ (w = 14 ∧ a3 = 6) := by
    rcases hw with hw9 | hw14
    · rw [hw9] at hv3
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3
      omega
    · rw [hw14] at hv3
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3
      omega
  cases tail3
  rcases hcases with ⟨hw9,h3⟩ | ⟨hw9,h3⟩ | ⟨hw14,h3⟩
  · exact Or.inl ⟨hw9,by rw [hs0,hs1,hs2,hs3,h0,h1,h2,h3]⟩
  · exact Or.inr (Or.inl ⟨hw9,by rw [hs0,hs1,hs2,hs3,h0,h1,h2,h3]⟩)
  · exact Or.inr (Or.inr ⟨hw14,by rw [hs0,hs1,hs2,hs3,h0,h1,h2,h3]⟩)

theorem actual_two_eleven_four_five_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [2,11,4,5]) : False := by
  obtain ⟨e,K,he,hKL,_hw,_hcols,_ho,hno⟩ :=
    actual_two_eleven_four_nongrowing_predecessor t L 4 5 d hL hd hp
  have hs := two_eleven_four_five_nongrowing_source _ hno
  exact actual_one_five_twelve_small_impossible (t-1) K 2 e (by omega)
    (by decide) he hs

theorem actual_two_eleven_nine_four_history
    (t L : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [2,11,9,4]) :
    ∃ e K, SameNongrowingFourStep t L d e K [2,11,9,4] [1,5,9,12] := by
  obtain ⟨e,K,he,hKL,hw,hcols,ho,hno⟩ :=
    actual_two_eleven_four_nongrowing_predecessor t L 9 4 d hL hd hp
  rcases two_eleven_nine_four_nongrowing_sources _ hno with hs | hs
  · exact ⟨e,K,he,hKL,hw,hcols,ho,hp,hs,hno⟩
  · exact False.elim (actual_one_five_fourteen_large_impossible
      (t-1) K 11 e (by omega) (by decide) he hs)

theorem actual_two_eleven_six_nine_fourteen_history
    (t L w : Nat) (d : Nat → Nat) (hL : 5 ≤ L) (hwcase : w = 9 ∨ w = 14)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [2,11,6,w]) :
    w = 9 ∧ ∃ e K, SameNongrowingFourStep t L d e K [2,11,6,9] [1,5,13,9] := by
  obtain ⟨e,K,he,hKL,hw,hcols,ho,hno⟩ :=
    actual_two_eleven_four_nongrowing_predecessor t L 6 w d hL hd hp
  rcases two_eleven_six_nine_fourteen_nongrowing_sources w hwcase _ hno with
    ⟨_hw9,hs⟩ | ⟨hw9,hs⟩ | ⟨_hw14,hs⟩
  · exact False.elim (actual_one_five_thirteen_small_impossible
      (t-1) K 4 e (by omega) (by decide) he hs)
  · have hp9 : wordPrefix (columnSum d L) 4 = [2,11,6,9] := by simpa [hw9] using hp
    have hn9 : NoOverflow [2,11,6,9] (wordPrefix (columnSum e K) 4) 0 0 := by
      simpa [hw9] using hno
    exact ⟨hw9,e,K,he,hKL,hw,hcols,ho,hp9,hs,hn9⟩
  · exact False.elim (actual_one_five_thirteen_small_impossible
      (t-1) K 6 e (by omega) (by decide) he hs)

private theorem five_two_nine_ten_nongrowing_sources
    (s : List Nat) (h : NoOverflow [5,2,9,10] s 0 0) :
    s = [2,11,4,5] ∨ s = [2,11,9,4] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ :=
    nongrowing_inverse_unique 5 a0 0 0 z0
      (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 2 := by simpa using heq0
  have hz0eq : z0 = 1 := by simpa using hport0
  rw [hlow0,hz0eq] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ :=
    nongrowing_inverse_unique 2 a1 0 1 z1
      (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 11 := by simpa using heq1
  have hz1eq : z1 = 0 := by simpa using hport1
  rw [hlow1,hz1eq] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  have hcases : (a2 = 4 ∧ a3 = 5) ∨ (a2 = 9 ∧ a3 = 4) := by
    have hz2' : z2 = 0 ∨ z2 = 1 := by omega
    have hz3' : z3 = 0 ∨ z3 = 1 := by omega
    rcases hz2' with rfl | rfl <;> rcases hz3' with rfl | rfl <;>
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2 hy3 hv3 <;> omega
  cases tail3
  rcases hcases with ⟨h2,h3⟩ | ⟨h2,h3⟩ <;>
    simp [hs0,hs1,hs2,hs3,h0,h1,h2,h3]

private theorem five_two_fourteen_nine_nongrowing_sources
    (s : List Nat) (h : NoOverflow [5,2,14,9] s 0 0) :
    s = [2,11,6,9] ∨ s = [2,11,6,14] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ :=
    nongrowing_inverse_unique 5 a0 0 0 z0
      (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 2 := by simpa using heq0
  have hz0eq : z0 = 1 := by simpa using hport0
  rw [hlow0,hz0eq] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ :=
    nongrowing_inverse_unique 2 a1 0 1 z1
      (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 11 := by simpa using heq1
  have hz1eq : z1 = 0 := by simpa using hport1
  rw [hlow1,hz1eq] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ :=
    nongrowing_inverse_unique 14 a2 1 0 z2
      (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 6 := by simpa using heq2
  have hz2eq : z2 = 1 := by simpa using hport2
  rw [hlow2,hz2eq] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  have hcases : a3 = 9 ∨ a3 = 14 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3
    omega
  cases tail3
  rcases hcases with h3 | h3 <;> simp [hs0,hs1,hs2,hs3,h0,h1,h2,h3]

def FiveTwoNineTenHistory (t L : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K, SameNongrowingFourStep t L d e K [5,2,9,10] [2,11,9,4] ∧
    ∃ f H, SameNongrowingFourStep (t-1) K e f H [2,11,9,4] [1,5,9,12]

def FiveTwoFourteenNineHistory (t L : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K, SameNongrowingFourStep t L d e K [5,2,14,9] [2,11,6,9] ∧
    ∃ f H, SameNongrowingFourStep (t-1) K e f H [2,11,6,9] [1,5,13,9]

theorem actual_five_two_nine_ten_history
    (t L : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [5,2,9,10]) :
    FiveTwoNineTenHistory t L d := by
  obtain ⟨e,K,he,hKL,hw,hcols,ho,hno⟩ :=
    actual_nongrowing_four_relation t L 5 2 9 10 d hL hd hp
      (five_two_forward_nongrowing 9 10)
  rcases five_two_nine_ten_nongrowing_sources _ hno with hs | hs
  · exact False.elim (actual_two_eleven_four_five_impossible (t-1) K e (by omega) he hs)
  · have htail := actual_two_eleven_nine_four_history (t-1) K e (by omega) he hs
    exact ⟨e,K,⟨he,hKL,hw,hcols,ho,hp,hs,hno⟩,htail⟩

theorem actual_five_two_fourteen_nine_history
    (t L : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [5,2,14,9]) :
    FiveTwoFourteenNineHistory t L d := by
  obtain ⟨e,K,he,hKL,hw,hcols,ho,hno⟩ :=
    actual_nongrowing_four_relation t L 5 2 14 9 d hL hd hp
      (five_two_forward_nongrowing 14 9)
  have hcases := five_two_fourteen_nine_nongrowing_sources _ hno
  have hs : ∃ w, (w = 9 ∨ w = 14) ∧ wordPrefix (columnSum e K) 4 = [2,11,6,w] := by
    rcases hcases with hs9 | hs14
    · exact ⟨9,Or.inl rfl,hs9⟩
    · exact ⟨14,Or.inr rfl,hs14⟩
  obtain ⟨w,hwcase,hsp⟩ := hs
  obtain ⟨hw9,htail⟩ :=
    actual_two_eleven_six_nine_fourteen_history (t-1) K w e (by omega) hwcase he hsp
  have hs9 : wordPrefix (columnSum e K) 4 = [2,11,6,9] := by simpa [hw9] using hsp
  exact ⟨e,K,⟨he,hKL,hw,hcols,ho,hp,hs9,hno⟩,htail⟩

def TenFiveNineZeroTerminalHistory (t L : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K,
    (SameNongrowingFourStep t L d e K [10,5,9,0] [5,2,9,10] ∧
      FiveTwoNineTenHistory (t-1) K e) ∨
    (SameNongrowingFourStep t L d e K [10,5,9,0] [5,2,14,9] ∧
      FiveTwoFourteenNineHistory (t-1) K e)

theorem refine_ten_five_nine_zero_history
    (t L : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (h : TenFiveNineZeroNongrowingHistory t L d) :
    TenFiveNineZeroTerminalHistory t L d := by
  obtain ⟨e,K,hstep⟩ := h
  rcases hstep with hstep | hstep
  · have he := hstep.1
    have hKL := hstep.2.1
    have hs := hstep.2.2.2.2.2.2.1
    have htail := actual_five_two_nine_ten_history (t-1) K e (by omega) he hs
    exact ⟨e,K,Or.inl ⟨hstep,htail⟩⟩
  · have he := hstep.1
    have hKL := hstep.2.1
    have hs := hstep.2.2.2.2.2.2.1
    have htail := actual_five_two_fourteen_nine_history (t-1) K e (by omega) he hs
    exact ⟨e,K,Or.inr ⟨hstep,htail⟩⟩

def BandP1TerminalHistory (t L : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K, SameNongrowingFourStep t L d e K [10,13,15,17] [5,6,17,18] ∧
    ∃ f H, SameNongrowingFourStep (t-1) K e f H [5,6,17,18] [2,13,8,9] ∧
      ∃ g J, SameNongrowingFourStep ((t-1)-1) H f g J [2,13,8,9] [1,6,14,9] ∧
        ∃ a A, Canonical (orbit 196 ((((t-1)-1)-1)-1)) a A ∧
          5 ≤ A ∧ A+1 = J ∧ nextWidth (columnSum a A) A = J ∧
          (∀ i, i < J → nextColumns (columnSum a A) A i = columnSum g J i) ∧
          DecimalDigits.carry (columnSum a A) A = 1 ∧
          wordPrefix (columnSum g J) 4 = [1,6,14,9] ∧
          wordPrefix (columnSum a A) 4 = [10,5,9,0] ∧
          OverflowTail [6,14,9] (segment (columnSum a A) 1 3) 10 1 1 ∧
          TenFiveNineZeroTerminalHistory ((((t-1)-1)-1)-1) A a

theorem actual_ten_thirteen_band_terminal_history
    (t L j u r : Nat) (d : Nat → Nat)
    (hL : 5 ≤ L) (hj : j < 2) (hu : u < 2) (hr : r < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [10,13,6+j+9*u,8-j+9*r]) :
    j = 0 ∧ u = 1 ∧ r = 1 ∧ BandP1TerminalHistory t L d := by
  obtain ⟨hj0,hu1,hr1,hprevious⟩ :=
    actual_ten_thirteen_band_extended_history t L j u r d hL hj hu hr hd hp
  obtain ⟨e,K,h01,f,H,h12,g,J,h23,a,A,ha,hA5,hAJ,hw,hcols,ho,hgp,hap,htail,hnext⟩ :=
    hprevious
  have hfinal := refine_ten_five_nine_zero_history ((((t-1)-1)-1)-1) A a hA5 hnext
  exact ⟨hj0,hu1,hr1,e,K,h01,f,H,h12,g,J,h23,
    a,A,ha,hA5,hAJ,hw,hcols,ho,hgp,hap,htail,hfinal⟩

end Actual196BandP1TerminalHistories

#print axioms Actual196BandP1TerminalHistories.actual_two_eleven_four_nongrowing_predecessor
#print axioms Actual196BandP1TerminalHistories.actual_one_five_twelve_small_impossible
#print axioms Actual196BandP1TerminalHistories.actual_one_five_thirteen_small_impossible
#print axioms Actual196BandP1TerminalHistories.actual_one_five_fourteen_large_impossible
#print axioms Actual196BandP1TerminalHistories.actual_two_eleven_four_five_impossible
#print axioms Actual196BandP1TerminalHistories.actual_two_eleven_nine_four_history
#print axioms Actual196BandP1TerminalHistories.actual_two_eleven_six_nine_fourteen_history
#print axioms Actual196BandP1TerminalHistories.actual_five_two_nine_ten_history
#print axioms Actual196BandP1TerminalHistories.actual_five_two_fourteen_nine_history
#print axioms Actual196BandP1TerminalHistories.refine_ten_five_nine_zero_history
#print axioms Actual196BandP1TerminalHistories.actual_ten_thirteen_band_terminal_history
