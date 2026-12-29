import P196.Actual196FourteenETinyFifthObstruction

/-!
Public access to the historical actual [5,12,15] growing-predecessor scope.
All seven private dependencies below are literal copies from the accepted
TinyFifth provider f64db85e9ccb1ce6b80c46fd1117dde7f3168ce5.
They retain the older 34e148d2 attribution and receive zero new mathematical credit.
No original actual-time premise is added or inferred.
-/
namespace Actual196FiveFamilyFinalFZeroQContinuation

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneLowFourStepMode

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/- Exact private declaration from accepted f64db85e9ccb1ce6b80c46fd1117dde7f3168ce5,
   Actual196FourteenETinyFifthObstruction.one_eight_small_growing_impossible; zero new credit. -/
private theorem one_eight_small_growing_impossible
    (u : Nat) (hu : u ≤ 5) (s : List Nat)
    (h : OverflowTail [8,u] s 10 1 1) : False := by
  obtain ⟨a,z,_s1,_hs,ha,hz,hy,hv,tail⟩ := overflow_uncons h
  obtain ⟨b,w,_s2,_hs2,_hb,hw,hy2,hv2,_tail2⟩ := overflow_uncons tail
  obtain ⟨haeq,hlow⟩ := growing_source_balance 1 7 1 a z w
    (by decide) (by decide) (by decide) ha hz hw hy hv hy2
  rw [hlow,haeq] at hv2
  rw [haeq] at hy2
  have hbound := growing_output_bounds 7 z u b w hz hw hy2 hv2
  omega

/- Exact private declaration from accepted f64db85e9ccb1ce6b80c46fd1117dde7f3168ce5,
   Actual196FourteenETinyFifthObstruction.actual_one_eight_small_impossible; zero new credit. -/
private theorem actual_one_eight_small_impossible
    (t L u : Nat) (d : Nat → Nat)
    (hL : 4 ≤ L) (hu : u ≤ 5)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [1,8,u]) : False := by
  have ht := actual_width_four_positive t L d hL hd
  have hhead := congrArg (fun s : List Nat => s.headD 0) hp
  change columnSum d L 0 = 1 at hhead
  obtain ⟨e,K,he,hwidth,hcols,ho⟩ :=
    actual_head_one_growing_predecessor t L d ht (by omega) hd hhead
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  change DecimalDigits.carry q K = 1 at ho
  have hKeq : K+1 = L := by simpa [nextWidth,ho] using hwidth
  have hip := (image_three q K L d (by omega) hcols).trans hp
  have hzero := short_forward_nongrowing 1 [8,u] (by decide) (by decide)
    (one_eight_small_growing_impossible u hu) q K ha
    (by change 3 ≤ K; omega) hip
  omega

/- Exact private declaration from accepted f64db85e9ccb1ce6b80c46fd1117dde7f3168ce5,
   Actual196FourteenETinyFifthObstruction.two_sixteen_four_plus_nongrowing_source; zero new credit. -/
private theorem two_sixteen_four_plus_nongrowing_source
    (x : Nat) (hx : x < 2) (s : List Nat)
    (h : NoOverflow [2,16,4+3*x] s 0 0) : s = [1,8,2+x] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 2 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 1 := by simpa using heq0
  have hz0eq : z0 = 0 := by simpa using hport0
  rw [hlow0,hz0eq] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 16 a1 0 0 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 8 := by simpa using heq1
  have hz1eq : z1 = 0 := by simpa using hport1
  rw [hlow1,hz1eq] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,_hport2,_hlow2⟩ := nongrowing_inverse_unique (4+3*x) a2 0 0 z2
    (by omega) (by omega) (by omega) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 2+x := by
    have hxcase : x = 0 ∨ x = 1 := by omega
    rcases hxcase with rfl | rfl <;> simpa using heq2
  cases tail2
  rw [hs0,hs1,hs2,h0,h1,h2]

/- Exact private declaration from accepted f64db85e9ccb1ce6b80c46fd1117dde7f3168ce5,
   Actual196FourteenETinyFifthObstruction.five_twelve_ten_plus_nongrowing_source; zero new credit. -/
private theorem five_twelve_ten_plus_nongrowing_source
    (x : Nat) (hx : x < 2) (s : List Nat)
    (h : NoOverflow [5,12,10+5*x] s 0 0) : s = [2,16,4+3*x] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 5 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 2 := by simpa using heq0
  have hz0eq : z0 = 1 := by simpa using hport0
  rw [hlow0,hz0eq] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 12 a1 0 1 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 16 := by simpa using heq1
  have hz1eq : z1 = 0 := by simpa using hport1
  rw [hlow1,hz1eq] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,_hport2,_hlow2⟩ := nongrowing_inverse_unique (10+5*x) a2 1 0 z2
    (by omega) (by omega) (by omega) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 4+3*x := by
    have hxcase : x = 0 ∨ x = 1 := by omega
    rcases hxcase with rfl | rfl <;> simpa using heq2
  cases tail2
  rw [hs0,hs1,hs2,h0,h1,h2]

/- Exact private declaration from accepted f64db85e9ccb1ce6b80c46fd1117dde7f3168ce5,
   Actual196FourteenETinyFifthObstruction.actual_two_sixteen_four_plus_nongrowing_predecessor; zero new credit. -/
private theorem actual_two_sixteen_four_plus_nongrowing_predecessor
    (t L x : Nat) (d : Nat → Nat)
    (hL : 4 ≤ L) (hx : x < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [2,16,4+3*x]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      wordPrefix (columnSum e K) 3 = [1,8,2+x] := by
  have ht := actual_width_four_positive t L d hL hd
  obtain ⟨e,K,he,hwidth,hcols⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by unfold nextWidth; split <;> omega
  have hK : 3 ≤ K := by omega
  have hip := (image_three q K L d (by omega) hcols).trans hp
  have ho := short_forward_nongrowing 2 [16,4+3*x] (by decide) (by decide)
    (by
      intro s hs
      obtain ⟨a,z,_r,_heq,_ha,hz,hy,hv,_tail⟩ := overflow_uncons hs
      have hbound := (growing_output_bounds 2 1 16 a z
        (by decide) hz hy hv).2
      omega)
    q K ha (by change 3 ≤ K; omega) hip
  have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_prefix q K 3 [2,16,4+3*x] ha hK ho hip
  have hsource := two_sixteen_four_plus_nongrowing_source x hx _ hno
  exact ⟨e,K,he,hKeq,hwidth,hcols,ho,hsource⟩

/- Exact private declaration from accepted f64db85e9ccb1ce6b80c46fd1117dde7f3168ce5,
   Actual196FourteenETinyFifthObstruction.actual_two_sixteen_four_plus_impossible; zero new credit. -/
private theorem actual_two_sixteen_four_plus_impossible
    (t L x : Nat) (d : Nat → Nat)
    (hL : 4 ≤ L) (hx : x < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [2,16,4+3*x]) : False := by
  obtain ⟨e,K,he,hKeq,_hwidth,_hcols,_ho,hsource⟩ :=
    actual_two_sixteen_four_plus_nongrowing_predecessor t L x d hL hx hd hp
  exact actual_one_eight_small_impossible (t-1) K (2+x) e (by omega) (by omega) he hsource

/- Exact private declaration from accepted f64db85e9ccb1ce6b80c46fd1117dde7f3168ce5,
   Actual196FourteenETinyFifthObstruction.actual_five_twelve_ten_plus_growing_predecessor; zero new credit. -/
private theorem actual_five_twelve_ten_plus_growing_predecessor
    (t L x : Nat) (d : Nat → Nat)
    (hL : 4 ≤ L) (hx : x < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [5,12,10+5*x]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K+1 = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 1 := by
  have ht := actual_width_four_positive t L d hL hd
  obtain ⟨e,K,he,hwidth,hcols⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by unfold nextWidth; split <;> omega
  have hK : 3 ≤ K := by omega
  have hip := (image_three q K L d (by omega) hcols).trans hp
  have ho : DecimalDigits.carry q K = 1 := by
    by_cases hzero : DecimalDigits.carry q K = 0
    · have hKeq : K = L := by simpa [nextWidth,hzero] using hwidth
      have hno := nongrowing_prefix q K 3 [5,12,10+5*x] ha hK hzero hip
      have hsource := five_twelve_ten_plus_nongrowing_source x hx _ hno
      exact False.elim (actual_two_sixteen_four_plus_impossible
        (t-1) K x e (by omega) hx he hsource)
    · have hbound := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
      omega
  have hKeq : K+1 = L := by simpa [nextWidth,ho] using hwidth
  exact ⟨e,K,he,hKeq,hwidth,hcols,ho⟩

theorem actual_five_twelve_fifteen_growing_predecessor
    (t L : Nat) (d : Nat → Nat) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [5,12,15]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K+1 = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 1 := by
  exact actual_five_twelve_ten_plus_growing_predecessor
    t L 1 d hL (by decide) hd (by simpa only using hp)

end Actual196FiveFamilyFinalFZeroQContinuation

#print axioms Actual196FiveFamilyFinalFZeroQContinuation.actual_five_twelve_fifteen_growing_predecessor
