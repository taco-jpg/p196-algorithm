import P196.Actual196TwoFourteenPZeroPrehistory

/-!
New obstructions for the disjoint p=0,a=1 branch.
The four private utility copies below are exact bodies from the compiled
ZeroRestriction source 1d4729f3. Existing public obstructions are reused.
No original age assumption is added, and the a=0 branch is untouched.
-/
namespace Actual196TwoFourteenPZeroAOne

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196FourteenSourceEighteenZeroReturn
open Actual196FourteenSourceEighteenZeroRestriction
  (actual_three_two_small_impossible actual_three_two_twelve_impossible
   actual_one_ten_small_impossible)
open Actual196FourteenSourceNineReturnSlice
  (actual_one_large_impossible growing_prefix_frame)
open Actual196TwoFourteenOuterDescent Actual196TwoFourteenPZeroPrehistory

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

-- Exact compiled utility: ZeroRestriction.nongrowing_three_view; source 1d4729f3.
private theorem nongrowing_three_view
    (u v w : Nat) (s : List Nat) (h : NoOverflow [u,v,w] s 0 0) :
    ∃ A B C x y z, s = [A,B,C] ∧
      A < 19 ∧ B < 19 ∧ C < 19 ∧ x < 2 ∧ y < 2 ∧ z < 2 ∧
      SevenColumn.carry A x = 0 ∧ u = lowDigit A 0 + lowDigit A x ∧
      SevenColumn.carry B y = x ∧
      v = lowDigit B (SevenColumn.carry A 0) + lowDigit B y ∧
      SevenColumn.carry C z = y ∧
      w = lowDigit C (SevenColumn.carry B (SevenColumn.carry A 0)) +
        lowDigit C z := by
  obtain ⟨A,x,_s1,hs0,hA,hx,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨B,y,_s2,hs1,hB,hy,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨C,z,_s3,hs2,hC,hz,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  cases tail2
  exact ⟨A,B,C,x,y,z,by rw [hs0,hs1,hs2],hA,hB,hC,hx,hy,hz,
    hy0,hv0,hy1,hv1,hy2,hv2⟩

-- Exact compiled utility: ZeroRestriction.actual_nongrowing_three; source 1d4729f3.
private theorem actual_nongrowing_three
    (t L u v w A B C : Nat) (d : Nat → Nat)
    (hL : 4 ≤ L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [u,v,w])
    (hmode : ∀ q K, Admissible K q → 3 ≤ K →
      wordPrefix (nextColumns q K) 3 = [u,v,w] →
      DecimalDigits.carry q K = 0)
    (hsource : ∀ s, NoOverflow [u,v,w] s 0 0 → s = [A,B,C]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      wordPrefix (columnSum e K) 3 = [A,B,C] := by
  have ht := actual_width_four_positive t L d hL hd
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 3 ≤ K := by omega
  have hip := (image_three q K L d (by omega) hcols).trans hp
  have ho := hmode q K ha hK hip
  have hKL : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_prefix q K 3 [u,v,w] ha hK ho hip
  exact ⟨e,K,he,hKL,hwidth,hcols,ho,hsource _ hno⟩

-- Exact compiled utility: ZeroRestriction.twelve_head_nongrowing; source 1d4729f3.
private theorem twelve_head_nongrowing
    (v w : Nat) (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (_hK : 3 ≤ K)
    (hp : wordPrefix (nextColumns q K) 3 = [12,v,w]) :
    DecimalDigits.carry q K = 0 := by
  have hhead := congrArg (fun s : List Nat => s.headD 0) hp
  change nextColumns q K 0 = 12 at hhead
  exact forward_head_gt_ten_nongrowing q K ha (by omega)

-- Exact compiled utility: ZeroRestriction.six_five_growing_lower; source 1d4729f3.
private theorem six_five_growing_lower
    (v : Nat) (s : List Nat) (h : OverflowTail [5,v] s 15 1 1) :
    9 ≤ v := by
  obtain ⟨A,B,z,u,n,_hs,hA,hB,hz,hu,hn,hy0,hv0,hy1,hv1,hy2⟩ :=
    overflow_two_view 5 v 15 s h
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy0 hv0 hy1 hv1 hy2
  omega

theorem small_second_three_mode
    (u v w : Nat) (hu : 1 ≤ u) (hu9 : u ≤ 9) (hv : v+1 < u)
    (q : Nat → Nat) (K : Nat) (ha : Admissible K q) (hK : 3 ≤ K)
    (hp : wordPrefix (nextColumns q K) 3 = [u,v,w]) :
    DecimalDigits.carry q K = 0 := by
  have hdead : ∀ s, OverflowTail [v,w] s (u+9) 1 1 → False := by
    intro s h
    obtain ⟨A,z,_s,_hs,_hA,hz,_hy,he,_rest⟩ := overflow_uncons h
    simp only [SevenColumn.lowDigit] at he
    omega
  exact short_forward_nongrowing u [v,w] hu hu9 hdead q K ha
    (by change 3 ≤ K; exact hK) hp

theorem three_even_nongrowing_source
    (v : Nat) (hv : v = 2 ∨ v = 4) (s : List Nat)
    (h : NoOverflow [3,v] s 0 0) : s = [1,10+v/2] := by
  obtain ⟨A,x,_s1,hs0,hA,hx,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨B,y,_s2,hs1,hB,hy,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨hAeq,hxeq,_hAlow⟩ := nongrowing_inverse_unique 3 A 0 0 x
    (by decide) (by decide) (by decide) hA (by decide) hx hy0 hv0
  have hAvalue : A = 1 := by simpa using hAeq
  have hxvalue : x = 1 := by simpa using hxeq
  rcases hAvalue with rfl
  rcases hxvalue with rfl
  change v = lowDigit B 0 + lowDigit B y at hv1
  obtain ⟨hBeq,_hBport,_hBlow⟩ := nongrowing_inverse_unique v B 0 1 y
    (by omega) (by omega) (by omega) hB (by decide) hy hy1 hv1
  have hBvalue : B = 10+v/2 := by simpa using hBeq
  cases tail1
  rw [hs0,hs1,hBvalue]

theorem actual_three_even_growing_predecessor
    (t L v w : Nat) (d : Nat → Nat) (hL : 4 ≤ L)
    (hv : v = 2 ∨ v = 4)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [3,v,w]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 1 ∧ K+1 = L := by
  have ht := actual_width_four_positive t L d hL hd
  obtain ⟨e,K,he,hw,hcols⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hw
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hp
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hp
  change columnSum d L 0 = 3 at h0
  change columnSum d L 1 = v at h1
  have hip : wordPrefix (nextColumns q K) 2 = [3,v] := by
    rw [prefix_two,hcols 0 (by omega),hcols 1 (by omega),h0,h1]
  have ho : DecimalDigits.carry q K = 1 := by
    by_cases hz : DecimalDigits.carry q K = 0
    · have hKL : K = L := by simpa [nextWidth,hz] using hw
      have hno := nongrowing_prefix q K 2 [3,v] ha (by omega) hz hip
      have hs := three_even_nongrowing_source v hv _ hno
      have hs0 := congrArg (fun s : List Nat => s.getD 0 0) hs
      have hs1 := congrArg (fun s : List Nat => s.getD 1 0) hs
      change q 0 = 1 at hs0
      change q 1 = 10+v/2 at hs1
      have hprev := actual_width_four_positive (t-1) K e (by omega) he
      exact False.elim (actual_one_large_impossible (t-1) K e hprev
        (by omega) he hs0 (by change 11 ≤ q 1; omega))
    · have hb := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
      omega
  have hKL : K+1 = L := by simpa [nextWidth,ho] using hw
  exact ⟨e,K,he,hw,hcols,ho,hKL⟩

theorem six_four_ten_source
    (s : List Nat) (h : NoOverflow [6,4,10] s 0 0) : s = [3,2,5] := by
  obtain ⟨A,B,C,x,y,z,hs,hA,hB,hC,hx,hy,hz,hy0,hv0,hy1,hv1,hy2,hv2⟩ :=
    nongrowing_three_view 6 4 10 s h
  obtain ⟨hAeq,hxeq,_hAlow⟩ := nongrowing_inverse_unique 6 A 0 0 x
    (by decide) (by decide) (by decide) hA (by decide) hx hy0 hv0
  have hAvalue : A = 3 := by simpa using hAeq
  have hxvalue : x = 0 := by simpa using hxeq
  rcases hAvalue with rfl
  rcases hxvalue with rfl
  change 4 = lowDigit B 0 + lowDigit B y at hv1
  obtain ⟨hBeq,hyeq,_hBlow⟩ := nongrowing_inverse_unique 4 B 0 0 y
    (by decide) (by decide) (by decide) hB (by decide) hy hy1 hv1
  have hBvalue : B = 2 := by simpa using hBeq
  have hyvalue : y = 0 := by simpa using hyeq
  rcases hBvalue with rfl
  rcases hyvalue with rfl
  have hc : C = 5 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2
    omega
  simpa only [hc] using hs

theorem twelve_nine_zero_source
    (s : List Nat) (h : NoOverflow [12,9,0] s 0 0) : s = [6,4,10] := by
  obtain ⟨A,B,C,x,y,z,hs,hA,hB,hC,hx,hy,hz,hy0,hv0,hy1,hv1,hy2,hv2⟩ :=
    nongrowing_three_view 12 9 0 s h
  obtain ⟨hAeq,hxeq,_hAlow⟩ := nongrowing_inverse_unique 12 A 0 0 x
    (by decide) (by decide) (by decide) hA (by decide) hx hy0 hv0
  have hAvalue : A = 6 := by simpa using hAeq
  have hxvalue : x = 0 := by simpa using hxeq
  rcases hAvalue with rfl
  rcases hxvalue with rfl
  change 9 = lowDigit B 0 + lowDigit B y at hv1
  have hBfront : B = 4 ∧ y = 1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 hv1
    omega
  rcases hBfront with ⟨rfl,rfl⟩
  have hc : C = 10 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2
    omega
  simpa only [hc] using hs

theorem actual_six_four_ten_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [6,4,10]) : False := by
  obtain ⟨e,K,he,hKL,_hw,_hcols,_ho,hs⟩ :=
    actual_nongrowing_three t L 6 4 10 3 2 5 d hL hd hp
      (small_second_three_mode 6 4 10 (by decide) (by decide) (by decide))
      six_four_ten_source
  exact actual_three_two_small_impossible (t-1) K 5 e
    (by omega) (by decide) he hs

theorem actual_twelve_nine_zero_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [12,9,0]) : False := by
  obtain ⟨e,K,he,hKL,_hw,_hcols,_ho,hs⟩ :=
    actual_nongrowing_three t L 12 9 0 6 4 10 d hL hd hp
      (twelve_head_nongrowing 9 0) twelve_nine_zero_source
  exact actual_six_four_ten_impossible (t-1) K e (by omega) he hs

theorem three_two_ten_growing_source
    (s : List Nat) (h : OverflowTail [2,10] s 12 1 1) : s = [9,0] := by
  obtain ⟨A,B,z,u,n,hs,hA,hB,hz,hu,hn,hy0,hv0,hy1,hv1,hy2⟩ :=
    overflow_two_view 2 10 12 s h
  have hf : A = 9 ∧ B = 0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy0 hv0 hy1 hv1 hy2
    omega
  simpa only [hf.1,hf.2] using hs

theorem actual_three_two_ten_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [3,2,10]) : False := by
  obtain ⟨e,K,he,hw,hcols,ho,hKL⟩ :=
    actual_three_even_growing_predecessor t L 2 10 d (by omega) (Or.inl rfl) hd hp
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hip := (image_three q K L d (by omega) hcols).trans hp
  obtain ⟨hhead,htail⟩ := growing_prefix_frame 3 [2,10] q K ha
    (by change 3 ≤ K; omega) ho hip
  change q 0 = 12 at hhead
  change OverflowTail [2,10] (segment q 1 2) 12 1 1 at htail
  have hs := three_two_ten_growing_source _ htail
  have h1 := congrArg (fun s : List Nat => s.getD 0 0) hs
  have h2 := congrArg (fun s : List Nat => s.getD 1 0) hs
  change q 1 = 9 at h1
  change q 2 = 0 at h2
  have hsource : wordPrefix q 3 = [12,9,0] := by rw [prefix_three,hhead,h1,h2]
  exact actual_twelve_nine_zero_impossible (t-1) K e (by omega) he hsource

theorem six_five_low_source
    (v : Nat) (hv : v = 0 ∨ v = 1 ∨ v = 4 ∨ v = 5)
    (s : List Nat) (h : NoOverflow [6,5,v] s 0 0) :
    s = [3,2,10+2*(v/4)] := by
  obtain ⟨A,B,C,x,y,z,hs,hA,hB,hC,hx,hy,hz,hy0,hv0,hy1,hv1,hy2,hv2⟩ :=
    nongrowing_three_view 6 5 v s h
  obtain ⟨hAeq,hxeq,_hAlow⟩ := nongrowing_inverse_unique 6 A 0 0 x
    (by decide) (by decide) (by decide) hA (by decide) hx hy0 hv0
  have hAvalue : A = 3 := by simpa using hAeq
  have hxvalue : x = 0 := by simpa using hxeq
  rcases hAvalue with rfl
  rcases hxvalue with rfl
  change 5 = lowDigit B 0 + lowDigit B y at hv1
  obtain ⟨hBeq,hyeq,_hBlow⟩ := nongrowing_inverse_unique 5 B 0 0 y
    (by decide) (by decide) (by decide) hB (by decide) hy hy1 hv1
  have hBvalue : B = 2 := by simpa using hBeq
  have hyvalue : y = 1 := by simpa using hyeq
  rcases hBvalue with rfl
  rcases hyvalue with rfl
  have hc : C = 10+2*(v/4) := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2
    omega
  simpa only [hc] using hs

theorem actual_six_five_low_impossible
    (t L v : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hv : v = 0 ∨ v = 1 ∨ v = 4 ∨ v = 5)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [6,5,v]) : False := by
  have hdead : ∀ s, OverflowTail [5,v] s 15 1 1 → False := by
    intro s h
    have hlow := six_five_growing_lower v s h
    omega
  have mode := fun q K ha hK hip =>
    short_forward_nongrowing 6 [5,v] (by decide) (by decide) hdead q K ha
      (by change 3 ≤ K; exact hK) hip
  obtain ⟨e,K,he,hKL,_hw,_hcols,_ho,hs⟩ :=
    actual_nongrowing_three t L 6 5 v 3 2 (10+2*(v/4)) d (by omega)
      hd hp mode (six_five_low_source v hv)
  by_cases hsmall : v < 4
  · have hsource : wordPrefix (columnSum e K) 3 = [3,2,10] := by
      have hdiv : v/4 = 0 := by omega
      simpa only [hdiv,Nat.mul_zero,Nat.add_zero] using hs
    exact actual_three_two_ten_impossible (t-1) K e (by omega) he hsource
  · have hsource : wordPrefix (columnSum e K) 3 = [3,2,12+2*0] := by
      have hdiv : v/4 = 1 := by omega
      simpa only [hdiv] using hs
    exact actual_three_two_twelve_impossible (t-1) K 0 e
      (by omega) (by decide) he hsource

theorem twelve_ten_low_source
    (v : Nat) (hv : v = 0 ∨ v = 2 ∨ v = 9 ∨ v = 11)
    (s : List Nat) (h : NoOverflow [12,10,v] s 0 0) :
    s = [6,5,v/2] := by
  obtain ⟨A,B,C,x,y,z,hs,hA,hB,hC,hx,hy,hz,hy0,hv0,hy1,hv1,hy2,hv2⟩ :=
    nongrowing_three_view 12 10 v s h
  obtain ⟨hAeq,hxeq,_hAlow⟩ := nongrowing_inverse_unique 12 A 0 0 x
    (by decide) (by decide) (by decide) hA (by decide) hx hy0 hv0
  have hAvalue : A = 6 := by simpa using hAeq
  have hxvalue : x = 0 := by simpa using hxeq
  rcases hAvalue with rfl
  rcases hxvalue with rfl
  change 10 = lowDigit B 0 + lowDigit B y at hv1
  obtain ⟨hBeq,hyeq,_hBlow⟩ := nongrowing_inverse_unique 10 B 0 0 y
    (by decide) (by decide) (by decide) hB (by decide) hy hy1 hv1
  have hBvalue : B = 5 := by simpa using hBeq
  have hyvalue : y = 0 := by simpa using hyeq
  rcases hBvalue with rfl
  rcases hyvalue with rfl
  have hc : C = v/2 := by
    rcases hv with rfl | rfl | rfl | rfl <;>
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2 <;> omega
  simpa only [hc] using hs

theorem actual_twelve_ten_low_impossible
    (t L v : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hv : v = 0 ∨ v = 2 ∨ v = 9 ∨ v = 11)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [12,10,v]) : False := by
  obtain ⟨e,K,he,hKL,_hw,_hcols,_ho,hs⟩ :=
    actual_nongrowing_three t L 12 10 v 6 5 (v/2) d (by omega) hd hp
      (twelve_head_nongrowing 10 v) (twelve_ten_low_source v hv)
  exact actual_six_five_low_impossible (t-1) K (v/2) e (by omega)
    (by omega) he hs

theorem twelve_one_low_source
    (v : Nat) (hv : v = 0 ∨ v = 2 ∨ v = 11)
    (s : List Nat) (h : NoOverflow [12,1,v] s 0 0) :
    s = [6,0,10+v/2] := by
  obtain ⟨A,B,C,x,y,z,hs,hA,hB,hC,hx,hy,hz,hy0,hv0,hy1,hv1,hy2,hv2⟩ :=
    nongrowing_three_view 12 1 v s h
  obtain ⟨hAeq,hxeq,_hAlow⟩ := nongrowing_inverse_unique 12 A 0 0 x
    (by decide) (by decide) (by decide) hA (by decide) hx hy0 hv0
  have hAvalue : A = 6 := by simpa using hAeq
  have hxvalue : x = 0 := by simpa using hxeq
  rcases hAvalue with rfl
  rcases hxvalue with rfl
  change 1 = lowDigit B 0 + lowDigit B y at hv1
  obtain ⟨hBeq,hyeq,_hBlow⟩ := nongrowing_inverse_unique 1 B 0 0 y
    (by decide) (by decide) (by decide) hB (by decide) hy hy1 hv1
  have hBvalue : B = 0 := by simpa using hBeq
  have hyvalue : y = 1 := by simpa using hyeq
  rcases hBvalue with rfl
  rcases hyvalue with rfl
  have hc : C = 10+v/2 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2
    omega
  simpa only [hc] using hs

theorem six_zero_middle_source
    (v : Nat) (hv0 : 10 ≤ v) (hv1 : v ≤ 15)
    (s : List Nat) (h : NoOverflow [6,0,v] s 0 0) :
    s = [3,0,v/2] := by
  obtain ⟨A,B,C,x,y,z,hs,hA,hB,hC,hx,hy,hz,hy0,hv0,hy1,hv1,hy2,hv2⟩ :=
    nongrowing_three_view 6 0 v s h
  obtain ⟨hAeq,hxeq,_hAlow⟩ := nongrowing_inverse_unique 6 A 0 0 x
    (by decide) (by decide) (by decide) hA (by decide) hx hy0 hv0
  have hAvalue : A = 3 := by simpa using hAeq
  have hxvalue : x = 0 := by simpa using hxeq
  rcases hAvalue with rfl
  rcases hxvalue with rfl
  change 0 = lowDigit B 0 + lowDigit B y at hv1
  have hBfront : B = 0 ∧ y = 0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 hv1
    omega
  rcases hBfront with ⟨rfl,rfl⟩
  have hc : C = v/2 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2
    omega
  simpa only [hc] using hs

theorem three_zero_middle_source
    (v : Nat) (hv0 : 5 ≤ v) (hv1 : v ≤ 7)
    (s : List Nat) (h : NoOverflow [3,0,v] s 0 0) :
    s = [1,10,(v-1)/2] := by
  obtain ⟨A,B,C,x,y,z,hs,hA,hB,hC,hx,hy,hz,hy0,hv0,hy1,hv1,hy2,hv2⟩ :=
    nongrowing_three_view 3 0 v s h
  obtain ⟨hAeq,hxeq,_hAlow⟩ := nongrowing_inverse_unique 3 A 0 0 x
    (by decide) (by decide) (by decide) hA (by decide) hx hy0 hv0
  have hAvalue : A = 1 := by simpa using hAeq
  have hxvalue : x = 1 := by simpa using hxeq
  rcases hAvalue with rfl
  rcases hxvalue with rfl
  change 0 = lowDigit B 0 + lowDigit B y at hv1
  have hBfront : B = 10 ∧ y = 0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 hv1
    omega
  rcases hBfront with ⟨rfl,rfl⟩
  have hc : C = (v-1)/2 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2
    omega
  simpa only [hc] using hs

theorem actual_three_zero_middle_impossible
    (t L v : Nat) (d : Nat → Nat) (hL : 4 ≤ L)
    (hv0 : 5 ≤ v) (hv1 : v ≤ 7)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [3,0,v]) : False := by
  obtain ⟨e,K,he,hKL,_hw,_hcols,_ho,hs⟩ :=
    actual_nongrowing_three t L 3 0 v 1 10 ((v-1)/2) d hL hd hp
      (small_second_three_mode 3 0 v (by decide) (by decide) (by decide))
      (three_zero_middle_source v hv0 hv1)
  exact actual_one_ten_small_impossible (t-1) K ((v-1)/2) e
    (by omega) (by omega) he hs

theorem actual_six_zero_middle_impossible
    (t L v : Nat) (d : Nat → Nat) (hL : 4 ≤ L)
    (hv0 : 10 ≤ v) (hv1 : v ≤ 15)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [6,0,v]) : False := by
  obtain ⟨e,K,he,hKL,_hw,_hcols,_ho,hs⟩ :=
    actual_nongrowing_three t L 6 0 v 3 0 (v/2) d hL hd hp
      (small_second_three_mode 6 0 v (by decide) (by decide) (by decide))
      (six_zero_middle_source v hv0 hv1)
  exact actual_three_zero_middle_impossible (t-1) K (v/2) e
    (by omega) (by omega) (by omega) he hs

theorem actual_twelve_one_low_impossible
    (t L v : Nat) (d : Nat → Nat) (hL : 4 ≤ L)
    (hv : v = 0 ∨ v = 2 ∨ v = 11)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [12,1,v]) : False := by
  obtain ⟨e,K,he,hKL,_hw,_hcols,_ho,hs⟩ :=
    actual_nongrowing_three t L 12 1 v 6 0 (10+v/2) d hL hd hp
      (twelve_head_nongrowing 1 v) (twelve_one_low_source v hv)
  exact actual_six_zero_middle_impossible (t-1) K (10+v/2) e
    (by omega) (by omega) (by omega) he hs

theorem three_four_one_three_growing_source
    (b : Nat) (hb : b < 2) (s : List Nat)
    (h : OverflowTail [4,1+2*b] s 12 1 1) :
    ∃ A B, s = [A,B] ∧
      ((A = 1 ∧ (B = 0 ∨ B = 2 ∨ B = 11)) ∨
       (A = 10 ∧ (B = 0 ∨ B = 2 ∨ B = 9 ∨ B = 11))) := by
  obtain ⟨A,B,z,u,n,hs,hA,hB,hz,hu,hn,hy0,hv0,hy1,hv1,hy2⟩ :=
    overflow_two_view 4 (1+2*b) 12 s h
  obtain ⟨hAform,hlow⟩ := growing_source_balance 3 1 1 A z u
    (by decide) (by decide) (by decide) hA hz hu hy0 hv0 hy1
  rw [hlow,hAform] at hv1
  rw [hAform] at hy1
  refine ⟨A,B,hs,?_⟩
  have hzcase : z = 0 ∨ z = 1 := by omega
  have hbcase : b = 0 ∨ b = 1 := by omega
  have hucase : u = 0 ∨ u = 1 := by omega
  have hncase : n = 0 ∨ n = 1 := by omega
  have hmod0 := Nat.mod_add_div B 10
  have hmod1 := Nat.mod_add_div (B+1) 10
  rcases hzcase with hz0 | hz1
  · left
    refine ⟨by omega,?_⟩
    rw [hz0] at hv1 hy1
    rcases hbcase with rfl | rfl <;>
      rcases hucase with rfl | rfl <;>
      rcases hncase with rfl | rfl <;>
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at hv1 hy1 hy2 <;> omega
  · right
    refine ⟨by omega,?_⟩
    rw [hz1] at hv1 hy1
    rcases hbcase with rfl | rfl <;>
      rcases hucase with rfl | rfl <;>
      rcases hncase with rfl | rfl <;>
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at hv1 hy1 hy2 <;> omega

theorem actual_three_four_one_three_impossible
    (t L b : Nat) (d : Nat → Nat) (hL : 6 ≤ L) (hb : b < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [3,4,1+2*b]) : False := by
  obtain ⟨e,K,he,_hw,hcols,ho,hKL⟩ :=
    actual_three_even_growing_predecessor t L 4 (1+2*b) d
      (by omega) (Or.inr rfl) hd hp
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hip := (image_three q K L d (by omega) hcols).trans hp
  obtain ⟨hhead,htail⟩ := growing_prefix_frame 3 [4,1+2*b] q K ha
    (by change 3 ≤ K; omega) ho hip
  change q 0 = 12 at hhead
  change OverflowTail [4,1+2*b] (segment q 1 2) 12 1 1 at htail
  obtain ⟨A,B,hs,hcases⟩ := three_four_one_three_growing_source b hb _ htail
  have h1 := congrArg (fun s : List Nat => s.getD 0 0) hs
  have h2 := congrArg (fun s : List Nat => s.getD 1 0) hs
  change q 1 = A at h1
  change q 2 = B at h2
  have hsource : wordPrefix q 3 = [12,A,B] := by rw [prefix_three,hhead,h1,h2]
  rcases hcases with ⟨rfl,hB⟩ | ⟨rfl,hB⟩
  · exact actual_twelve_one_low_impossible (t-1) K B e (by omega) hB he hsource
  · exact actual_twelve_ten_low_impossible (t-1) K B e (by omega) hB he hsource

#print axioms small_second_three_mode
#print axioms three_even_nongrowing_source
#print axioms actual_three_even_growing_predecessor
#print axioms six_four_ten_source
#print axioms twelve_nine_zero_source
#print axioms actual_six_four_ten_impossible
#print axioms actual_twelve_nine_zero_impossible
#print axioms three_two_ten_growing_source
#print axioms actual_three_two_ten_impossible
#print axioms six_five_low_source
#print axioms actual_six_five_low_impossible
#print axioms twelve_ten_low_source
#print axioms actual_twelve_ten_low_impossible
#print axioms twelve_one_low_source
#print axioms six_zero_middle_source
#print axioms three_zero_middle_source
#print axioms actual_three_zero_middle_impossible
#print axioms actual_six_zero_middle_impossible
#print axioms actual_twelve_one_low_impossible
#print axioms three_four_one_three_growing_source
#print axioms actual_three_four_one_three_impossible

end Actual196TwoFourteenPZeroAOne
