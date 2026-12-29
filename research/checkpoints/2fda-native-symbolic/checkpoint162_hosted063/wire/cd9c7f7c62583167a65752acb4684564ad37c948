import P196.Actual196FourteenEZeroOriginalExclusion

/-!
Exact attributed compatibility extraction for the new fifth-specific F branch.
All mathematics in this file is historical and receives zero new credit.
Only declaration visibility and namespace are changed; original private proof
bodies are retained. Accepted donor modules are restored, never rebuilt.
-/
namespace Actual196FiveFamilyFinalFReuse

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneLowReturnObstruction
open Actual196BSecondNongrowingRootOneLowFourStepMode
open Actual196NineNineSixteenIncomingModes
open Actual196FourteenETinyFifthObstruction
open Actual196FourteenSourceNineReturnSlice (first_three_of_four)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/- Exact attributed copy from cf54f55ccdc45f2504d172ef4596e1b28e4e1b52, declaration nongrowing_four; zero new credit. -/
private theorem nongrowing_four
    (q : Nat → Nat) (K : Nat) (p : List Nat)
    (ha : Admissible K q) (hK : 4 ≤ K)
    (ho : DecimalDigits.carry q K = 0)
    (hp : wordPrefix (nextColumns q K) 4 = p) :
    NoOverflow p (wordPrefix q 4) 0 0 := by
  have h := actual_noOverflow q K 0 4 ha (by omega) ho
  simp only [Nat.sub_zero] at h
  rw [ho] at h
  change NoOverflow (wordPrefix (nextColumns q K) 4) (wordPrefix q 4) 0 0 at h
  rw [hp] at h
  exact h

/- Exact attributed copy from cf54f55ccdc45f2504d172ef4596e1b28e4e1b52, declaration actual_four_impossible; zero new credit. -/
private theorem actual_four_impossible
    (p : List Nat) (hdead : ∀ s, LongCompatible p s → False)
    (t L : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = p) : False := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  have hmax : nextWidth (columnSum e K) K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 4 ≤ K := by omega
  have h := actual_longCompatible (columnSum e K) K 4
    (canonical_admissible _ _ _ he) (by decide) hK
  rw [image_four (columnSum e K) K L d (by omega) hcols,hp] at h
  exact hdead _ h

/- Exact attributed copy from cf54f55ccdc45f2504d172ef4596e1b28e4e1b52, declaration four_forward_nongrowing; zero new credit. -/
private theorem four_forward_nongrowing
    (v a b c : Nat) (hv1 : 1 ≤ v) (hv9 : v ≤ 9)
    (hdead : ∀ s, OverflowTail [a,b,c] s (v+9) 1 1 → False)
    (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 4 ≤ K)
    (hp : wordPrefix (nextColumns q K) 4 = [v,a,b,c]) :
    DecimalDigits.carry q K = 0 := by
  by_cases ho : DecimalDigits.carry q K = 0
  · exact ho
  · have hc := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K = 1 := by omega
    have htail := actual_overflowTail q K 1 3 ha (by decide) (by omega) ho1
    have hidx : K-1+1 = K := by omega
    rw [Nat.sub_self,hidx,ho1] at htail
    change OverflowTail (segment (nextColumns q K) 1 3) (segment q 1 3)
      (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
    have hhead := congrArg (fun w : List Nat => w.headD 0) hp
    change nextColumns q K 0 = v at hhead
    have hemit := folded_emission_overflow q K 0 ha.1 ho1
    have houter : v = 1 + SevenColumn.lowDigit (q 0) 0 := by
      rw [← hhead]
      simpa only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false,ho1,
        DecimalDigits.carry,SevenColumn.lowDigit,Nat.add_comm] using hemit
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
    exact False.elim (hdead _ htail)

/- Exact attributed copy from cf54f55ccdc45f2504d172ef4596e1b28e4e1b52, declaration eighteen_zero_ports; zero new credit. -/
private theorem eighteen_zero_ports (a z : Nat)
    (_ha : a < 19) (hz : z < 2)
    (hy : SevenColumn.carry a z = 0)
    (hv : 18 = lowDigit a 0 + lowDigit a z) :
    a = 9 ∧ z = 0 ∧ SevenColumn.carry a 0 = 0 := by
  refine ⟨?_,?_,?_⟩ <;>
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at * <;> omega

/- Exact attributed copy from cf54f55ccdc45f2504d172ef4596e1b28e4e1b52, declaration small_zero_zero_source_bound; zero new credit. -/
private theorem small_zero_zero_source_bound (v a z : Nat)
    (hsmall : v ≤ 13)
    (hy : SevenColumn.carry a z = 0)
    (hv : v = lowDigit a 0 + lowDigit a z) : a ≤ 6 := by
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy hv
  omega

/- Exact attributed copy from cf54f55ccdc45f2504d172ef4596e1b28e4e1b52, declaration two_four_eighteen_growing_impossible; zero new credit. -/
private theorem two_four_eighteen_growing_impossible
    (p s : List Nat) (h : OverflowTail (4 :: 18 :: p) s 11 1 1) : False := by
  obtain ⟨a1,z1,_s1,_hs1,ha1,hz1,hy1,hv1,tail1⟩ := overflow_uncons h
  obtain ⟨r1,hr1,hrev1⟩ := tail1.outer_carry
  obtain ⟨heq1,hlow1⟩ := growing_source_balance 2 2 1 a1 z1 r1
    (by decide) (by decide) (by decide) ha1 hz1 hr1 hy1 hv1 hrev1
  rw [hlow1,heq1] at tail1
  obtain ⟨a2,z2,_s2,_hs2,_ha2,hz2,hy2,hv2,_tail2⟩ := overflow_uncons tail1
  have hbound := (growing_output_bounds 2 z1 18 a2 z2 hz1 hz2 hy2 hv2).2
  omega

/- Exact attributed copy from cf54f55ccdc45f2504d172ef4596e1b28e4e1b52, declaration one_two_nine_small_impossible; zero new credit. -/
private theorem one_two_nine_small_impossible
    (v : Nat) (hvsmall : v ≤ 6) (s : List Nat)
    (h : LongCompatible [1,2,9,v] s) : False := by
  cases h with
  | noOverflow hpositive hno =>
      cases hno with
      | cons _ha _hz hy hv _tail =>
          simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy hv
          omega
  | overflow _hpositive ha hv tail0 =>
      obtain ⟨z,hz,hy⟩ := tail0.outer_carry
      obtain ⟨_hbound,heq⟩ := overflowFirst_eq ha hz hy hv
      rw [← heq] at tail0
      change OverflowTail [2,9,v] _ 10 1 1 at tail0
      obtain ⟨a1,z1,_s1,_hs1,ha1,hz1,hy1,hv1,tail1⟩ := overflow_uncons tail0
      obtain ⟨r1,hr1,hrev1⟩ := tail1.outer_carry
      obtain ⟨heq1,hlow1⟩ := growing_source_balance 1 1 1 a1 z1 r1
        (by decide) (by decide) (by decide) ha1 hz1 hr1 hy1 hv1 hrev1
      rw [hlow1,heq1] at tail1
      obtain ⟨a2,z2,_s2,_hs2,ha2,hz2,hy2,hv2,tail2⟩ := overflow_uncons tail1
      obtain ⟨r2,hr2,hrev2⟩ := tail2.outer_carry
      obtain ⟨heq2,hlow2⟩ := growing_source_balance 1 8 z1 a2 z2 r2
        (by decide) (by decide) hz1 ha2 hz2 hr2 hy2 hv2 hrev2
      rw [hlow2,heq2] at tail2
      obtain ⟨a3,z3,_s3,_hs3,_ha3,hz3,hy3,hv3,_tail3⟩ := overflow_uncons tail2
      have hbound := (growing_output_bounds 8 z2 v a3 z3 hz2 hz3 hy3 hv3).1
      omega

/- Exact attributed copy from cf54f55ccdc45f2504d172ef4596e1b28e4e1b52, declaration two_four_eighteen_small_nongrowing_source; zero new credit. -/
private theorem two_four_eighteen_small_nongrowing_source
    (v : Nat) (hvsmall : v ≤ 13) (s : List Nat)
    (h : NoOverflow [2,4,18,v] s 0 0) :
    ∃ a, s = [1,2,9,a] ∧ a ≤ 6 := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 2 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have heq0' : a0 = 1 := by simpa using heq0
  have hport0' : z0 = 0 := by simpa using hport0
  rw [hlow0,hport0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 4 a1 0 0 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have heq1' : a1 = 2 := by simpa using heq1
  have hport1' : z1 = 0 := by simpa using hport1
  rw [hlow1,hport1'] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := eighteen_zero_ports a2 z2 ha2 hz2 hy2 hv2
  rw [hlow2,hport2] at tail2
  obtain ⟨a3,z3,_s4,hs3,_ha3,_hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  have hbound := small_zero_zero_source_bound v a3 z3 hvsmall hy3 hv3
  cases tail3
  refine ⟨a3,?_,hbound⟩
  rw [hs0,hs1,hs2,hs3,heq0',heq1',heq2]

/- Exact attributed copy from cf54f55ccdc45f2504d172ef4596e1b28e4e1b52, declaration actual_two_four_eighteen_small_transport; zero new credit. -/
private theorem actual_two_four_eighteen_small_transport
    (t L v : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hL : 5 ≤ L) (hv : v ≤ 13)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [2,4,18,v]) :
    ∃ e K a, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧ a ≤ 6 ∧
      wordPrefix (columnSum e K) 4 = [1,2,9,a] := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hw : nextWidth q K = L := hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 4 ≤ K := by omega
  have hip := (image_four q K L d (by omega) hcols).trans hp
  have ho := four_forward_nongrowing 2 4 18 v (by decide) (by decide)
    (fun s h => two_four_eighteen_growing_impossible [v] s h) q K ha hK hip
  have hKeq : K = L := by simpa [nextWidth,ho] using hw
  have hno := nongrowing_four q K [2,4,18,v] ha hK ho hip
  obtain ⟨a,hshape,hbound⟩ := two_four_eighteen_small_nongrowing_source v hv _ hno
  exact ⟨e,K,a,he,hKeq,hwidth,hcols,ho,hbound,hshape⟩

/- Exact attributed copy from cf54f55ccdc45f2504d172ef4596e1b28e4e1b52, declaration actual_two_four_eighteen_small_impossible; zero new credit. -/
private theorem actual_two_four_eighteen_small_impossible
    (t L v : Nat) (d : Nat → Nat)
    (ht : 2 ≤ t) (hL : 5 ≤ L) (hv : v ≤ 13)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [2,4,18,v]) : False := by
  obtain ⟨e,K,a,he,hKeq,_hwidth,_hcols,_ho,hbound,hshape⟩ :=
    actual_two_four_eighteen_small_transport t L v d (by omega) hL hv hd hp
  exact actual_four_impossible [1,2,9,a] (one_two_nine_small_impossible a hbound)
    (t-1) K e (by omega) (by omega) he hshape

/- Exact attributed copy from cf54f55ccdc45f2504d172ef4596e1b28e4e1b52, declaration nine_nine_large_growing_impossible; zero new credit. -/
private theorem nine_nine_large_growing_impossible
    (v : Nat) (hvlarge : 11 ≤ v) (s : List Nat)
    (h : OverflowTail [9,v] s 18 1 1) : False := by
  obtain ⟨a,z,_s1,_hs1,ha,hz,hy,hv,tail⟩ := overflow_uncons h
  obtain ⟨b,w,_s2,_hs2,_hb,hw,hy2,hv2,_tail2⟩ := overflow_uncons tail
  obtain ⟨heq,hlow⟩ := growing_zero_balance 9 1 a z w
    (by decide) ha hz hw hy hv hy2
  rw [hlow,heq] at hv2
  rw [heq] at hy2
  have hbound := growing_output_bounds 0 z v b w hz hw hy2 hv2
  omega

/- Exact attributed copy from cf54f55ccdc45f2504d172ef4596e1b28e4e1b52, declaration forward_nine_nine_large_nongrowing; zero new credit. -/
theorem forward_nine_nine_large_nongrowing
    (q : Nat → Nat) (K v : Nat)
    (ha : Admissible K q) (hK : 3 ≤ K) (hv : 11 ≤ v)
    (hp : wordPrefix (nextColumns q K) 3 = [9,9,v]) :
    DecimalDigits.carry q K = 0 := by
  exact short_forward_nongrowing 9 [9,v] (by decide) (by decide)
    (nine_nine_large_growing_impossible v hv) q K ha (by change 3 ≤ K; omega) hp

/- Exact attributed copy from cf54f55ccdc45f2504d172ef4596e1b28e4e1b52, declaration four_nine_sixteen_growing_impossible; zero new credit. -/
private theorem four_nine_sixteen_growing_impossible
    (u : Nat) (s : List Nat)
    (h : OverflowTail [9,16,u] s 13 1 1) : False := by
  obtain ⟨a,z,_s1,_hs1,ha,hz,hy,hv,tail⟩ := overflow_uncons h
  obtain ⟨r,hr,hreverse⟩ := tail.outer_carry
  obtain ⟨heq,hlow⟩ := growing_source_balance 4 5 1 a z r
    (by decide) (by decide) (by decide) ha hz hr hy hv hreverse
  rw [hlow,heq] at tail
  obtain ⟨b,w,_s2,_hs2,_hb,hw,hy2,hv2,_tail2⟩ := overflow_uncons tail
  have hbound := (growing_output_bounds 5 z 16 b w hz hw hy2 hv2).2
  omega

/- Exact attributed copy from cf54f55ccdc45f2504d172ef4596e1b28e4e1b52, declaration four_nine_sixteen_nongrowing_source; zero new credit. -/
private theorem four_nine_sixteen_nongrowing_source
    (u : Nat) (s : List Nat)
    (h : NoOverflow [4,9,16,u] s 0 0) :
    ∃ v, s = [2,4,18,v] ∧ v ≤ 9 := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 4 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 2 := by simpa using heq0
  have hz0' : z0 = 0 := by simpa using hport0
  rw [hlow0,hz0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨h1,hz1',hlow1⟩ := nine_zero_ports a1 z1 ha1 hz1 hy1 hv1
  rw [hlow1,hz1'] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 16 a2 0 1 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 18 := by simpa using heq2
  have hz2' : z2 = 0 := by simpa using hport2
  rw [hlow2,hz2'] at tail2
  obtain ⟨a3,z3,_s4,hs3,_ha3,_hz3,hy3,_hv3,tail3⟩ := nongrowing_uncons tail2
  have hvbound : a3 ≤ 9 := by
    simp only [SevenColumn.carry] at hy3
    omega
  cases tail3
  refine ⟨a3,?_,hvbound⟩
  rw [hs0,hs1,hs2,hs3,h0,h1,h2]

/- Exact attributed copy from cf54f55ccdc45f2504d172ef4596e1b28e4e1b52, declaration actual_four_nine_sixteen_impossible; zero new credit. -/
theorem actual_four_nine_sixteen_impossible
    (t L u : Nat) (d : Nat → Nat)
    (ht : 3 ≤ t) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [4,9,16,u]) : False := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 4 ≤ K := by omega
  have hip := (image_four q K L d (by omega) hcols).trans hp
  have ho := short_forward_nongrowing 4 [9,16,u] (by decide) (by decide)
    (four_nine_sixteen_growing_impossible u) q K ha (by change 4 ≤ K; omega) hip
  have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_prefix q K 4 [4,9,16,u] ha hK ho hip
  obtain ⟨v,hsource,hv⟩ := four_nine_sixteen_nongrowing_source u _ hno
  exact actual_two_four_eighteen_small_impossible (t-1) K v e
    (by omega) (by omega) (by omega) he hsource

/- Exact attributed copy from cf54f55ccdc45f2504d172ef4596e1b28e4e1b52, declaration actual_width_seven_time; zero new credit. -/
theorem actual_width_seven_time
    (t L : Nat) (d : Nat → Nat)
    (hL : 7 ≤ L) (hd : Canonical (orbit 196 t) d L) : 4 ≤ t := by
  obtain ⟨e,W,he,_hl,hu⟩ := DecimalWidthGrowth.numeric196_width_bounds t
  have hW : L = W :=
    (DecimalQuantitativeMass.decimalLength_of_canonical _ _ _ hd).symm.trans
      (DecimalQuantitativeMass.decimalLength_of_canonical _ _ _ he)
  rw [← hW] at hu
  omega

/- Exact attributed copy from 434935492d068ad06b9949ee427e9262b16e274f, declaration two_twelve_five_growing_impossible; zero new credit. -/
private theorem two_twelve_five_growing_impossible
    (s : List Nat) (h : OverflowTail [12,5] s 11 1 1) : False := by
  obtain ⟨a,z,_r,_hs,_ha,hz,_hy,hv,_tail⟩ := overflow_uncons h
  have hm := Nat.mod_lt (a+1) (by decide : 0 < 10)
  simp only [SevenColumn.lowDigit] at hv
  omega

/- Exact attributed copy from 434935492d068ad06b9949ee427e9262b16e274f, declaration five_four_eleven_large_growing_impossible; zero new credit. -/
private theorem five_four_eleven_large_growing_impossible
    (u : Nat) (hu : 12 ≤ u)
    (s : List Nat) (h : OverflowTail [4,11,u] s 14 1 1) : False := by
  obtain ⟨a,z,_r1,_hs1,ha,hz,hy,hv,tail⟩ := overflow_uncons h
  obtain ⟨_hpone,hzzero,ha9,hlow⟩ := growing_minus_one_balance
    5 1 a z (by decide) (by decide) ha hz hy hv
  rw [hlow,ha9,hzzero] at tail
  obtain ⟨b,w,_r2,_hs2,hb,hw,hy2,hv2,tail2⟩ := overflow_uncons tail
  obtain ⟨d,n,_r3,_hs3,_hd,hn,hy3,hv3,_tail3⟩ := overflow_uncons tail2
  have hsplit := Nat.mod_add_div (b+1) 10
  have hm := Nat.mod_lt (d+(b+1)/10) (by decide : 0 < 10)
  simp only [SevenColumn.carry] at hy2 hy3
  simp only [SevenColumn.lowDigit,SevenColumn.carry] at hv2 hv3
  omega

/- Exact attributed copy from 434935492d068ad06b9949ee427e9262b16e274f, declaration two_twelve_five_nongrowing_source; zero new credit. -/
private theorem two_twelve_five_nongrowing_source
    (s : List Nat) (h : NoOverflow [2,12,5] s 0 0) :
    s = [1,6,2] := by
  obtain ⟨a0,z0,_r0,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hzport0,hlow0⟩ := nongrowing_inverse_unique 2 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 1 := by simpa using heq0
  have hport0 : z0 = 0 := by simpa using hzport0
  rw [hlow0,hport0] at tail0
  obtain ⟨a1,z1,_r1,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hzport1,hlow1⟩ := nongrowing_inverse_unique 12 a1 0 0 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 6 := by simpa using heq1
  have hport1 : z1 = 0 := by simpa using hzport1
  rw [hlow1,hport1] at tail1
  obtain ⟨a2,z2,_r2,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hzport2,hlow2⟩ := nongrowing_inverse_unique 5 a2 0 0 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 2 := by simpa using heq2
  have hport2 : z2 = 1 := by simpa using hzport2
  rw [hlow2,hport2] at tail2
  cases tail2
  rw [hs0,hs1,hs2,h0,h1,h2]

/- Exact attributed copy from 434935492d068ad06b9949ee427e9262b16e274f, declaration five_four_eleven_nongrowing_source; zero new credit. -/
theorem five_four_eleven_nongrowing_source
    (s : List Nat) (h : NoOverflow [5,4,11] s 0 0) :
    s = [2,12,5] := by
  obtain ⟨a0,z0,_r0,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hzport0,hlow0⟩ := nongrowing_inverse_unique 5 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 2 := by simpa using heq0
  have hport0 : z0 = 1 := by simpa using hzport0
  rw [hlow0,hport0] at tail0
  obtain ⟨a1,z1,_r1,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hzport1,hlow1⟩ := nongrowing_inverse_unique 4 a1 0 1 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 12 := by simpa using heq1
  have hport1 : z1 = 0 := by simpa using hzport1
  rw [hlow1,hport1] at tail1
  obtain ⟨a2,z2,_r2,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hzport2,hlow2⟩ := nongrowing_inverse_unique 11 a2 1 0 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 5 := by simpa using heq2
  have hport2 : z2 = 0 := by simpa using hzport2
  rw [hlow2,hport2] at tail2
  cases tail2
  rw [hs0,hs1,hs2,h0,h1,h2]

/- Exact attributed copy from 434935492d068ad06b9949ee427e9262b16e274f, declaration actual_two_twelve_five_impossible; zero new credit. -/
theorem actual_two_twelve_five_impossible
    (t L : Nat) (d : Nat → Nat)
    (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [2,12,5]) : False := by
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
  have ho := short_forward_nongrowing 2 [12,5] (by decide) (by decide)
    two_twelve_five_growing_impossible q K ha (by change 3 ≤ K; omega) hip
  have hKL : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_prefix q K 3 [2,12,5] ha hK ho hip
  have hsource := two_twelve_five_nongrowing_source _ hno
  exact Actual196TwoFourteenPZeroAOne.actual_one_six_two_impossible
    (t-1) K e (by omega) he hsource

/- Exact attributed copy from 434935492d068ad06b9949ee427e9262b16e274f, declaration actual_five_four_eleven_large_impossible; zero new credit. -/
theorem actual_five_four_eleven_large_impossible
    (t L u : Nat) (d : Nat → Nat)
    (hL : 5 ≤ L) (hu : 12 ≤ u)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [5,4,11,u]) : False := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 4 ≤ K := by omega
  have hip := (image_four q K L d (by omega) hcols).trans hp
  have ho := short_forward_nongrowing 5 [4,11,u] (by decide) (by decide)
    (five_four_eleven_large_growing_impossible u hu) q K ha
    (by change 4 ≤ K; omega) hip
  have hKL : K = L := by simpa [nextWidth,ho] using hwidth
  have hshort := first_three_of_four (nextColumns q K) 5 4 11 u hip
  have hno := nongrowing_prefix q K 3 [5,4,11] ha (by omega) ho hshort
  have hsource := five_four_eleven_nongrowing_source _ hno
  exact actual_two_twelve_five_impossible (t-1) K e (by omega) he hsource

end Actual196FiveFamilyFinalFReuse

#print axioms Actual196FiveFamilyFinalFReuse.forward_nine_nine_large_nongrowing
#print axioms Actual196FiveFamilyFinalFReuse.actual_four_nine_sixteen_impossible
#print axioms Actual196FiveFamilyFinalFReuse.actual_width_seven_time
#print axioms Actual196FiveFamilyFinalFReuse.five_four_eleven_nongrowing_source
#print axioms Actual196FiveFamilyFinalFReuse.actual_two_twelve_five_impossible
#print axioms Actual196FiveFamilyFinalFReuse.actual_five_four_eleven_large_impossible
