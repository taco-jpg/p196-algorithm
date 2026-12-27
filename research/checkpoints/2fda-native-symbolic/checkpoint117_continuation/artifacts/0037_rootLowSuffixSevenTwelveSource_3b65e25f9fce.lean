import P196.Actual196BSecondNongrowingRootOneLowSuffixTwelve

/-!
Retaining the fifth coefficient rules out [3,9,12,5,16] and then
the actual family [7,9,4,12,13+5*c], c<=1.
Both original incoming modes are excluded using their genuine carry ports.
-/
namespace Actual196BSecondNongrowingRootOneLowSuffixSevenTwelve

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowReturnObstruction
open Actual196BSecondNongrowingRootOneLowFifthDoubleZeroExclusion
open Actual196BSecondNongrowingRootOneLowSixthTwelve
open Actual196BSecondNongrowingRootOneLowSeventhFifteenExclusion
open Actual196BSecondNongrowingRootOneLowSuffixTwelve

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/- Attributed unchanged private five-column utilities from LowSuffixTwelve. -/
private theorem nongrowing_uncons
    {v x y : Nat} {p s : List Nat}
    (h : NoOverflow (v :: p) s x y) :
    ∃ a z r, s = a :: r ∧ a < 19 ∧ z < 2 ∧
      SevenColumn.carry a z = y ∧
      v = lowDigit a x + lowDigit a z ∧
      NoOverflow p r (SevenColumn.carry a x) z := by
  cases h with
  | cons ha hz hy hv tail => exact ⟨_,_,_,rfl,ha,hz,hy,hv,tail⟩

private theorem overflow_uncons
    {v prev x y : Nat} {p s : List Nat}
    (h : OverflowTail (v :: p) s prev x y) :
    ∃ a z r, s = a :: r ∧ a < 19 ∧ z < 2 ∧
      SevenColumn.carry prev z = y ∧
      v = lowDigit a x + lowDigit prev z ∧
      OverflowTail p r a (SevenColumn.carry a x) z := by
  cases h with
  | cons ha hz hy hv tail => exact ⟨_,_,_,rfl,ha,hz,hy,hv,tail⟩

private theorem nine_zero_one_sources (a z : Nat)
    (ha : a < 19) (hz : z < 2)
    (hy : SevenColumn.carry a z = 1)
    (hv : 9 = lowDigit a 0 + lowDigit a z) :
    (a = 9 ∧ z = 1 ∧ SevenColumn.carry a 0 = 0) ∨
    (a = 14 ∧ z = 1 ∧ SevenColumn.carry a 0 = 1) := by
  by_cases hsmall : a < 10
  · left
    refine ⟨?_,?_,?_⟩ <;>
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at * <;> omega
  · right
    refine ⟨?_,?_,?_⟩ <;>
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at * <;> omega

private theorem prefix_five (q : Nat → Nat) :
    wordPrefix q 5 = [q 0,q 1,q 2,q 3,q 4] := by
  rw [wordPrefix_eq_range_map]
  rfl

private theorem image_five
    (q : Nat → Nat) (K L : Nat) (d : Nat → Nat)
    (hL : 5 ≤ L)
    (hcols : ∀ i, i < L → nextColumns q K i = columnSum d L i) :
    wordPrefix (nextColumns q K) 5 = wordPrefix (columnSum d L) 5 := by
  rw [prefix_five,prefix_five,hcols 0 (by omega),hcols 1 (by omega),
    hcols 2 (by omega),hcols 3 (by omega),hcols 4 (by omega)]

private theorem nongrowing_five
    (q : Nat → Nat) (K : Nat) (p : List Nat)
    (ha : Admissible K q) (hK : 5 ≤ K)
    (ho : DecimalDigits.carry q K = 0)
    (hp : wordPrefix (nextColumns q K) 5 = p) :
    NoOverflow p (wordPrefix q 5) 0 0 := by
  have h := actual_noOverflow q K 0 5 ha (by omega) ho
  simp only [Nat.sub_zero] at h
  rw [ho] at h
  change NoOverflow (wordPrefix (nextColumns q K) 5) (wordPrefix q 5) 0 0 at h
  rw [hp] at h
  exact h

private theorem asymmetric_five_width
    (q : Nat → Nat) (L a b c d e : Nat)
    (ha : Admissible L q) (hL : 5 ≤ L) (hne : a ≠ e)
    (hp : wordPrefix q 5 = [a,b,c,d,e]) : 6 ≤ L := by
  by_cases heq : L = 5
  · have hsym := ha.2.2.2.1 0 ha.1
    rw [heq] at hsym
    change q 0 = q 4 at hsym
    have h0 := congrArg (fun w : List Nat => w.headD 0) hp
    have h4 := congrArg (fun w : List Nat => w.getD 4 0) hp
    change q 0 = a at h0
    change q 4 = e at h4
    omega
  · omega

private theorem five_forward_nongrowing
    (v a b c d start x : Nat)
    (hfirst : overflowFirst v = start) (hport : SevenColumn.carry start 0 = x)
    (hdead : ∀ s, OverflowTail [a,b,c,d] s start x 1 → False)
    (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 5 ≤ K)
    (hp : wordPrefix (nextColumns q K) 5 = [v,a,b,c,d]) :
    DecimalDigits.carry q K = 0 := by
  by_cases ho : DecimalDigits.carry q K = 0
  · exact ho
  · have hc := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K = 1 := by omega
    have htail := actual_overflowTail q K 1 4 ha (by decide) (by omega) ho1
    have hidx : K-1+1 = K := by omega
    rw [Nat.sub_self,hidx,ho1] at htail
    change OverflowTail (segment (nextColumns q K) 1 4) (segment q 1 4)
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
    have hzero : q 0 = start := by
      rw [hfirst] at heq
      exact heq.symm
    have hrest := congrArg List.tail hp
    change segment (nextColumns q K) 1 4 = [a,b,c,d] at hrest
    rw [hrest,hzero,hport] at htail
    exact False.elim (hdead _ htail)

private theorem nine_zero_tail_source (v a z r : Nat)
    (hv10 : 10 ≤ v) (hv18 : v ≤ 18)
    (ha : a < 19) (hz : z < 2) (hr : r < 2)
    (hy : SevenColumn.carry 9 z = 0)
    (hv : v = lowDigit a 1 + lowDigit 9 z)
    (hreverse : SevenColumn.carry a r = z) :
    a = v-10 ∧ z = 0 ∧ SevenColumn.carry a 1 = 0 := by
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at *
  refine ⟨?_,?_,?_⟩ <;> omega

theorem three_nine_twelve_five_sixteen_growing_sources
    (s : List Nat) (h : OverflowTail [9,12,5,16] s 12 1 1) :
    ∃ b, b ≤ 1 ∧ s = [6+9*b,15,9,6] := by
  obtain ⟨a1,z1,_s1,hs1,ha1,hz1,hy1,hv1,tail1⟩ := overflow_uncons h
  obtain ⟨r1,hr1,hrev1⟩ := tail1.outer_carry
  obtain ⟨heq1,hlow1⟩ := growing_source_balance 3 6 1 a1 z1 r1
    (by decide) (by decide) (by decide) ha1 hz1 hr1 hy1 hv1 hrev1
  rw [hlow1,heq1] at tail1
  obtain ⟨a2,z2,_s2,hs2,ha2,hz2,hy2,hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨r2,hr2,hrev2⟩ := tail2.outer_carry
  obtain ⟨heq2,hlow2⟩ := growing_source_balance 6 6 z1 a2 z2 r2
    (by decide) (by decide) hz1 ha2 hz2 hr2 hy2 hv2 hrev2
  rw [hlow2,heq2] at tail2
  obtain ⟨a3,z3,_s3,hs3,ha3,hz3,hy3,hv3,tail3⟩ := overflow_uncons tail2
  obtain ⟨hp2,hport3,heq3,hlow3⟩ := growing_minus_one_balance 6 z2 a3 z3
    (by decide) hz2 ha3 hz3 hy3 hv3
  rw [hlow3,heq3,hport3] at tail3
  obtain ⟨a4,z4,_s4,hs4,ha4,hz4,hy4,hv4,tail4⟩ := overflow_uncons tail3
  obtain ⟨r4,hr4,hrev4⟩ := tail4.outer_carry
  obtain ⟨heq4,_hport4,_hlow4⟩ := nine_zero_tail_source 16 a4 z4 r4
    (by decide) (by decide) ha4 hz4 hr4 hy4 hv4 hrev4
  cases tail4
  refine ⟨z1,by omega,?_⟩
  rw [hs1,hs2,hs3,hs4,heq1,heq2,hp2,heq3,heq4]

theorem three_nine_twelve_five_sixteen_forward_shape
    (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 5 ≤ K)
    (ho : DecimalDigits.carry q K = 1)
    (hp : wordPrefix (nextColumns q K) 5 = [3,9,12,5,16]) :
    ∃ b, b ≤ 1 ∧ wordPrefix q 5 = [12,6+9*b,15,9,6] := by
  have htail := actual_overflowTail q K 1 4 ha (by decide) (by omega) ho
  have hidx : K-1+1 = K := by omega
  rw [Nat.sub_self,hidx,ho] at htail
  change OverflowTail (segment (nextColumns q K) 1 4) (segment q 1 4)
    (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
  have hhead := congrArg (fun w : List Nat => w.headD 0) hp
  change nextColumns q K 0 = 3 at hhead
  have hemit := folded_emission_overflow q K 0 ha.1 ho
  have houter : 3 = 1 + SevenColumn.lowDigit (q 0) 0 := by
    rw [← hhead]
    simpa only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false,ho,
      DecimalDigits.carry,SevenColumn.lowDigit,Nat.add_comm] using hemit
  have hq0 : q 0 < 19 := by
    have hh := ha.2.2.1 0 ha.1
    omega
  obtain ⟨z,hz,hy⟩ := htail.outer_carry
  obtain ⟨_hv,heq⟩ := overflowFirst_eq hq0 hz hy houter
  have hzero : q 0 = 12 := by
    change 12 = q 0 at heq
    exact heq.symm
  have hrest := congrArg List.tail hp
  change segment (nextColumns q K) 1 4 = [9,12,5,16] at hrest
  rw [hrest,hzero] at htail
  obtain ⟨b,hb,hsource⟩ := three_nine_twelve_five_sixteen_growing_sources _ htail
  refine ⟨b,hb,?_⟩
  change q 0 :: segment q 1 4 = [12,6+9*b,15,9,6]
  rw [hzero,hsource]

/-- The fifth coefficient closes the formerly surviving four-column branch. -/
theorem actual_three_nine_twelve_five_sixteen_impossible
    (t L : Nat) (d : Nat → Nat)
    (ht : 9 ≤ t) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [3,9,12,5,16]) : False := by
  have hL6 := asymmetric_five_width (columnSum d L) L 3 9 12 5 16
    (canonical_admissible _ _ _ hd) hL (by decide) hp
  have hp4 := congrArg (fun w : List Nat => w.take 4) hp
  change wordPrefix (columnSum d L) 4 = [3,9,12,5] at hp4
  obtain ⟨e,K,he,hwidth,hcols,ho⟩ :=
    actual_three_nine_twelve_five_growing_predecessor t L d
      (by omega) (by omega) hd hp4
  have hKeq : K+1 = L := by simpa [nextWidth,ho] using hwidth
  have hip := (image_five (columnSum e K) K L d hL hcols).trans hp
  obtain ⟨b,hb,hsource⟩ := three_nine_twelve_five_sixteen_forward_shape
    (columnSum e K) K (canonical_admissible _ _ _ he) (by omega) ho hip
  have hsource4 := congrArg (fun w : List Nat => w.take 4) hsource
  change wordPrefix (columnSum e K) 4 = [12,6+9*b,15,9] at hsource4
  have hb0 := actual_twelve_six_or_fifteen_port_zero (t-1) K b e
    (by omega) (by omega) hb he hsource4
  have hfixed : wordPrefix (columnSum e K) 5 = [12,6,15,9,6] := by
    simpa [hb0] using hsource
  exact actual_twelve_six_fifteen_nine_six_impossible
    (t-1) K e (by omega) (by omega) he hfixed

private theorem high_suffix_growing_impossible
    (c : Nat) (s : List Nat)
    (h : OverflowTail [9,4,12,13+5*c] s 16 1 1) : False := by
  obtain ⟨a1,z1,_s1,_hs1,ha1,hz1,hy1,hv1,tail1⟩ := overflow_uncons h
  obtain ⟨r1,hr1,hrev1⟩ := tail1.outer_carry
  obtain ⟨heq1,hlow1⟩ := growing_source_balance 7 2 1 a1 z1 r1
    (by decide) (by decide) (by decide) ha1 hz1 hr1 hy1 hv1 hrev1
  rw [hlow1,heq1] at tail1
  obtain ⟨a2,z2,_s2,_hs2,ha2,hz2,hy2,hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨r2,hr2,hrev2⟩ := tail2.outer_carry
  obtain ⟨heq2,hlow2⟩ := growing_source_balance 2 2 z1 a2 z2 r2
    (by decide) (by decide) hz1 ha2 hz2 hr2 hy2 hv2 hrev2
  rw [hlow2,heq2] at tail2
  obtain ⟨a3,z3,_s3,_hs3,ha3,hz3,hy3,hv3,tail3⟩ := overflow_uncons tail2
  obtain ⟨_hp2,hport3,heq3,hlow3⟩ := growing_plus_ten_balance 2 z2 a3 z3
    hz2 ha3 hz3 hy3 hv3
  rw [hlow3,heq3,hport3] at tail3
  obtain ⟨_a4,_z4,_s4,_hs4,_ha4,hz4,hy4,hv4,_tail4⟩ := overflow_uncons tail3
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy4 hv4
  omega

/-- A high fifth output excludes every growing source of this prefix. -/
theorem seven_nine_four_twelve_high_suffix_forward_nongrowing
    (c : Nat) (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 5 ≤ K)
    (hp : wordPrefix (nextColumns q K) 5 = [7,9,4,12,13+5*c]) :
    DecimalDigits.carry q K = 0 := by
  exact five_forward_nongrowing 7 9 4 12 (13+5*c) 16 1
    (by decide) (by decide) (high_suffix_growing_impossible c) q K ha hK hp

private theorem thirteen_eighteen_zero_one_ports (c a z : Nat)
    (hc : c ≤ 1) (ha : a < 19) (hz : z < 2)
    (hy : SevenColumn.carry a z = 1)
    (hv : 13+5*c = lowDigit a 0 + lowDigit a z) :
    c = 0 ∧ a = 16 ∧ z = 1 ∧ SevenColumn.carry a 0 = 1 := by
  have hc' : c = 0 ∨ c = 1 := by omega
  rcases hc' with rfl | rfl
  all_goals
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at *
    refine ⟨?_,?_,?_,?_⟩ <;> omega

theorem seven_nine_four_twelve_high_suffix_nongrowing_sources
    (c : Nat) (s : List Nat) (hc : c ≤ 1)
    (h : NoOverflow [7,9,4,12,13+5*c] s 0 0) :
    (c = 0 ∧ s = [3,9,12,5,16]) ∨ (∃ a, s = [3,14,11,15,a]) := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 7 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have heq0' : a0 = 3 := by simpa using heq0
  have hport0' : z0 = 1 := by simpa using hport0
  rw [hlow0,hport0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  rcases nine_zero_one_sources a1 z1 ha1 hz1 hy1 hv1 with
    ⟨heq1,hport1,hlow1⟩ | ⟨heq1,hport1,hlow1⟩
  · rw [hlow1,hport1] at tail1
    obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
    obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 4 a2 0 1 z2
      (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
    have heq2' : a2 = 12 := by simpa using heq2
    have hport2' : z2 = 0 := by simpa using hport2
    rw [hlow2,hport2'] at tail2
    obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
    obtain ⟨heq3,hport3,hlow3⟩ := nongrowing_inverse_unique 12 a3 1 0 z3
      (by decide) (by decide) (by decide) ha3 (by decide) hz3 hy3 hv3
    have heq3' : a3 = 5 := by simpa using heq3
    have hport3' : z3 = 1 := by simpa using hport3
    rw [hlow3,hport3'] at tail3
    obtain ⟨a4,z4,_s5,hs4,ha4,hz4,hy4,hv4,tail4⟩ := nongrowing_uncons tail3
    obtain ⟨hc0,heq4,_hport4,_hlow4⟩ :=
      thirteen_eighteen_zero_one_ports c a4 z4 hc ha4 hz4 hy4 hv4
    cases tail4
    left
    refine ⟨hc0,?_⟩
    rw [hs0,hs1,hs2,hs3,hs4,heq0',heq1,heq2',heq3',heq4]
  · rw [hlow1,hport1] at tail1
    obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
    obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 4 a2 1 1 z2
      (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
    have heq2' : a2 = 11 := by simpa using heq2
    have hport2' : z2 = 1 := by simpa using hport2
    rw [hlow2,hport2'] at tail2
    obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
    obtain ⟨heq3,_hport3,_hlow3⟩ := nongrowing_inverse_unique 12 a3 1 1 z3
      (by decide) (by decide) (by decide) ha3 (by decide) hz3 hy3 hv3
    have heq3' : a3 = 15 := by simpa using heq3
    obtain ⟨a4,_z4,_s5,hs4,_ha4,_hz4,_hy4,_hv4,tail4⟩ := nongrowing_uncons tail3
    cases tail4
    right
    refine ⟨a4,?_⟩
    rw [hs0,hs1,hs2,hs3,hs4,heq0',heq1,heq2',heq3']

/-- The high fifth coefficient excludes the actual prefix in both incoming modes. -/
theorem actual_seven_nine_four_twelve_high_suffix_impossible
    (t L c : Nat) (d : Nat → Nat)
    (ht : 10 ≤ t) (hL : 5 ≤ L) (hc : c ≤ 1)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [7,9,4,12,13+5*c]) : False := by
  have hL6 := asymmetric_five_width (columnSum d L) L 7 9 4 12 (13+5*c)
    (canonical_admissible _ _ _ hd) hL (by omega) hp
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 5 ≤ K := by
    change nextWidth q K = L at hwidth
    omega
  have hip := (image_five q K L d hL hcols).trans hp
  have ho := seven_nine_four_twelve_high_suffix_forward_nongrowing c q K ha hK hip
  have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_five q K [7,9,4,12,13+5*c] ha hK ho hip
  rcases seven_nine_four_twelve_high_suffix_nongrowing_sources c _ hc hno with
    ⟨_hc0,hleft⟩ | ⟨a,hright⟩
  · exact actual_three_nine_twelve_five_sixteen_impossible
      (t-1) K e (by omega) (by omega) he hleft
  · have hprefix2 := congrArg (fun w : List Nat => w.take 2) hright
    change wordPrefix q 2 = [3,14] at hprefix2
    exact actual_three_fourteen_impossible
      (t-1) K e (by omega) (by omega) he hprefix2

#print axioms three_nine_twelve_five_sixteen_growing_sources
#print axioms three_nine_twelve_five_sixteen_forward_shape
#print axioms actual_three_nine_twelve_five_sixteen_impossible
#print axioms seven_nine_four_twelve_high_suffix_forward_nongrowing
#print axioms seven_nine_four_twelve_high_suffix_nongrowing_sources
#print axioms actual_seven_nine_four_twelve_high_suffix_impossible

end Actual196BSecondNongrowingRootOneLowSuffixSevenTwelve
