import P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalNongrowingHistory

/-!
Eliminate only the b=0 arm of the same actual nongrowing [9,9,11,...] source.
The actual prefix [4,9,15,u] with u at least thirteen has no sufficiently old
canonical occurrence. Both original terminal cases and all b=1 alternatives
remain in the complete supplied history.
Six private structural utilities are exact attributed copies from the parent.
This source remains pending independent review and strict Lean execution.
-/
namespace Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalNongrowingFirstBit

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowReturnObstruction
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalNongrowingHistory

open Actual196BSecondNongrowingRootOneLowFourStepMode (actual_head_one_growing_predecessor)
open Actual196BSecondNongrowingRootOneLowNineThirteenTransport (GrowingSources)
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNext (NextGrowingSources)
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowing (BranchGrowingFourth five_three_plus_width)
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingSecondPort (BothPortsBranchGrowingSources)
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortContinuation (fourteen_terminal_width)
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortAlternatingHistory (FourColumnGrowingPorts six_eight_eight_width)
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstRestrictions (SevenFamilyRestrictions SevenGrowingActualPorts)
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstShape (SevenGrowingFullSource)
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstLowCaseHistory (LowCaseFourStepHistory)
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalHistory (HighTerminalGrowingPorts)
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalIncomingMode (TenNineOneGrowingPorts TenNineOneGrowingSources)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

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

private theorem nongrowing_prefix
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

private theorem short_forward_nongrowing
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

private theorem prefix_four (q : Nat → Nat) :
    wordPrefix q 4 = [q 0,q 1,q 2,q 3] := by
  rw [wordPrefix_eq_range_map]
  rfl

private theorem image_four
    (q : Nat → Nat) (K L : Nat) (d : Nat → Nat)
    (hL : 4 ≤ L)
    (hcols : ∀ i, i < L → nextColumns q K i = columnSum d L i) :
    wordPrefix (nextColumns q K) 4 = wordPrefix (columnSum d L) 4 := by
  rw [prefix_four,prefix_four,hcols 0 (by omega),hcols 1 (by omega),
    hcols 2 (by omega),hcols 3 (by omega)]

/-- The upper output boundary fixes source nine before using its next reverse carry. -/
theorem five_fifteen_source_boundary
    (p a z : Nat) (hp : p < 2) (ha : a < 19) (hz : z < 2)
    (hy : SevenColumn.carry (5+9*p) z = p)
    (hv : 15 = lowDigit a p + lowDigit (5+9*p) z) :
    p = 0 ∧ z = 1 ∧ a = 9 ∧ SevenColumn.carry a p = 0 := by
  have hp' : p = 0 ∨ p = 1 := by omega
  have hz' : z = 0 ∨ z = 1 := by omega
  have hm0 := Nat.mod_add_div a 10
  have hm1 := Nat.mod_add_div (a+1) 10
  rcases hp' with rfl | rfl <;> rcases hz' with rfl | rfl <;>
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at * <;>
    refine ⟨?_,?_,?_,?_⟩ <;> omega

/-- An output at least thirteen at the two one-ports requires source at least sixteen. -/
theorem thirteen_one_one_source_lower
    (v a z : Nat) (hvlarge : 13 ≤ v) (ha : a < 19) (hz : z < 2)
    (hy : SevenColumn.carry a z = 1)
    (hv : v = lowDigit a 1 + lowDigit a z) : 16 ≤ a := by
  have hz' : z = 0 ∨ z = 1 := by omega
  have hm0 := Nat.mod_add_div a 10
  have hm1 := Nat.mod_add_div (a+1) 10
  rcases hz' with rfl | rfl <;>
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at * <;> omega

/-- The same reverse-one port forces source eighteen from any output at least sixteen. -/
theorem sixteen_zero_one_source_eighteen
    (v a z : Nat) (hvlarge : 16 ≤ v) (ha : a < 19) (hz : z < 2)
    (hy : SevenColumn.carry a z = 1)
    (hv : v = lowDigit a 0 + lowDigit a z) : a = 18 := by
  have hz' : z = 0 ∨ z = 1 := by omega
  have hm0 := Nat.mod_add_div a 10
  have hm1 := Nat.mod_add_div (a+1) 10
  rcases hz' with rfl | rfl <;>
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at * <;> omega

/-- Two balanced columns use the same following reverse ports, then eighteen exceeds seventeen. -/
theorem one_two_eight_eighteen_growing_impossible
    (s : List Nat) (h : OverflowTail [2,8,18] s 10 1 1) : False := by
  obtain ⟨a,z,_s1,_hs1,ha,hz,hy,hv,tail⟩ := overflow_uncons h
  obtain ⟨b,w,_s2,_hs2,hb,hw,hy2,hv2,tail2⟩ := overflow_uncons tail
  obtain ⟨c,r,_s3,_hs3,_hc,hr,hy3,hv3,_tail3⟩ := overflow_uncons tail2
  obtain ⟨heq1,hlow1⟩ := growing_source_balance 1 1 1 a z w
    (by decide) (by decide) (by decide) ha hz hw hy hv hy2
  rw [hlow1,heq1] at hv2
  rw [heq1] at hy2
  obtain ⟨heq2,hlow2⟩ := growing_source_balance 1 7 z b w r
    (by decide) (by decide) hz hb hw hr hy2 hv2 hy3
  rw [hlow1,hlow2,heq2] at hv3
  rw [heq2] at hy3
  have hbound := growing_output_bounds 7 w 18 c r hw hr hy3 hv3
  omega

/-- The fourth coefficient is unrestricted in this local growing-mode contradiction. -/
theorem two_four_seventeen_growing_impossible
    (v : Nat) (s : List Nat)
    (h : OverflowTail [4,17,v] s 11 1 1) : False := by
  obtain ⟨a,z,_s1,_hs1,ha,hz,hy,hv,tail⟩ := overflow_uncons h
  obtain ⟨b,w,_s2,_hs2,_hb,hw,hy2,hv2,_tail2⟩ := overflow_uncons tail
  obtain ⟨heq,hlow⟩ := growing_source_balance 2 2 1 a z w
    (by decide) (by decide) (by decide) ha hz hw hy hv hy2
  rw [hlow,heq] at hv2
  rw [heq] at hy2
  have hbound := growing_output_bounds 2 z 17 b w hz hw hy2 hv2
  omega

/-- The actual next reverse port of source nine makes the final output at most nine. -/
theorem four_nine_fifteen_large_growing_impossible
    (u : Nat) (hu : 13 ≤ u) (s : List Nat)
    (h : OverflowTail [9,15,u] s 13 1 1) : False := by
  obtain ⟨a,z,_s1,_hs1,ha,hz,hy,hv,tail⟩ := overflow_uncons h
  obtain ⟨b,w,_s2,_hs2,hb,hw,hy2,hv2,tail2⟩ := overflow_uncons tail
  obtain ⟨c,r,_s3,_hs3,_hc,hr,hy3,hv3,_tail3⟩ := overflow_uncons tail2
  obtain ⟨heq1,hlow1⟩ := growing_source_balance 4 5 1 a z w
    (by decide) (by decide) (by decide) ha hz hw hy hv hy2
  rw [hlow1,heq1] at hv2
  rw [heq1] at hy2
  obtain ⟨_hz0,hw1,hb9,hlow2⟩ :=
    five_fifteen_source_boundary z b w hz hb hw hy2 hv2
  have hr1 : r = 1 := by
    rw [hb9,hw1] at hy3
    simp only [SevenColumn.carry] at hy3
    omega
  rw [hlow1,hlow2,hb9,hr1] at hv3
  have hmod := Nat.mod_lt (c+0) (by decide : 0 < 10)
  simp only [SevenColumn.lowDigit] at hv3
  omega

theorem two_four_seventeen_large_nongrowing_source
    (v : Nat) (hvlarge : 16 ≤ v) (s : List Nat)
    (h : NoOverflow [2,4,17,v] s 0 0) :
    s = [1,2,8,18] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 2 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 1 := by simpa using heq0
  have hz0eq : z0 = 0 := by simpa using hport0
  rw [hlow0,hz0eq] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 4 a1 0 0 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 2 := by simpa using heq1
  have hz1eq : z1 = 0 := by simpa using hport1
  rw [hlow1,hz1eq] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 17 a2 0 0 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 8 := by simpa using heq2
  have hz2eq : z2 = 1 := by simpa using hport2
  rw [hlow2,hz2eq] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  have h3 := sixteen_zero_one_source_eighteen v a3 z3 hvlarge ha3 hz3 hy3 hv3
  cases tail3
  rw [hs0,hs1,hs2,hs3,h0,h1,h2,h3]

theorem four_nine_fifteen_large_nongrowing_source
    (u : Nat) (hu : 13 ≤ u) (s : List Nat)
    (h : NoOverflow [4,9,15,u] s 0 0) :
    ∃ v, 16 ≤ v ∧ s = [2,4,17,v] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 4 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 2 := by simpa using heq0
  have hz0eq : z0 = 0 := by simpa using hport0
  rw [hlow0,hz0eq] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨h1,hport1,hlow1⟩ := nine_zero_ports a1 z1 ha1 hz1 hy1 hv1
  rw [hlow1,hport1] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 15 a2 0 1 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 17 := by simpa using heq2
  have hz2eq : z2 = 1 := by simpa using hport2
  rw [hlow2,hz2eq] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  have h3 := thirteen_one_one_source_lower u a3 z3 hu ha3 hz3 hy3 hv3
  cases tail3
  refine ⟨a3,h3,?_⟩
  rw [hs0,hs1,hs2,hs3,h0,h1,h2]

theorem actual_one_two_eight_eighteen_impossible
    (t L : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [1,2,8,18]) : False := by
  have hhead := congrArg (fun s : List Nat => s.headD 0) hp
  change columnSum d L 0 = 1 at hhead
  obtain ⟨e,K,he,hwidth,hcols,ho⟩ :=
    actual_head_one_growing_predecessor t L d ht (by omega) hd hhead
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  change DecimalDigits.carry q K = 1 at ho
  have hKeq : K+1 = L := by simpa [nextWidth,ho] using hwidth
  have hip := (image_four q K L d (by omega) hcols).trans hp
  have hz := short_forward_nongrowing 1 [2,8,18] (by decide) (by decide)
    one_two_eight_eighteen_growing_impossible q K ha (by change 4 ≤ K; omega) hip
  omega

theorem actual_two_four_seventeen_large_impossible
    (t L v : Nat) (d : Nat → Nat)
    (ht : 2 ≤ t) (hL : 5 ≤ L) (hvlarge : 16 ≤ v)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [2,4,17,v]) : False := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hip := (image_four q K L d (by omega) hcols).trans hp
  have ho := short_forward_nongrowing 2 [4,17,v] (by decide) (by decide)
    (two_four_seventeen_growing_impossible v) q K ha (by change 4 ≤ K; omega) hip
  have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_prefix q K 4 [2,4,17,v] ha (by omega) ho hip
  have hsource := two_four_seventeen_large_nongrowing_source v hvlarge _ hno
  exact actual_one_two_eight_eighteen_impossible (t-1) K e
    (by omega) (by omega) he hsource

/-- The fourth coefficient may be any value at least thirteen; the suffix is unrestricted. -/
theorem actual_four_nine_fifteen_large_impossible
    (t L u : Nat) (d : Nat → Nat)
    (ht : 3 ≤ t) (hL : 5 ≤ L) (hu : 13 ≤ u)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [4,9,15,u]) : False := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hip := (image_four q K L d (by omega) hcols).trans hp
  have ho := short_forward_nongrowing 4 [9,15,u] (by decide) (by decide)
    (four_nine_fifteen_large_growing_impossible u hu) q K ha (by change 4 ≤ K; omega) hip
  have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_prefix q K 4 [4,9,15,u] ha (by omega) ho hip
  obtain ⟨v,hvlarge,hsource⟩ := four_nine_fifteen_large_nongrowing_source u hu _ hno
  exact actual_two_four_seventeen_large_impossible (t-1) K v e
    (by omega) (by omega) hvlarge he hsource

/-- The same retained source has b=1; both original r arms and terminal-nine alternatives remain. -/
theorem actual_nine_nine_eleven_nongrowing_first_bit_one
    (t L r z b p : Nat) (d : Nat → Nat)
    (ht : 3 ≤ t) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hports : NineNineElevenNongrowingPorts (columnSum d L) L b p)
    (hsource : NineNineElevenNongrowingSources r z (columnSum d L) b p) :
    b = 1 := by
  have hb := hports.1
  by_cases hbzero : b = 0
  · rcases hsource with hzero | hone
    · obtain ⟨_hr,_hp,hcases⟩ := hzero
      rcases hcases with hsmall | hlarge
      · obtain ⟨_hb,hprefix,_hc⟩ := hsmall
        exact False.elim (actual_four_nine_fifteen_large_impossible t L 14 d
          ht hL (by decide) hd hprefix)
      · have hbone := hlarge.1
        omega
    · obtain ⟨_hr,_hp,hprefix,_hc⟩ := hone
      have hprefix' : wordPrefix (columnSum d L) 4 = [4,9,15,13+5*z] := by
        simpa only [hbzero,Nat.mul_zero,Nat.sub_zero,Nat.add_zero] using hprefix
      exact False.elim (actual_four_nine_fifteen_large_impossible t L (13+5*z) d
        ht hL (by omega) hd hprefix')
  · omega

def HighTerminalNongrowingFirstBitHistory (t L : Nat) (d : Nat → Nat) : Prop :=
  wordPrefix (columnSum d L) 4 = [8,4,9,4] ∧
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      wordPrefix (columnSum e K) 4 = [4,2,4,12] ∧
      ∃ f H, Canonical (orbit 196 (t-2)) f H ∧ H = K ∧
        nextWidth (columnSum f H) H = K ∧
        (∀ i, i < K → nextColumns (columnSum f H) H i = columnSum e K i) ∧
        DecimalDigits.carry (columnSum f H) H = 0 ∧
        wordPrefix (columnSum f H) 4 = [2,1,2,6] ∧
        ∃ g J, Canonical (orbit 196 (t-3)) g J ∧ J = H ∧
          nextWidth (columnSum g J) J = H ∧
          (∀ i, i < H → nextColumns (columnSum g J) J i = columnSum f H i) ∧
          DecimalDigits.carry (columnSum g J) J = 0 ∧
          wordPrefix (columnSum g J) 4 = [1,0,11,2] ∧
          ∃ h M, Canonical (orbit 196 (t-4)) h M ∧ M+1 = J ∧ 6 ≤ M ∧
            nextWidth (columnSum h M) M = J ∧
            (∀ i, i < J → nextColumns (columnSum h M) M i = columnSum g J i) ∧
            DecimalDigits.carry (columnSum h M) M = 1 ∧
            ∃ r s, HighTerminalGrowingPorts (columnSum h M) M r s ∧
              wordPrefix (columnSum h M) 4 = [10,9,1,1+9*r] ∧
              ∃ v N, Canonical (orbit 196 (t-5)) v N ∧ N+1 = M ∧ 5 ≤ N ∧
                nextWidth (columnSum v N) N = M ∧
                (∀ i, i < M → nextColumns (columnSum v N) N i = columnSum h M i) ∧
                DecimalDigits.carry (columnSum v N) N = 1 ∧
                ∃ z w, TenNineOneGrowingPorts (columnSum v N) N z w ∧
                  TenNineOneGrowingSources r (columnSum v N) z w ∧
                  ∃ a P, Canonical (orbit 196 (t-6)) a P ∧ P = N ∧ 5 ≤ P ∧
                    nextWidth (columnSum a P) P = N ∧
                    (∀ i, i < N → nextColumns (columnSum a P) P i = columnSum v N i) ∧
                    DecimalDigits.carry (columnSum a P) P = 0 ∧
                    ∃ b p, NineNineElevenNongrowingPorts (columnSum a P) P b p ∧
                      NineNineElevenNongrowingSources r z (columnSum a P) b p ∧ b = 1

/-- Refine only the actual bit b of the identical retained a,P source. -/
theorem refine_high_terminal_nongrowing_first_bit_history
    (t L : Nat) (d : Nat → Nat) (ht : 10 ≤ t)
    (history : HighTerminalNongrowingHistory t L d) :
    HighTerminalNongrowingFirstBitHistory t L d := by
  obtain ⟨hp,e,K,he,hK,hew,hec,heo,hep,
    f,H,hf,hH,hfw,hfc,hfo,hfp,
    g,J,hg,hJ,hgw,hgc,hgo,hgp,
    h,M,hh,hM,hMsix,hhw,hhc,hho,r,s,hports,hsource,
    v,N,hv,hN,hNfive,hvw,hvc,hvo,z,w,hvports,hvsource,
    a,P,ha,hP,hPfive,haw,hac,hao,b,p,hanewports,hanewsource⟩ := history
  have hbone := actual_nine_nine_eleven_nongrowing_first_bit_one
    (t-6) P r z b p a (by omega) hPfive ha hanewports hanewsource
  exact ⟨hp,e,K,he,hK,hew,hec,heo,hep,
    f,H,hf,hH,hfw,hfc,hfo,hfp,
    g,J,hg,hJ,hgw,hgc,hgo,hgp,
    h,M,hh,hM,hMsix,hhw,hhc,hho,r,s,hports,hsource,
    v,N,hv,hN,hNfive,hvw,hvc,hvo,z,w,hvports,hvsource,
    a,P,ha,hP,hPfive,haw,hac,hao,b,p,hanewports,hanewsource,hbone⟩

theorem high_terminal_nongrowing_first_bit_preserves_nongrowing
    (t L : Nat) (d : Nat → Nat)
    (history : HighTerminalNongrowingFirstBitHistory t L d) :
    HighTerminalNongrowingHistory t L d := by
  obtain ⟨hp,e,K,he,hK,hew,hec,heo,hep,
    f,H,hf,hH,hfw,hfc,hfo,hfp,
    g,J,hg,hJ,hgw,hgc,hgo,hgp,
    h,M,hh,hM,hMsix,hhw,hhc,hho,r,s,hports,hsource,
    v,N,hv,hN,hNfive,hvw,hvc,hvo,z,w,hvports,hvsource,
    a,P,ha,hP,hPfive,haw,hac,hao,b,p,hanewports,hanewsource,_hbone⟩ := history
  exact ⟨hp,e,K,he,hK,hew,hec,heo,hep,
    f,H,hf,hH,hfw,hfc,hfo,hfp,
    g,J,hg,hJ,hgw,hgc,hgo,hgp,
    h,M,hh,hM,hMsix,hhw,hhc,hho,r,s,hports,hsource,
    v,N,hv,hN,hNfive,hvw,hvc,hvo,z,w,hvports,hvsource,
    a,P,ha,hP,hPfive,haw,hac,hao,b,p,hanewports,hanewsource⟩

theorem actual_eight_four_nine_four_nongrowing_first_bit_history
    (t L : Nat) (d : Nat → Nat)
    (ht : 10 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [8,4,9,4]) :
    HighTerminalNongrowingFirstBitHistory t L d := by
  apply refine_high_terminal_nongrowing_first_bit_history t L d ht
  exact actual_eight_four_nine_four_nongrowing_history t L d ht hL hd hp

def SevenFamilyHighTerminalNongrowingFirstBitGrowingTwoStepHistory
    (u a b c t L : Nat) (d : Nat → Nat) : Prop :=
  SevenFamilyRestrictions u a b c ∧
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 1 ∧ K+1 = L ∧
      ∃ x y z r, SevenGrowingActualPorts (columnSum e K) K x y z r ∧
        columnSum e K 0 = 16 ∧ columnSum e K 1 = 4+4*a+9*x ∧
        SevenGrowingFullSource u a b c (columnSum e K) K x y z r ∧
        (a = 0 → x = 1) ∧
        (a = 0 → y = 0) ∧
        (a = 1 → b = 0 → x = 0 → y = 0) ∧
        (a = 1 → b = 1 → x = 0) ∧
        a = 1 ∧
        ∃ f H, Canonical (orbit 196 (t-2)) f H ∧ H = K ∧
          nextWidth (columnSum f H) H = K ∧
          (∀ i, i < K → nextColumns (columnSum f H) H i = columnSum e K i) ∧
          DecimalDigits.carry (columnSum f H) H = 0 ∧
          (a = 0 → LowCaseFourStepHistory
            (10+((u-6+9*c)/2-3+9*z-1)/2) (t-2) H f) ∧
          (b = 1 → HighTerminalNongrowingFirstBitHistory (t-2) H f)

def HighTerminalNongrowingFirstBitGrowingFirstSixEightEightHistory (u t L : Nat) (d : Nat → Nat) : Prop :=
  (u = 9 ∨ u = 14) ∧
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 1 ∧ K+1 = L ∧
      ∃ a b c r, FourColumnGrowingPorts (columnSum e K) K a b c r (u-6) ∧
        wordPrefix (columnSum e K) 4 = [15,2+9*a,6+9*b,u-6+9*c] ∧
        ∃ f H, Canonical (orbit 196 (t-2)) f H ∧ H = K ∧
          nextWidth (columnSum f H) H = K ∧
          (∀ i, i < K → nextColumns (columnSum f H) H i = columnSum e K i) ∧
          DecimalDigits.carry (columnSum f H) H = 0 ∧
          wordPrefix (columnSum f H) 4 =
            [7,11+4*a,10*a+2+5*b,10*(1-b)+(u-6+9*c-a)/2] ∧
          SevenFamilyHighTerminalNongrowingFirstBitGrowingTwoStepHistory u a b c (t-2) H f

def HighTerminalNongrowingFirstBitGrowingFirstTerminalEightStepHistory (w t L : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
    nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K = 0 ∧
    wordPrefix (columnSum e K) 4 = [7,1,11,15+w] ∧
    ∃ f H, Canonical (orbit 196 (t-2)) f H ∧ H = K ∧
      nextWidth (columnSum f H) H = K ∧
      (∀ i, i < K → nextColumns (columnSum f H) H i = columnSum e K i) ∧
      DecimalDigits.carry (columnSum f H) H = 0 ∧
      wordPrefix (columnSum f H) 4 = [3,10,15,7] ∧
      ∃ g J, Canonical (orbit 196 (t-3)) g J ∧ J+1 = H ∧
        nextWidth (columnSum g J) J = H ∧
        (∀ i, i < H → nextColumns (columnSum g J) J i = columnSum f H i) ∧
        DecimalDigits.carry (columnSum g J) J = 1 ∧
        ∃ p, p < 2 ∧ wordPrefix (columnSum g J) 4 = [12,7+9*p,17,9] ∧
          DecimalDigits.carry (columnSum g J) 3 = 1 ∧
          DecimalDigits.carry (columnSum g J) 4 = 1 ∧
          DecimalDigits.carry (columnSum g J) (J-3) = 0 ∧
          DecimalDigits.carry (columnSum g J) (J-4) = 0 ∧ p = 1 ∧
          ∃ h N, Canonical (orbit 196 (t-4)) h N ∧ N = J ∧
            nextWidth (columnSum h N) N = J ∧
            (∀ i, i < J → nextColumns (columnSum h N) N i = columnSum g J i) ∧
            DecimalDigits.carry (columnSum h N) N = 0 ∧
            ∃ u, (u = 9 ∨ u = 14) ∧
              wordPrefix (columnSum h N) 4 = [6,8,8,u] ∧
              DecimalDigits.carry (columnSum h N) 3 = 0 ∧
              DecimalDigits.carry (columnSum h N) (N-3) = 1 ∧
              DecimalDigits.carry (columnSum h N) (N-4) = 1 ∧
              ((u = 9 ∧ DecimalDigits.carry (columnSum h N) 4 = 0) ∨
               (u = 14 ∧ DecimalDigits.carry (columnSum h N) 4 = 1)) ∧
              HighTerminalNongrowingFirstBitGrowingFirstSixEightEightHistory u (t-4) N h

def HighTerminalNongrowingFirstBitGrowingFirstTerminalBranchHistory
    (v w c t L : Nat) (d : Nat → Nat) : Prop :=
  c = 1 ∧ v = 0 ∧
    ∃ r, wordPrefix (columnSum d L) 4 = [14,3,3,12+w] ∧
      BranchGrowingFourth 0 w 1 0 (12+w) 1 r ∧ HighTerminalNongrowingFirstBitGrowingFirstTerminalEightStepHistory w t L d

def HighTerminalNongrowingFirstBitGrowingFirstTerminalNongrowingHistory (a b c v w t L : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
    nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    ((DecimalDigits.carry (columnSum e K) K = 0 ∧ K = L ∧
      a+b+c+v+w ≤ 4 ∧
      wordPrefix (columnSum e K) 4 =
        [2,11+3*a,15*(1-a)+2*b,
          10*((10*(1-a)+(3+v+9*b)/2-1)%2)+
            (10*((3+v+9*b)%2)+(3+a+2*v+w+9*c)/2-(1-a))/2]) ∨
     (DecimalDigits.carry (columnSum e K) K = 1 ∧ K+1 = L ∧
      a = 1 ∧ b = 1 ∧ HighTerminalNongrowingFirstBitGrowingFirstTerminalBranchHistory v w c (t-1) K e))

def HighTerminalNongrowingFirstBitGrowingFirstTerminalNextHistory (a b c v w t L : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
    nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    ((DecimalDigits.carry (columnSum e K) K = 0 ∧ K = L ∧
      wordPrefix (columnSum e K) 4 =
        [5,3+5*a,10*(1-a)+(3+v+9*b)/2,
          10*((3+v+9*b)%2)+(3+a+2*v+w+9*c)/2] ∧
      HighTerminalNongrowingFirstBitGrowingFirstTerminalNongrowingHistory a b c v w (t-1) K e) ∨
     (DecimalDigits.carry (columnSum e K) K = 1 ∧ K+1 = L ∧
      a = 0 ∧ b = 1 ∧ NextGrowingSources v w c (wordPrefix (columnSum e K) 4)))

def HighTerminalNongrowingFirstBitGrowingFirstTerminalOriginalBranchHistory (t L : Nat) (d : Nat → Nat) (r z : Nat) : Prop :=
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
    nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K = 0 ∧
    wordPrefix (columnSum e K) 5 = [5,1,10,3+5*r,12+5*z-10*r] ∧
    ∃ f H, Canonical (orbit 196 (t-2)) f H ∧ H = K ∧
      nextWidth (columnSum f H) H = K ∧
      (∀ i, i < K → nextColumns (columnSum f H) H i = columnSum e K i) ∧
      DecimalDigits.carry (columnSum f H) H = 0 ∧
      wordPrefix (columnSum f H) 5 = [2,10,14,11+2*r,5+5*r+3*z] ∧
      ∃ g J, Canonical (orbit 196 (t-3)) g J ∧
        nextWidth (columnSum g J) J = H ∧
        (∀ i, i < H → nextColumns (columnSum g J) J i = columnSum f H i) ∧
        ((DecimalDigits.carry (columnSum g J) J = 1 ∧ J+1 = H ∧
          ∃ v w k, v < 2 ∧ w < 2 ∧ k < 2 ∧
            wordPrefix (columnSum g J) 5 =
              [11,8,6+9*v,5+2*r+9*w,3*r+3*z+9*k] ∧
            ∃ h N, Canonical (orbit 196 (t-4)) h N ∧ N = J ∧
              nextWidth (columnSum h N) N = J ∧
              (∀ i, i < J → nextColumns (columnSum h N) N i = columnSum g J i) ∧
              DecimalDigits.carry (columnSum h N) N = 0 ∧
              wordPrefix (columnSum h N) 4 = [5,14,2+5*v,12+r+5*w-10*v] ∧
              r+w ≤ 1+v ∧
              ∃ i P, Canonical (orbit 196 (t-5)) i P ∧ P = N ∧
                nextWidth (columnSum i P) P = N ∧
                (∀ a, a < N → nextColumns (columnSum i P) P a = columnSum h N a) ∧
                DecimalDigits.carry (columnSum i P) P = 0 ∧
                wordPrefix (columnSum i P) 4 =
                  [2,17,3*v,10*(1-v)+(12+r+5*w-10*v)/2] ∧
                ∃ j Q, Canonical (orbit 196 (t-6)) j Q ∧ Q = P ∧
                  nextWidth (columnSum j Q) Q = P ∧
                  (∀ a, a < P → nextColumns (columnSum j Q) Q a = columnSum i P a) ∧
                  DecimalDigits.carry (columnSum j Q) Q = 0 ∧
                  wordPrefix (columnSum j Q) 4 = [1,8,10+v,7+3*v+w] ∧
                  ∃ l R, Canonical (orbit 196 (t-7)) l R ∧ R+1 = Q ∧
                    nextWidth (columnSum l R) R = Q ∧
                    (∀ a, a < Q → nextColumns (columnSum l R) R a = columnSum j Q a) ∧
                    DecimalDigits.carry (columnSum l R) R = 1 ∧
                    ∃ a b c, a < 2 ∧ b < 2 ∧ c < 2 ∧
                      wordPrefix (columnSum l R) 4 =
                        [10,7+9*a,3+v+9*b,4+2*v+w+9*c] ∧
                      HighTerminalNongrowingFirstBitGrowingFirstTerminalNextHistory a b c v w (t-7) R l) ∨
         (DecimalDigits.carry (columnSum g J) J = 0 ∧ J = H ∧
          wordPrefix (columnSum g J) 5 = [1,5,7,5+r,10+(5+5*r+3*z)/2] ∧
          r = 0 ∧ z = 0))

/-- Retain the same f,H and all earlier fields, refining only its existing b=1 history. -/
theorem refine_seven_family_high_terminal_nongrowing_first_bit_history
    (t L u a b c : Nat) (d : Nat → Nat)
    (ht : 12 ≤ t) (_hL : 4 ≤ L) (_hu : u = 9 ∨ u = 14)
    (_ha : a < 2) (_hb : b < 2) (_hc : c < 2)
    (_hd : Canonical (orbit 196 t) d L)
    (_hp : wordPrefix (columnSum d L) 4 =
      [7,11+4*a,10*a+2+5*b,10*(1-b)+(u-6+9*c-a)/2])
    (history : SevenFamilyHighTerminalNongrowingGrowingTwoStepHistory u a b c t L d) :
    SevenFamilyHighTerminalNongrowingFirstBitGrowingTwoStepHistory u a b c t L d := by
  obtain ⟨hrestr,e,K,he,hwidth,hcols,ho,hK,x,y,z,r,hports,hzero,hsecond,hshape,
    hbit,hmiddle,hhigh,hterminal,haone,f,H,hf,hH,hfwidth,hfcols,hfo,hchain,hprevious⟩ := history
  have hnext : b = 1 → HighTerminalNongrowingFirstBitHistory (t-2) H f := by
    intro hbone
    exact refine_high_terminal_nongrowing_first_bit_history (t-2) H f (by omega) (hprevious hbone)
  exact ⟨hrestr,e,K,he,hwidth,hcols,ho,hK,x,y,z,r,hports,hzero,hsecond,hshape,
    hbit,hmiddle,hhigh,hterminal,haone,f,H,hf,hH,hfwidth,hfcols,hfo,hchain,hnext⟩

theorem high_terminal_nongrowing_first_bit_family_history_preserves_nongrowing
    (u a b c t L : Nat) (d : Nat → Nat)
    (history : SevenFamilyHighTerminalNongrowingFirstBitGrowingTwoStepHistory u a b c t L d) :
    SevenFamilyHighTerminalNongrowingGrowingTwoStepHistory u a b c t L d := by
  obtain ⟨hrestr,e,K,he,hwidth,hcols,ho,hK,x,y,z,r,hports,hzero,hsecond,hshape,
    hbit,hmiddle,hhigh,hterminal,haone,f,H,hf,hH,hfwidth,hfcols,hfo,hchain,hnext⟩ := history
  have hprevious : b = 1 → HighTerminalNongrowingHistory (t-2) H f := by
    intro hbone
    exact high_terminal_nongrowing_first_bit_preserves_nongrowing (t-2) H f (hnext hbone)
  exact ⟨hrestr,e,K,he,hwidth,hcols,ho,hK,x,y,z,r,hports,hzero,hsecond,hshape,
    hbit,hmiddle,hhigh,hterminal,haone,f,H,hf,hH,hfwidth,hfcols,hfo,hchain,hprevious⟩

theorem high_terminal_nongrowing_first_bit_family_bone_width
    (u a b c t L : Nat) (d : Nat → Nat)
    (hb : b = 1)
    (history : SevenFamilyHighTerminalNongrowingFirstBitGrowingTwoStepHistory u a b c t L d) :
    8 ≤ L := by
  exact high_terminal_nongrowing_family_bone_width u a b c t L d hb
    (high_terminal_nongrowing_first_bit_family_history_preserves_nongrowing u a b c t L d history)

theorem actual_seven_family_high_terminal_nongrowing_first_bit_history
    (t L u a b c : Nat) (d : Nat → Nat)
    (ht : 12 ≤ t) (hL : 4 ≤ L)
    (hu : u = 9 ∨ u = 14) (ha : a < 2) (hb : b < 2) (hc : c < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 =
      [7,11+4*a,10*a+2+5*b,10*(1-b)+(u-6+9*c-a)/2]) :
    SevenFamilyHighTerminalNongrowingFirstBitGrowingTwoStepHistory u a b c t L d := by
  apply refine_seven_family_high_terminal_nongrowing_first_bit_history t L u a b c d ht hL hu ha hb hc hd hp
  exact actual_seven_family_high_terminal_nongrowing_history t L u a b c d
    (by omega) hL hu ha hb hc hd hp

theorem refine_six_eight_eight_high_terminal_nongrowing_first_bit_history
    (t L u : Nat) (d : Nat → Nat)
    (ht : 14 ≤ t) (hL : 5 ≤ L)
    (history : HighTerminalNongrowingGrowingFirstSixEightEightHistory u t L d) :
    HighTerminalNongrowingFirstBitGrowingFirstSixEightEightHistory u t L d := by
  obtain ⟨hu,e,K,he,hwidth,hcols,ho,hK,a,b,c,r,hports,hE,
    f,H,hf,hH,hfwidth,hfcols,hfo,hF,hprevious⟩ := history
  have hnext := refine_seven_family_high_terminal_nongrowing_first_bit_history (t-2) H u a b c f
    (by omega) (by omega) hu hports.1 hports.2.1 hports.2.2.1 hf hF hprevious
  exact ⟨hu,e,K,he,hwidth,hcols,ho,hK,a,b,c,r,hports,hE,
    f,H,hf,hH,hfwidth,hfcols,hfo,hF,hnext⟩

theorem high_terminal_nongrowing_first_bit_six_eight_eight_history_preserves_nongrowing
    (u t L : Nat) (d : Nat → Nat)
    (history : HighTerminalNongrowingFirstBitGrowingFirstSixEightEightHistory u t L d) :
    HighTerminalNongrowingGrowingFirstSixEightEightHistory u t L d := by
  obtain ⟨hu,e,K,he,hwidth,hcols,ho,hK,a,b,c,r,hports,hE,
    f,H,hf,hH,hfwidth,hfcols,hfo,hF,hprevious⟩ := history
  have hprior := high_terminal_nongrowing_first_bit_family_history_preserves_nongrowing
    u a b c (t-2) H f hprevious
  exact ⟨hu,e,K,he,hwidth,hcols,ho,hK,a,b,c,r,hports,hE,
    f,H,hf,hH,hfwidth,hfcols,hfo,hF,hprior⟩

theorem actual_six_eight_eight_high_terminal_nongrowing_first_bit_history
    (t L u : Nat) (d : Nat → Nat)
    (ht : 14 ≤ t) (hL : 4 ≤ L) (hu : u = 9 ∨ u = 14)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [6,8,8,u]) :
    HighTerminalNongrowingFirstBitGrowingFirstSixEightEightHistory u t L d := by
  have hLfive := six_eight_eight_width u L (columnSum d L)
    hu hL (canonical_admissible _ _ _ hd) hp
  apply refine_six_eight_eight_high_terminal_nongrowing_first_bit_history t L u d ht hLfive
  exact actual_six_eight_eight_high_terminal_nongrowing_history t L u d (by omega) hL hu hd hp

theorem refine_terminal_high_terminal_nongrowing_first_bit_history
    (w t L : Nat) (d : Nat → Nat)
    (ht : 18 ≤ t) (hL : 5 ≤ L)
    (history : HighTerminalNongrowingGrowingFirstTerminalEightStepHistory w t L d) :
    HighTerminalNongrowingFirstBitGrowingFirstTerminalEightStepHistory w t L d := by
  obtain ⟨e,K,he,hKeq,hewidth,hecols,heo,hE,
    f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
    g,J,hg,hJeq,hgwidth,hgcols,hgo,p,hpbit,hG,hl3,hl4,hr3,hr4,hpone,
    h,N,hh,hNeq,hhwidth,hhcols,hho,u,hu,hU,hh3,hhrev3,hhrev4,hcases,hprevious⟩ := history
  have hNfive := six_eight_eight_width u N (columnSum h N)
    hu (by omega) (canonical_admissible _ _ _ hh) hU
  have hearlier := refine_six_eight_eight_high_terminal_nongrowing_first_bit_history (t-4) N u h
    (by omega) hNfive hprevious
  exact ⟨e,K,he,hKeq,hewidth,hecols,heo,hE,
    f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
    g,J,hg,hJeq,hgwidth,hgcols,hgo,p,hpbit,hG,hl3,hl4,hr3,hr4,hpone,
    h,N,hh,hNeq,hhwidth,hhcols,hho,u,hu,hU,hh3,hhrev3,hhrev4,hcases,hearlier⟩

theorem actual_terminal_high_terminal_nongrowing_first_bit_history
    (t L w : Nat) (d : Nat → Nat)
    (ht : 18 ≤ t) (hL : 4 ≤ L) (hw : w ≤ 1)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [14,3,3,12+w]) :
    HighTerminalNongrowingFirstBitGrowingFirstTerminalEightStepHistory w t L d := by
  have hLfive := fourteen_terminal_width w L (columnSum d L)
    hw hL (canonical_admissible _ _ _ hd) hp
  apply refine_terminal_high_terminal_nongrowing_first_bit_history w t L d ht hLfive
  exact actual_terminal_high_terminal_nongrowing_history t L w d (by omega) hL hw hd hp

theorem refine_terminal_branch_high_terminal_nongrowing_first_bit_history
    (v w c t L : Nat) (d : Nat → Nat)
    (hw : w ≤ 1) (ht : 18 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (history : HighTerminalNongrowingGrowingFirstTerminalBranchHistory v w c t L d) :
    HighTerminalNongrowingFirstBitGrowingFirstTerminalBranchHistory v w c t L d := by
  obtain ⟨hc,hv,r,hp,hterminal,hprevious⟩ := history
  have hLfive := fourteen_terminal_width w L (columnSum d L)
    hw hL (canonical_admissible _ _ _ hd) hp
  have hnew := refine_terminal_high_terminal_nongrowing_first_bit_history w t L d ht hLfive hprevious
  exact ⟨hc,hv,r,hp,hterminal,hnew⟩

theorem actual_both_ports_high_terminal_nongrowing_first_bit_terminal_history
    (v w c t L : Nat) (d : Nat → Nat)
    (hw : w ≤ 1) (ht : 18 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hs : BothPortsBranchGrowingSources v w c (wordPrefix (columnSum d L) 4)) :
    HighTerminalNongrowingFirstBitGrowingFirstTerminalBranchHistory v w c t L d := by
  apply refine_terminal_branch_high_terminal_nongrowing_first_bit_history v w c t L d hw ht hL hd
  exact actual_both_ports_high_terminal_nongrowing_terminal_history v w c t L d
    hw (by omega) hL hd hs

theorem refine_nongrowing_branch_high_terminal_nongrowing_first_bit_history
    (a b c v w t L : Nat) (d : Nat → Nat)
    (hw : w ≤ 1) (ht : 19 ≤ t) (hL : 5 ≤ L)
    (history : HighTerminalNongrowingGrowingFirstTerminalNongrowingHistory a b c v w t L d) :
    HighTerminalNongrowingFirstBitGrowingFirstTerminalNongrowingHistory a b c v w t L d := by
  obtain ⟨e,K,he,hwidth,hcols,hchoice⟩ := history
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  rcases hchoice with hN | hG
  · exact Or.inl hN
  · obtain ⟨ho,hK,ha,hb,hprevious⟩ := hG
    have hnew := refine_terminal_branch_high_terminal_nongrowing_first_bit_history v w c (t-1) K e
      hw (by omega) (by omega) he hprevious
    exact Or.inr ⟨ho,hK,ha,hb,hnew⟩

theorem actual_five_three_plus_high_terminal_nongrowing_first_bit_history
    (a b c v w t L : Nat) (d : Nat → Nat)
    (ha : a < 2) (hb : b < 2) (hc : c < 2)
    (hv : v ≤ 1) (hw : w ≤ 1) (ht : 19 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 =
      [5,3+5*a,10*(1-a)+(3+v+9*b)/2,
        10*((3+v+9*b)%2)+(3+a+2*v+w+9*c)/2]) :
    HighTerminalNongrowingFirstBitGrowingFirstTerminalNongrowingHistory a b c v w t L d := by
  have hLfive := five_three_plus_width a b c v w L (columnSum d L)
    ha hb hc hv hw hL (canonical_admissible _ _ _ hd) hp
  apply refine_nongrowing_branch_high_terminal_nongrowing_first_bit_history a b c v w t L d hw ht hLfive
  exact actual_five_three_plus_high_terminal_nongrowing_history a b c v w t L d
    ha hb hc hv hw (by omega) hL hd hp

theorem refine_next_high_terminal_nongrowing_first_bit_history
    (a b c v w t L : Nat) (d : Nat → Nat)
    (ha : a < 2) (hb : b < 2) (hc : c < 2)
    (hv : v ≤ 1) (hw : w ≤ 1) (ht : 20 ≤ t) (hL : 4 ≤ L)
    (history : HighTerminalNongrowingGrowingFirstTerminalNextHistory a b c v w t L d) :
    HighTerminalNongrowingFirstBitGrowingFirstTerminalNextHistory a b c v w t L d := by
  obtain ⟨e,K,he,hwidth,hcols,hchoice⟩ := history
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  rcases hchoice with hN | hG
  · obtain ⟨ho,hK,hsource,hprevious⟩ := hN
    have hKfive := five_three_plus_width a b c v w K (columnSum e K)
      ha hb hc hv hw (by omega) (canonical_admissible _ _ _ he) hsource
    have hnext := refine_nongrowing_branch_high_terminal_nongrowing_first_bit_history a b c v w (t-1) K e
      hw (by omega) hKfive hprevious
    exact Or.inl ⟨ho,hK,hsource,hnext⟩
  · exact Or.inr hG

theorem refine_third_high_terminal_nongrowing_first_bit_history
    (t L : Nat) (d : Nat → Nat) (r z : Nat)
    (ht : 27 ≤ t) (hL : 6 ≤ L)
    (history : HighTerminalNongrowingGrowingFirstTerminalOriginalBranchHistory t L d r z) :
    HighTerminalNongrowingFirstBitGrowingFirstTerminalOriginalBranchHistory t L d r z := by
  obtain ⟨e,K,he,hKeq,hewidth,hecols,heo,hE,
    f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
    g,J,hg,hgwidth,hgcols,hchoice⟩ := history
  refine ⟨e,K,he,hKeq,hewidth,hecols,heo,hE,
    f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,g,J,hg,hgwidth,hgcols,?_⟩
  rcases hchoice with hG | hN
  · obtain ⟨hgo,hJeq,v,w,k,hv,hw,hk,hGprefix,
      h,N,hh,hNeq,hhwidth,hhcols,hho,hHprefix,hbound,
      i,P,hi,hPeq,hiwidth,hicols,hio,hI,
      j,Q,hj,hQeq,hjwidth,hjcols,hjo,hT,
      l,R,hl,hReq,hlwidth,hlcols,hlo,a,b,c,ha,hb,hc,hU,hprevious⟩ := hG
    have hR : 4 ≤ R := by omega
    have hnext := refine_next_high_terminal_nongrowing_first_bit_history a b c v w (t-7) R l
      ha hb hc (by omega) (by omega) (by omega) hR hprevious
    exact Or.inl ⟨hgo,hJeq,v,w,k,hv,hw,hk,hGprefix,
      h,N,hh,hNeq,hhwidth,hhcols,hho,hHprefix,hbound,
      i,P,hi,hPeq,hiwidth,hicols,hio,hI,
      j,Q,hj,hQeq,hjwidth,hjcols,hjo,hT,
      l,R,hl,hReq,hlwidth,hlcols,hlo,a,b,c,ha,hb,hc,hU,hnext⟩
  · exact Or.inr hN

theorem actual_zero_ports_third_high_terminal_nongrowing_first_bit_history
    (t L : Nat) (d : Nat → Nat) (r z : Nat)
    (ht : 27 ≤ t) (hL : 6 ≤ L) (hr : r ≤ 1) (hz : z ≤ 1)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [10,3,0,8+9*r,5+9*z]) :
    HighTerminalNongrowingFirstBitGrowingFirstTerminalOriginalBranchHistory t L d r z := by
  apply refine_third_high_terminal_nongrowing_first_bit_history t L d r z ht hL
  exact actual_zero_ports_third_high_terminal_nongrowing_history t L d r z
    (by omega) hL hr hz hd hp

theorem actual_nine_thirteen_bzero_third_high_terminal_nongrowing_first_bit_history
    (t L : Nat) (d : Nat → Nat)
    (ht : 31 ≤ t) (hL : 7 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [9,13,8,10,9]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      ((DecimalDigits.carry (columnSum e K) K = 1 ∧
        GrowingSources 0 (wordPrefix (columnSum e K) 5)) ∨
       (DecimalDigits.carry (columnSum e K) K = 0 ∧ K = L ∧
        wordPrefix (columnSum e K) 5 = [4,16,13,14,14] ∧
        ∃ f H, Canonical (orbit 196 (t-2)) f H ∧ H = K ∧
          nextWidth (columnSum f H) H = K ∧
          (∀ i, i < K → nextColumns (columnSum f H) H i = columnSum e K i) ∧
          DecimalDigits.carry (columnSum f H) H = 0 ∧
          wordPrefix (columnSum f H) 5 = [2,8,6,17,6] ∧
          ∃ g J, Canonical (orbit 196 (t-3)) g J ∧ J = H ∧
            nextWidth (columnSum g J) J = H ∧
            (∀ i, i < H → nextColumns (columnSum g J) J i = columnSum f H i) ∧
            DecimalDigits.carry (columnSum g J) J = 0 ∧
            wordPrefix (columnSum g J) 5 = [1,4,3,8,13] ∧
            ∃ h N, Canonical (orbit 196 (t-4)) h N ∧ N+1 = J ∧
              nextWidth (columnSum h N) N = J ∧
              (∀ i, i < J → nextColumns (columnSum h N) N i = columnSum g J i) ∧
              DecimalDigits.carry (columnSum h N) N = 1 ∧
              (∃ r z, r ≤ 1 ∧ z ≤ 1 ∧
                wordPrefix (columnSum h N) 5 = [10,3,0,8+9*r,5+9*z] ∧
                HighTerminalNongrowingFirstBitGrowingFirstTerminalOriginalBranchHistory (t-4) N h r z))) := by
  obtain ⟨e,K,he,hwidth,hcols,hchoice⟩ :=
    actual_nine_thirteen_bzero_third_high_terminal_nongrowing_history t L d
      (by omega) hL hd hp
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  rcases hchoice with hG | hN
  · exact Or.inl hG
  · obtain ⟨heo,hKeq,hE,f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
      g,J,hg,hJeq,hgwidth,hgcols,hgo,hGprefix,
      h,N,hh,hNeq,hhwidth,hhcols,hho,r,z,hr,hz,hV,htail⟩ := hN
    have hrefined := refine_third_high_terminal_nongrowing_first_bit_history (t-4) N h r z
      (by omega) (by omega) htail
    exact Or.inr ⟨heo,hKeq,hE,f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
      g,J,hg,hJeq,hgwidth,hgcols,hgo,hGprefix,
      h,N,hh,hNeq,hhwidth,hhcols,hho,r,z,hr,hz,hV,hrefined⟩

#print axioms five_fifteen_source_boundary
#print axioms thirteen_one_one_source_lower
#print axioms sixteen_zero_one_source_eighteen
#print axioms one_two_eight_eighteen_growing_impossible
#print axioms two_four_seventeen_growing_impossible
#print axioms four_nine_fifteen_large_growing_impossible
#print axioms two_four_seventeen_large_nongrowing_source
#print axioms four_nine_fifteen_large_nongrowing_source
#print axioms actual_one_two_eight_eighteen_impossible
#print axioms actual_two_four_seventeen_large_impossible
#print axioms actual_four_nine_fifteen_large_impossible
#print axioms actual_nine_nine_eleven_nongrowing_first_bit_one
#print axioms refine_high_terminal_nongrowing_first_bit_history
#print axioms high_terminal_nongrowing_first_bit_preserves_nongrowing
#print axioms actual_eight_four_nine_four_nongrowing_first_bit_history
#print axioms refine_seven_family_high_terminal_nongrowing_first_bit_history
#print axioms high_terminal_nongrowing_first_bit_family_history_preserves_nongrowing
#print axioms high_terminal_nongrowing_first_bit_family_bone_width
#print axioms actual_seven_family_high_terminal_nongrowing_first_bit_history
#print axioms refine_six_eight_eight_high_terminal_nongrowing_first_bit_history
#print axioms high_terminal_nongrowing_first_bit_six_eight_eight_history_preserves_nongrowing
#print axioms actual_six_eight_eight_high_terminal_nongrowing_first_bit_history
#print axioms refine_terminal_high_terminal_nongrowing_first_bit_history
#print axioms actual_terminal_high_terminal_nongrowing_first_bit_history
#print axioms refine_terminal_branch_high_terminal_nongrowing_first_bit_history
#print axioms actual_both_ports_high_terminal_nongrowing_first_bit_terminal_history
#print axioms refine_nongrowing_branch_high_terminal_nongrowing_first_bit_history
#print axioms actual_five_three_plus_high_terminal_nongrowing_first_bit_history
#print axioms refine_next_high_terminal_nongrowing_first_bit_history
#print axioms refine_third_high_terminal_nongrowing_first_bit_history
#print axioms actual_zero_ports_third_high_terminal_nongrowing_first_bit_history
#print axioms actual_nine_thirteen_bzero_third_high_terminal_nongrowing_first_bit_history

end Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalNongrowingFirstBit
