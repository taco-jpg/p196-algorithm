import P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortAlternatingHistory

/-!
The first growing bit in the nongrowing-first six-eight-eight history is forced
to one at the stated actual time. Both retained u values and the independent
growing-first alternative remain.
Four structural utilities are exact private copies from AlternatingHistory53c1;
prefix_three and image_three are exact copies from BitRestriction4f5c.
The two distinct zero-output port lemmas are exact private copies from
BZeroZeroPortscef2 and BZeroTailModes8be9. Complete donor bodies are bound in the API.
-/
namespace Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortAlternatingFirstBitRestriction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowReturnObstruction
open Actual196BSecondNongrowingRootOneLowFifthZeroBranch
open Actual196BSecondNongrowingRootOneLowNineThirteenTransport
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowing
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingFirstPort
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingSecondPort
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPort
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortContinuation
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortBitRestriction
open Actual196BSecondNongrowingRootOneLowFourStepMode
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortAlternatingHistory

open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNext (NextGrowingSources)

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

private theorem prefix_three (q : Nat → Nat) :
    wordPrefix q 3 = [q 0,q 1,q 2] := by
  rw [wordPrefix_eq_range_map]
  rfl

private theorem image_three
    (q : Nat → Nat) (K L : Nat) (d : Nat → Nat)
    (hL : 3 ≤ L)
    (hcols : ∀ i, i < L → nextColumns q K i = columnSum d L i) :
    wordPrefix (nextColumns q K) 3 = wordPrefix (columnSum d L) 3 := by
  rw [prefix_three,prefix_three,hcols 0 (by omega),hcols 1 (by omega),
    hcols 2 (by omega)]

private theorem zero_zero_ports
    (a z : Nat) (ha : a < 19) (hz : z < 2)
    (hy : SevenColumn.carry a z = 0)
    (hv : 0 = lowDigit a 0 + lowDigit a z) :
    a = 0 ∧ z = 0 ∧ SevenColumn.carry a 0 = 0 := by
  have _ha_explicit : a < 19 := ha
  have hreverse := Nat.mod_add_div (a+z) 10
  have hsource := Nat.mod_add_div a 10
  simp only [SevenColumn.carry] at hy
  simp only [SevenColumn.lowDigit] at hv
  have ha0 : a = 0 := by omega
  have hz0 : z = 0 := by omega
  exact ⟨ha0,hz0,by simp [ha0,SevenColumn.carry]⟩

private theorem zero_one_ports
    (a z : Nat) (ha : a < 19) (hz : z < 2)
    (hy : SevenColumn.carry a z = 1)
    (hv : 0 = lowDigit a 0 + lowDigit a z) :
    a = 10 ∧ z = 0 ∧ SevenColumn.carry a 0 = 1 := by
  have hreverse := Nat.mod_add_div (a+z) 10
  have hsource := Nat.mod_add_div a 10
  simp only [SevenColumn.carry] at hy
  simp only [SevenColumn.lowDigit] at hv
  have ha10 : a = 10 := by omega
  have hz0 : z = 0 := by omega
  exact ⟨ha10,hz0,by simp [ha10,SevenColumn.carry]⟩

private theorem head_zero_growing_impossible
    (v u : Nat) (hv : 2 ≤ v)
    (s : List Nat) (h : OverflowTail [0,u] s (v+9) 1 1) : False := by
  obtain ⟨a,z,_r,_hs,_ha,hz,hy,hout,_tail⟩ := overflow_uncons h
  have hb := growing_output_bounds v 1 0 a z (by decide) hz hy hout
  omega

/-- The reverse carry from the next constructor rules out the apparent source-eight option. -/
theorem one_ten_small_growing_impossible
    (u : Nat) (hu : u ≤ 7)
    (s : List Nat) (h : OverflowTail [10,u] s 10 1 1) : False := by
  obtain ⟨a,z,_r,_hs,ha,hz,_hy,hout,tail⟩ := overflow_uncons h
  obtain ⟨r,hr,hreverse⟩ := tail.outer_carry
  have hdivision := Nat.mod_add_div (a+1) 10
  have hz1 : z = 1 := by
    simp only [SevenColumn.lowDigit] at hout
    omega
  have ha18 : a = 18 := by
    simp only [SevenColumn.lowDigit] at hout
    simp only [SevenColumn.carry] at hreverse
    omega
  have hlow : SevenColumn.carry a 1 = 1 := by
    rw [ha18]
    decide
  rw [hlow,ha18,hz1] at tail
  obtain ⟨a2,z2,_r2,_hs2,_ha2,hz2,hy2,hout2,_tail2⟩ := overflow_uncons tail
  have hb := growing_output_bounds 9 1 u a2 z2 (by decide) hz2 hy2 hout2
  omega

/-- High port one at the zero coefficient uses the existing source-ten boundary. -/
theorem three_zero_five_plus_nongrowing_source
    (b : Nat) (hb : b < 2)
    (s : List Nat) (h : NoOverflow [3,0,5+3*b] s 0 0) :
    s = [1,10,2+b] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 3 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 1 := by simpa using heq0
  have hz0' : z0 = 1 := by simpa using hport0
  rw [hlow0,hz0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨h1,hz1',hlow1⟩ := zero_one_ports a1 z1 ha1 hz1 hy1 hv1
  rw [hlow1,hz1'] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,_hport2,_hlow2⟩ := nongrowing_inverse_unique (5+3*b) a2 1 0 z2
    (by omega) (by omega) (by omega) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 2+b := by omega
  cases tail2
  rw [hs0,hs1,hs2,h0,h1,h2]

/-- High port zero at the zero coefficient uses the distinct existing source-zero boundary. -/
theorem six_zero_eleven_plus_nongrowing_source
    (b : Nat) (hb : b < 2)
    (s : List Nat) (h : NoOverflow [6,0,11+5*b] s 0 0) :
    s = [3,0,5+3*b] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 6 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 3 := by simpa using heq0
  have hz0' : z0 = 0 := by simpa using hport0
  rw [hlow0,hz0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨h1,hz1',hlow1⟩ := zero_zero_ports a1 z1 ha1 hz1 hy1 hv1
  rw [hlow1,hz1'] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,_hport2,_hlow2⟩ := nongrowing_inverse_unique (11+5*b) a2 0 0 z2
    (by omega) (by omega) (by omega) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 5+3*b := by omega
  cases tail2
  rw [hs0,hs1,hs2,h0,h1,h2]

theorem twelve_one_three_plus_nongrowing_source
    (b : Nat) (hb : b < 2)
    (s : List Nat) (h : NoOverflow [12,1,3+9*b] s 0 0) :
    s = [6,0,11+5*b] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 12 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 6 := by simpa using heq0
  have hz0' : z0 = 0 := by simpa using hport0
  rw [hlow0,hz0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 1 a1 0 0 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 0 := by simpa using heq1
  have hz1' : z1 = 1 := by simpa using hport1
  rw [hlow1,hz1'] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,_hport2,_hlow2⟩ := nongrowing_inverse_unique (3+9*b) a2 0 1 z2
    (by omega) (by omega) (by omega) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 11+5*b := by omega
  cases tail2
  rw [hs0,hs1,hs2,h0,h1,h2]

/-- The accepted head-one theorem chooses the SAME growing predecessor. -/
theorem actual_one_ten_small_impossible
    (t L u : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hL : 4 ≤ L) (hu : u ≤ 7)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [1,10,u]) : False := by
  have hhead := congrArg (fun s : List Nat => s.headD 0) hp
  change columnSum d L 0 = 1 at hhead
  obtain ⟨e,K,he,hwidth,hcols,ho⟩ :=
    actual_head_one_growing_predecessor t L d ht (by omega) hd hhead
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  change DecimalDigits.carry q K = 1 at ho
  have hK : K+1 = L := by simpa [nextWidth,ho] using hwidth
  have hip := (image_three q K L d (by omega) hcols).trans hp
  have hz := short_forward_nongrowing 1 [10,u] (by decide) (by decide)
    (one_ten_small_growing_impossible u hu) q K ha (by change 3 ≤ K; omega) hip
  omega

theorem actual_three_zero_five_plus_impossible
    (t L b : Nat) (d : Nat → Nat)
    (ht : 2 ≤ t) (hL : 4 ≤ L) (hb : b < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [3,0,5+3*b]) : False := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hip := (image_three q K L d (by omega) hcols).trans hp
  have ho := short_forward_nongrowing 3 [0,5+3*b] (by decide) (by decide)
    (head_zero_growing_impossible 3 (5+3*b) (by decide)) q K ha (by change 3 ≤ K; omega) hip
  have hK : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_prefix q K 3 [3,0,5+3*b] ha (by omega) ho hip
  have hs := three_zero_five_plus_nongrowing_source b hb _ hno
  exact actual_one_ten_small_impossible (t-1) K (2+b) e
    (by omega) (by omega) (by omega) he hs

theorem actual_six_zero_eleven_plus_impossible
    (t L b : Nat) (d : Nat → Nat)
    (ht : 3 ≤ t) (hL : 4 ≤ L) (hb : b < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [6,0,11+5*b]) : False := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hip := (image_three q K L d (by omega) hcols).trans hp
  have ho := short_forward_nongrowing 6 [0,11+5*b] (by decide) (by decide)
    (head_zero_growing_impossible 6 (11+5*b) (by decide)) q K ha (by change 3 ≤ K; omega) hip
  have hK : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_prefix q K 3 [6,0,11+5*b] ha (by omega) ho hip
  have hs := six_zero_eleven_plus_nongrowing_source b hb _ hno
  exact actual_three_zero_five_plus_impossible (t-1) K b e
    (by omega) (by omega) hb he hs

theorem actual_twelve_one_three_plus_impossible
    (t L b : Nat) (d : Nat → Nat)
    (ht : 4 ≤ t) (hL : 4 ≤ L) (hb : b < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [12,1,3+9*b]) : False := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hip := (image_three q K L d (by omega) hcols).trans hp
  have hhead := congrArg (fun s : List Nat => s.headD 0) hip
  change nextColumns q K 0 = 12 at hhead
  have ho := forward_head_gt_ten_nongrowing q K ha (by omega)
  have hK : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_prefix q K 3 [12,1,3+9*b] ha (by omega) ho hip
  have hs := twelve_one_three_plus_nongrowing_source b hb _ hno
  exact actual_six_zero_eleven_plus_impossible (t-1) K b e
    (by omega) (by omega) hb he hs

/-- The fourth coefficient and its terminal reverse port are left unrestricted. -/
theorem actual_twelve_first_growing_bit_one
    (t L a b B : Nat) (d : Nat → Nat)
    (ht : 4 ≤ t) (hL : 4 ≤ L) (ha : a < 2) (hb : b < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [12,1+9*a,3+9*b,B]) :
    a = 1 := by
  by_cases ha0 : a = 0
  · have hthree := congrArg (List.take 3) hp
    change wordPrefix (columnSum d L) 3 = [12,1+9*a,3+9*b] at hthree
    have hprefix : wordPrefix (columnSum d L) 3 = [12,1,3+9*b] := by
      simpa only [ha0,Nat.mul_zero,Nat.add_zero] using hthree
    exact False.elim (actual_twelve_one_three_plus_impossible t L b d ht hL hb hd hprefix)
  · omega
def FirstBitSixEightEightTwoStepHistory (u t L : Nat) (d : Nat → Nat) : Prop :=
  (u = 9 ∨ u = 14) ∧
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      ((DecimalDigits.carry (columnSum e K) K = 0 ∧ K = L ∧
        wordPrefix (columnSum e K) 4 = [3,4,4,u/2] ∧
        DecimalDigits.carry (columnSum e K) 3 = 0 ∧
        DecimalDigits.carry (columnSum e K) 4 = 0 ∧
        DecimalDigits.carry (columnSum e K) (K-4) = u%2 ∧
        ∃ f H, Canonical (orbit 196 (t-2)) f H ∧ H+1 = K ∧
          nextWidth (columnSum f H) H = K ∧
          (∀ i, i < K → nextColumns (columnSum f H) H i = columnSum e K i) ∧
          DecimalDigits.carry (columnSum f H) H = 1 ∧
          ∃ a b c r, FourColumnGrowingPorts (columnSum f H) H a b c r (u/2-3) ∧
            wordPrefix (columnSum f H) 4 = [12,1+9*a,3+9*b,u/2-3+9*c] ∧ a = 1) ∨
       (DecimalDigits.carry (columnSum e K) K = 1 ∧ K+1 = L ∧
        ∃ a b c r, FourColumnGrowingPorts (columnSum e K) K a b c r (u-6) ∧
          wordPrefix (columnSum e K) 4 = [15,2+9*a,6+9*b,u-6+9*c] ∧
          ∃ f H, Canonical (orbit 196 (t-2)) f H ∧ H = K ∧
            nextWidth (columnSum f H) H = K ∧
            (∀ i, i < K → nextColumns (columnSum f H) H i = columnSum e K i) ∧
            DecimalDigits.carry (columnSum f H) H = 0 ∧
            wordPrefix (columnSum f H) 4 =
              [7,11+4*a,10*a+2+5*b,10*(1-b)+(u-6+9*c-a)/2]))

/-- Only the first growing bit in the nongrowing-first arm is strengthened. -/
theorem refine_six_eight_eight_first_bit_history
    (t L u : Nat) (d : Nat → Nat)
    (ht : 6 ≤ t) (hL : 5 ≤ L)
    (history : SixEightEightTwoStepHistory u t L d) :
    FirstBitSixEightEightTwoStepHistory u t L d := by
  obtain ⟨hu,e,K,he,hwidth,hcols,hchoice⟩ := history
  refine ⟨hu,e,K,he,hwidth,hcols,?_⟩
  rcases hchoice with hN | hG
  · obtain ⟨ho,hK,hE,hl3,hl4,hr4,
      f,H,hf,hH,hfwidth,hfcols,hfo,a,b,c,r,hports,hF⟩ := hN
    have ha1 := actual_twelve_first_growing_bit_one (t-2) H a b (u/2-3+9*c) f
      (by omega) (by omega) hports.1 hports.2.1 hf hF
    exact Or.inl ⟨ho,hK,hE,hl3,hl4,hr4,
      f,H,hf,hH,hfwidth,hfcols,hfo,a,b,c,r,hports,hF,ha1⟩
  · exact Or.inr hG

theorem actual_six_eight_eight_first_bit_history
    (t L u : Nat) (d : Nat → Nat)
    (ht : 6 ≤ t) (hL : 4 ≤ L) (hu : u = 9 ∨ u = 14)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [6,8,8,u]) :
    FirstBitSixEightEightTwoStepHistory u t L d := by
  have hLfive := six_eight_eight_width u L (columnSum d L)
    hu hL (canonical_admissible _ _ _ hd) hp
  apply refine_six_eight_eight_first_bit_history t L u d ht hLfive
  exact actual_six_eight_eight_two_step_history t L u d (by omega) hL hu hd hp
def FirstBitTerminalSixStepHistory (w t L : Nat) (d : Nat → Nat) : Prop :=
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
              FirstBitSixEightEightTwoStepHistory u (t-4) N h


/-- Every earlier witness and both original carry4 alternatives survive the first-bit restriction. -/
theorem refine_terminal_six_step_first_bit_history
    (w t L : Nat) (d : Nat → Nat)
    (ht : 10 ≤ t) (hL : 5 ≤ L)
    (history : TerminalSixStepHistory w t L d) :
    FirstBitTerminalSixStepHistory w t L d := by
  obtain ⟨e,K,he,hKeq,hewidth,hecols,heo,hE,
    f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
    g,J,hg,hJeq,hgwidth,hgcols,hgo,p,hpbit,hG,hl3,hl4,hr3,hr4,hpone,
    h,N,hh,hNeq,hhwidth,hhcols,hho,u,hu,hU,hh3,hhrev3,hhrev4,hcases,hprevious⟩ := history
  have hNfive := six_eight_eight_width u N (columnSum h N)
    hu (by omega) (canonical_admissible _ _ _ hh) hU
  have hearlier := refine_six_eight_eight_first_bit_history (t-4) N u h
    (by omega) hNfive hprevious
  exact ⟨e,K,he,hKeq,hewidth,hecols,heo,hE,
    f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
    g,J,hg,hJeq,hgwidth,hgcols,hgo,p,hpbit,hG,hl3,hl4,hr3,hr4,hpone,
    h,N,hh,hNeq,hhwidth,hhcols,hho,u,hu,hU,hh3,hhrev3,hhrev4,hcases,hearlier⟩

theorem actual_terminal_first_bit_history
    (t L w : Nat) (d : Nat → Nat)
    (ht : 10 ≤ t) (hL : 4 ≤ L) (hw : w ≤ 1)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [14,3,3,12+w]) :
    FirstBitTerminalSixStepHistory w t L d := by
  have hLfive := fourteen_terminal_width w L (columnSum d L)
    hw hL (canonical_admissible _ _ _ hd) hp
  apply refine_terminal_six_step_first_bit_history w t L d ht hLfive
  exact actual_terminal_six_step_history t L w d (by omega) hL hw hd hp

def FirstBitTerminalBranchGrowingHistory
    (v w c t L : Nat) (d : Nat → Nat) : Prop :=
  c = 1 ∧ v = 0 ∧
    ∃ r, wordPrefix (columnSum d L) 4 = [14,3,3,12+w] ∧
      BranchGrowingFourth 0 w 1 0 (12+w) 1 r ∧ FirstBitTerminalSixStepHistory w t L d

theorem refine_terminal_branch_first_bit_history
    (v w c t L : Nat) (d : Nat → Nat)
    (hw : w ≤ 1) (ht : 10 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (history : AlternatingTerminalBranchGrowingHistory v w c t L d) :
    FirstBitTerminalBranchGrowingHistory v w c t L d := by
  obtain ⟨hc,hv,r,hp,hterminal,hprevious⟩ := history
  have hLfive := fourteen_terminal_width w L (columnSum d L)
    hw hL (canonical_admissible _ _ _ hd) hp
  have hnew := refine_terminal_six_step_first_bit_history w t L d
    ht hLfive hprevious
  exact ⟨hc,hv,r,hp,hterminal,hnew⟩

theorem actual_both_ports_first_bit_terminal_history
    (v w c t L : Nat) (d : Nat → Nat)
    (hw : w ≤ 1) (ht : 10 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hs : BothPortsBranchGrowingSources v w c (wordPrefix (columnSum d L) 4)) :
    FirstBitTerminalBranchGrowingHistory v w c t L d := by
  apply refine_terminal_branch_first_bit_history v w c t L d hw ht hL hd
  exact actual_both_ports_alternating_terminal_history v w c t L d
    hw (by omega) hL hd hs

def FirstBitTerminalNongrowingBranchHistory (a b c v w t L : Nat) (d : Nat → Nat) : Prop :=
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
      a = 1 ∧ b = 1 ∧ FirstBitTerminalBranchGrowingHistory v w c (t-1) K e))

theorem refine_nongrowing_branch_first_bit_history
    (a b c v w t L : Nat) (d : Nat → Nat)
    (hw : w ≤ 1) (ht : 11 ≤ t) (hL : 5 ≤ L)
    (history : AlternatingTerminalNongrowingBranchHistory a b c v w t L d) :
    FirstBitTerminalNongrowingBranchHistory a b c v w t L d := by
  obtain ⟨e,K,he,hwidth,hcols,hchoice⟩ := history
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  rcases hchoice with hN | hG
  · exact Or.inl hN
  · obtain ⟨ho,hK,ha,hb,hprevious⟩ := hG
    have hnew := refine_terminal_branch_first_bit_history v w c (t-1) K e
      hw (by omega) (by omega) he hprevious
    exact Or.inr ⟨ho,hK,ha,hb,hnew⟩

theorem actual_five_three_plus_first_bit_history
    (a b c v w t L : Nat) (d : Nat → Nat)
    (ha : a < 2) (hb : b < 2) (hc : c < 2)
    (hv : v ≤ 1) (hw : w ≤ 1) (ht : 11 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 =
      [5,3+5*a,10*(1-a)+(3+v+9*b)/2,
        10*((3+v+9*b)%2)+(3+a+2*v+w+9*c)/2]) :
    FirstBitTerminalNongrowingBranchHistory a b c v w t L d := by
  have hLfive := five_three_plus_width a b c v w L (columnSum d L)
    ha hb hc hv hw hL (canonical_admissible _ _ _ hd) hp
  apply refine_nongrowing_branch_first_bit_history a b c v w t L d hw ht hLfive
  exact actual_five_three_plus_alternating_history a b c v w t L d
    ha hb hc hv hw (by omega) hL hd hp

def FirstBitTerminalRefinedNextPredecessorHistory (a b c v w t L : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
    nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    ((DecimalDigits.carry (columnSum e K) K = 0 ∧ K = L ∧
      wordPrefix (columnSum e K) 4 =
        [5,3+5*a,10*(1-a)+(3+v+9*b)/2,
          10*((3+v+9*b)%2)+(3+a+2*v+w+9*c)/2] ∧
      FirstBitTerminalNongrowingBranchHistory a b c v w (t-1) K e) ∨
     (DecimalDigits.carry (columnSum e K) K = 1 ∧ K+1 = L ∧
      a = 0 ∧ b = 1 ∧ NextGrowingSources v w c (wordPrefix (columnSum e K) 4)))

theorem refine_next_first_bit_history
    (a b c v w t L : Nat) (d : Nat → Nat)
    (ha : a < 2) (hb : b < 2) (hc : c < 2)
    (hv : v ≤ 1) (hw : w ≤ 1) (ht : 12 ≤ t) (hL : 4 ≤ L)
    (history : AlternatingTerminalRefinedNextPredecessorHistory a b c v w t L d) :
    FirstBitTerminalRefinedNextPredecessorHistory a b c v w t L d := by
  obtain ⟨e,K,he,hwidth,hcols,hchoice⟩ := history
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  rcases hchoice with hN | hG
  · obtain ⟨ho,hK,hsource,hprevious⟩ := hN
    have hKfive := five_three_plus_width a b c v w K (columnSum e K)
      ha hb hc hv hw (by omega) (canonical_admissible _ _ _ he) hsource
    have hnext := refine_nongrowing_branch_first_bit_history a b c v w (t-1) K e
      hw (by omega) hKfive hprevious
    exact Or.inl ⟨ho,hK,hsource,hnext⟩
  · exact Or.inr hG

def FirstBitTerminalZeroPortThirdGrowingNongrowingHistory (t L : Nat) (d : Nat → Nat) (r z : Nat) : Prop :=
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
                      FirstBitTerminalRefinedNextPredecessorHistory a b c v w (t-7) R l) ∨
         (DecimalDigits.carry (columnSum g J) J = 0 ∧ J = H ∧
          wordPrefix (columnSum g J) 5 = [1,5,7,5+r,10+(5+5*r+3*z)/2] ∧
          r = 0 ∧ z = 0))


theorem refine_third_growing_first_bit_history
    (t L : Nat) (d : Nat → Nat) (r z : Nat)
    (ht : 19 ≤ t) (hL : 6 ≤ L)
    (history : AlternatingTerminalZeroPortThirdGrowingNongrowingHistory t L d r z) :
    FirstBitTerminalZeroPortThirdGrowingNongrowingHistory t L d r z := by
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
    have hnext := refine_next_first_bit_history a b c v w (t-7) R l
      ha hb hc (by omega) (by omega) (by omega) hR hprevious
    exact Or.inl ⟨hgo,hJeq,v,w,k,hv,hw,hk,hGprefix,
      h,N,hh,hNeq,hhwidth,hhcols,hho,hHprefix,hbound,
      i,P,hi,hPeq,hiwidth,hicols,hio,hI,
      j,Q,hj,hQeq,hjwidth,hjcols,hjo,hT,
      l,R,hl,hReq,hlwidth,hlcols,hlo,a,b,c,ha,hb,hc,hU,hnext⟩
  · exact Or.inr hN

theorem actual_zero_ports_third_growing_first_bit_history
    (t L : Nat) (d : Nat → Nat) (r z : Nat)
    (ht : 19 ≤ t) (hL : 6 ≤ L) (hr : r ≤ 1) (hz : z ≤ 1)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [10,3,0,8+9*r,5+9*z]) :
    FirstBitTerminalZeroPortThirdGrowingNongrowingHistory t L d r z := by
  apply refine_third_growing_first_bit_history t L d r z ht hL
  exact actual_zero_ports_third_growing_alternating_history t L d r z
    (by omega) hL hr hz hd hp

theorem actual_nine_thirteen_bzero_third_growing_first_bit_history
    (t L : Nat) (d : Nat → Nat)
    (ht : 23 ≤ t) (hL : 7 ≤ L)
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
                FirstBitTerminalZeroPortThirdGrowingNongrowingHistory (t-4) N h r z))) := by
  obtain ⟨e,K,he,hwidth,hcols,hchoice⟩ :=
    actual_nine_thirteen_bzero_third_growing_alternating_history t L d
      (by omega) hL hd hp
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  rcases hchoice with hG | hN
  · exact Or.inl hG
  · obtain ⟨heo,hKeq,hE,f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
      g,J,hg,hJeq,hgwidth,hgcols,hgo,hGprefix,
      h,N,hh,hNeq,hhwidth,hhcols,hho,r,z,hr,hz,hV,htail⟩ := hN
    have hrefined := refine_third_growing_first_bit_history (t-4) N h r z
      (by omega) (by omega) htail
    exact Or.inr ⟨heo,hKeq,hE,f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
      g,J,hg,hJeq,hgwidth,hgcols,hgo,hGprefix,
      h,N,hh,hNeq,hhwidth,hhcols,hho,r,z,hr,hz,hV,hrefined⟩

#print axioms one_ten_small_growing_impossible
#print axioms three_zero_five_plus_nongrowing_source
#print axioms six_zero_eleven_plus_nongrowing_source
#print axioms twelve_one_three_plus_nongrowing_source
#print axioms actual_one_ten_small_impossible
#print axioms actual_three_zero_five_plus_impossible
#print axioms actual_six_zero_eleven_plus_impossible
#print axioms actual_twelve_one_three_plus_impossible
#print axioms actual_twelve_first_growing_bit_one
#print axioms refine_six_eight_eight_first_bit_history
#print axioms actual_six_eight_eight_first_bit_history
#print axioms refine_terminal_six_step_first_bit_history
#print axioms actual_terminal_first_bit_history
#print axioms refine_terminal_branch_first_bit_history
#print axioms actual_both_ports_first_bit_terminal_history
#print axioms refine_nongrowing_branch_first_bit_history
#print axioms actual_five_three_plus_first_bit_history
#print axioms refine_next_first_bit_history
#print axioms refine_third_growing_first_bit_history
#print axioms actual_zero_ports_third_growing_first_bit_history
#print axioms actual_nine_thirteen_bzero_third_growing_first_bit_history

end Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortAlternatingFirstBitRestriction
