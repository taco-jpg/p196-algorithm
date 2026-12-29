import P196.Actual196TwoFourteenPZeroAOneFiveFiveThree

/-!
The p=1 escape group from the SAME [1,5,10+j,14] band.
This source concerns the actual row with prefix
[10,13,6+j+9*u,8-j+9*r]. It does not exclude the whole band.
All returned NG rows keep the exact chosen canonical witnesses and full maps.
The direct import is already native checked; this new source is NEVER STARTED.
-/
namespace Actual196BandP1EscapeRestriction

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

-- Exact private donor: FiveFiveThree d7a83fdf, no new donor proof credit.
private theorem ten_head_growing_four_frame
    (a b c : Nat) (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 4 ≤ K)
    (ho : DecimalDigits.carry q K = 1)
    (hp : wordPrefix (nextColumns q K) 4 = [10,a,b,c]) :
    q 0 = 9 ∧ OverflowTail [a,b,c] (segment q 1 3) 9 0 1 := by
  have htail := actual_overflowTail q K 1 3 ha (by decide) (by omega) ho
  have hidx : K-1+1 = K := by omega
  rw [Nat.sub_self,hidx,ho] at htail
  change OverflowTail (segment (nextColumns q K) 1 3) (segment q 1 3)
    (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
  have hhead := congrArg (fun s : List Nat => s.headD 0) hp
  change nextColumns q K 0 = 10 at hhead
  have hemit := folded_emission_overflow q K 0 ha.1 ho
  have hout : nextColumns q K 0 = 1 + SevenColumn.lowDigit (q 0) 0 := by
    simpa only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false,ho,
      DecimalDigits.carry,SevenColumn.lowDigit,Nat.add_comm] using hemit
  have hq0 : q 0 < 19 := by have h := ha.2.2.1 0 ha.1; omega
  have hzero : q 0 = 9 := by
    change nextColumns q K 0 = 1+(q 0)%10 at hout
    have hdiv := Nat.mod_add_div (q 0) 10
    omega
  have hrest := congrArg List.tail hp
  change segment (nextColumns q K) 1 3 = [a,b,c] at hrest
  rw [hrest,hzero] at htail
  change OverflowTail [a,b,c] (segment q 1 3) 9 0 1 at htail
  exact ⟨hzero,htail⟩

private theorem ten_thirteen_forward_nongrowing
    (v w : Nat) (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 4 ≤ K)
    (hp : wordPrefix (nextColumns q K) 4 = [10,13,v,w]) :
    DecimalDigits.carry q K = 0 := by
  by_cases ho : DecimalDigits.carry q K = 0
  · exact ho
  · have hb := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K = 1 := by omega
    obtain ⟨_hhead,htail⟩ := ten_head_growing_four_frame 13 v w q K ha hK ho1 hp
    obtain ⟨a,z,_s1,_hs1,_ha,hz,hy,hv,_tail1⟩ := overflow_uncons htail
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy hv
    omega

-- The five-six-sixteen predecessor proof already used these balance interfaces.
private theorem five_six_high_growing_impossible
    (v w : Nat) (hv : 12 ≤ v) (s : List Nat)
    (h : OverflowTail [6,v,w] s 14 1 1) : False := by
  obtain ⟨a,z,_s1,_hs1,ha,hz,hy1,hv1,tail1⟩ := overflow_uncons h
  obtain ⟨b,u,_s2,_hs2,_hb,hu,hy2,hv2,_tail2⟩ := overflow_uncons tail1
  obtain ⟨heq,hlow⟩ := growing_source_balance 5 1 1 a z u
    (by decide) (by decide) (by decide) ha hz hu hy1 hv1 hy2
  rw [hlow,heq] at hv2
  rw [heq] at hy2
  have hbound := growing_output_bounds 1 z v b u hz hu hy2 hv2
  omega

private theorem five_six_high_forward_nongrowing
    (v w : Nat) (hv : 12 ≤ v) (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 4 ≤ K)
    (hp : wordPrefix (nextColumns q K) 4 = [5,6,v,w]) :
    DecimalDigits.carry q K = 0 :=
  short_forward_nongrowing 5 [6,v,w] (by decide) (by decide)
    (five_six_high_growing_impossible v w hv) q K ha
    (by change 4 ≤ K; exact hK) hp

-- Existing two-thirteen arithmetic, now instantiated at a four-column relation.
private theorem two_thirteen_growing_impossible
    (v w : Nat) (s : List Nat)
    (h : OverflowTail [13,v,w] s 11 1 1) : False := by
  obtain ⟨a,z,_s1,_hs1,_ha,hz,hy,hv,_tail1⟩ := overflow_uncons h
  have hbound := growing_output_bounds 2 1 13 a z (by decide) hz hy hv
  omega

private theorem two_thirteen_forward_nongrowing
    (v w : Nat) (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 4 ≤ K)
    (hp : wordPrefix (nextColumns q K) 4 = [2,13,v,w]) :
    DecimalDigits.carry q K = 0 :=
  short_forward_nongrowing 2 [13,v,w] (by decide) (by decide)
    (two_thirteen_growing_impossible v w) q K ha
    (by change 4 ≤ K; exact hK) hp

private theorem one_six_thirteen_small_growing_impossible
    (v : Nat) (hv : v < 7) (s : List Nat)
    (h : OverflowTail [6,13,v] s 10 1 1) : False := by
  obtain ⟨a,z,_s1,_hs1,ha,hz,hy1,hv1,tail1⟩ := overflow_uncons h
  obtain ⟨b,w,_s2,_hs2,hb,hw,hy2,hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨c,u,_s3,_hs3,_hc,hu,hy3,hv3,_tail3⟩ := overflow_uncons tail2
  obtain ⟨heq1,hlow1⟩ := growing_source_balance 1 5 1 a z w
    (by decide) (by decide) (by decide) ha hz hw hy1 hv1 hy2
  rw [hlow1,heq1] at hv2
  rw [heq1] at hy2
  obtain ⟨heq2,hlow2⟩ := growing_source_balance 5 8 z b w u
    (by decide) (by decide) hz hb hw hu hy2 hv2 hy3
  rw [hlow1,hlow2,heq2] at hv3
  rw [heq2] at hy3
  have hbound := growing_output_bounds 8 w v c u hw hu hy3 hv3
  omega

private theorem one_six_fourteen_small_growing_impossible
    (v : Nat) (hv : v < 8) (s : List Nat)
    (h : OverflowTail [6,14,v] s 10 1 1) : False := by
  obtain ⟨a,z,_s1,_hs1,ha,hz,hy1,hv1,tail1⟩ := overflow_uncons h
  obtain ⟨b,w,_s2,_hs2,hb,hw,hy2,hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨c,u,_s3,_hs3,_hc,hu,hy3,hv3,_tail3⟩ := overflow_uncons tail2
  obtain ⟨heq1,hlow1⟩ := growing_source_balance 1 5 1 a z w
    (by decide) (by decide) (by decide) ha hz hw hy1 hv1 hy2
  rw [hlow1,heq1] at hv2
  rw [heq1] at hy2
  rw [hlow1] at hv3
  change (5+9*z+w)/10 = z at hy2
  change 14 = (b+z)%10 + (5+9*z+w)%10 at hv2
  change (b+u)/10 = w at hy3
  change v = (c+(b+z)/10)%10 + (b+u)%10 at hv3
  have hbit : z = 0 ∨ z = 1 := by omega
  have hwbit : w = 0 ∨ w = 1 := by omega
  rcases hbit with rfl | rfl <;>
    rcases hwbit with rfl | rfl <;> omega

private theorem actual_one_six_dead_four
    (t L a b : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [1,6,a,b])
    (hdead : ∀ s, OverflowTail [6,a,b] s 10 1 1 → False) : False := by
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
  have hz := short_forward_nongrowing 1 [6,a,b] (by decide) (by decide)
    hdead q K ha (by change 4 ≤ K; omega) hip
  omega

theorem actual_one_six_thirteen_small_impossible
    (t L v : Nat) (d : Nat → Nat) (hL : 5 ≤ L) (hv : v < 7)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [1,6,13,v]) : False :=
  actual_one_six_dead_four t L 13 v d hL hd hp
    (one_six_thirteen_small_growing_impossible v hv)

theorem actual_one_six_fourteen_small_impossible
    (t L v : Nat) (d : Nat → Nat) (hL : 5 ≤ L) (hv : v < 8)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [1,6,14,v]) : False :=
  actual_one_six_dead_four t L 14 v d hL hd hp
    (one_six_fourteen_small_growing_impossible v hv)

private theorem five_six_thirteen_nongrowing_source
    (w : Nat) (hw : w ≤ 17) (s : List Nat)
    (h : NoOverflow [5,6,13,w] s 0 0) :
    ∃ v, v ≤ 8 ∧ s = [2,13,6,v] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ :=
    nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ :=
    nongrowing_inverse_unique (5) a0 (0) (0) z0
      (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 2 := by simpa using heq0
  have hz0eq : z0 = 1 := by simpa using hport0
  rw [hlow0,hz0eq] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ :=
    nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ :=
    nongrowing_inverse_unique (6) a1 (0) (1) z1
      (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 13 := by simpa using heq1
  have hz1eq : z1 = 0 := by simpa using hport1
  rw [hlow1,hz1eq] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ :=
    nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ :=
    nongrowing_inverse_unique (13) a2 (1) (0) z2
      (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 6 := by simpa using heq2
  have hz2eq : z2 = 0 := by simpa using hport2
  rw [hlow2,hz2eq] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ :=
    nongrowing_uncons tail2
  have hb : a3 ≤ 8 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3
    omega
  cases tail3
  exact ⟨a3,hb,by rw [hs0,hs1,hs2,hs3,h0,h1,h2]⟩

private theorem two_thirteen_six_nongrowing_source
    (v : Nat) (hv : v ≤ 8) (s : List Nat)
    (h : NoOverflow [2,13,6,v] s 0 0) :
    ∃ w, w ≤ 3 ∧ s = [1,6,13,w] := by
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
    nongrowing_inverse_unique (13) a1 (0) (0) z1
      (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 6 := by simpa using heq1
  have hz1eq : z1 = 1 := by simpa using hport1
  rw [hlow1,hz1eq] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ :=
    nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ :=
    nongrowing_inverse_unique (6) a2 (0) (1) z2
      (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 13 := by simpa using heq2
  have hz2eq : z2 = 0 := by simpa using hport2
  rw [hlow2,hz2eq] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ :=
    nongrowing_uncons tail2
  have hb : a3 ≤ 3 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3
    omega
  cases tail3
  exact ⟨a3,hb,by rw [hs0,hs1,hs2,hs3,h0,h1,h2]⟩

private theorem two_thirteen_eight_nongrowing_source
    (v : Nat) (hv : v ≤ 16) (s : List Nat)
    (h : NoOverflow [2,13,8,v] s 0 0) :
    ∃ w, (w < 8 ∨ (v = 9 ∧ w = 9)) ∧ s = [1,6,14,w] := by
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
    nongrowing_inverse_unique (13) a1 (0) (0) z1
      (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 6 := by simpa using heq1
  have hz1eq : z1 = 1 := by simpa using hport1
  rw [hlow1,hz1eq] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ :=
    nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ :=
    nongrowing_inverse_unique (8) a2 (0) (1) z2
      (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 14 := by simpa using heq2
  have hz2eq : z2 = 0 := by simpa using hport2
  rw [hlow2,hz2eq] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ :=
    nongrowing_uncons tail2
  have hb : a3 < 8 ∨ (v = 9 ∧ a3 = 9) := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3
    omega
  cases tail3
  exact ⟨a3,hb,by rw [hs0,hs1,hs2,hs3,h0,h1,h2]⟩

theorem actual_two_thirteen_six_small_impossible
    (t L v : Nat) (d : Nat → Nat) (hL : 5 ≤ L) (hv : v ≤ 8)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [2,13,6,v]) : False := by
  obtain ⟨e,K,he,hKL,_hw,_hcols,_ho,hno⟩ :=
    actual_nongrowing_four_relation t L 2 13 6 v d hL hd hp
      (two_thirteen_forward_nongrowing 6 v)
  obtain ⟨w,hwb,hs⟩ := two_thirteen_six_nongrowing_source v hv _ hno
  exact actual_one_six_thirteen_small_impossible (t-1) K w e
    (by omega) (by omega) he hs

theorem actual_five_six_thirteen_small_impossible
    (t L w : Nat) (d : Nat → Nat) (hL : 5 ≤ L) (hw : w ≤ 17)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [5,6,13,w]) : False := by
  obtain ⟨e,K,he,hKL,_hw,_hcols,_ho,hno⟩ :=
    actual_nongrowing_four_relation t L 5 6 13 w d hL hd hp
      (five_six_high_forward_nongrowing 13 w (by decide))
  obtain ⟨v,hvb,hs⟩ := five_six_thirteen_nongrowing_source w hw _ hno
  exact actual_two_thirteen_six_small_impossible (t-1) K v e
    (by omega) hvb he hs

theorem actual_two_thirteen_eight_bounded_history
    (t L v : Nat) (d : Nat → Nat) (hL : 5 ≤ L) (hv : v ≤ 16)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [2,13,8,v]) :
    v = 9 ∧ ∃ e K,
      SameNongrowingFourStep t L d e K [2,13,8,9] [1,6,14,9] := by
  obtain ⟨e,K,he,hKL,hw,hcols,ho,hno⟩ :=
    actual_nongrowing_four_relation t L 2 13 8 v d hL hd hp
      (two_thirteen_forward_nongrowing 8 v)
  obtain ⟨w,hcases,hs⟩ := two_thirteen_eight_nongrowing_source v hv _ hno
  rcases hcases with hsmall | ⟨hv9,hw9⟩
  · exact False.elim (actual_one_six_fourteen_small_impossible
      (t-1) K w e (by omega) hsmall he hs)
  · have hp9 : wordPrefix (columnSum d L) 4 = [2,13,8,9] := by
      simpa [hv9] using hp
    have hs9 : wordPrefix (columnSum e K) 4 = [1,6,14,9] := by
      simpa [hw9] using hs
    have hno9 : NoOverflow [2,13,8,9] (wordPrefix (columnSum e K) 4) 0 0 := by
      simpa [hv9] using hno
    exact ⟨hv9,e,K,he,hKL,hw,hcols,ho,hp9,hs9,hno9⟩

private theorem five_six_seventeen_nongrowing_source
    (w : Nat) (s : List Nat) (h : NoOverflow [5,6,17,w] s 0 0) :
    ∃ v, v ≤ 9 ∧ s = [2,13,8,v] ∧ (v = 9 → w = 18) := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ :=
    nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ :=
    nongrowing_inverse_unique (5) a0 (0) (0) z0
      (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 2 := by simpa using heq0
  have hz0eq : z0 = 1 := by simpa using hport0
  rw [hlow0,hz0eq] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ :=
    nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ :=
    nongrowing_inverse_unique (6) a1 (0) (1) z1
      (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 13 := by simpa using heq1
  have hz1eq : z1 = 0 := by simpa using hport1
  rw [hlow1,hz1eq] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ :=
    nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ :=
    nongrowing_inverse_unique (17) a2 (1) (0) z2
      (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 8 := by simpa using heq2
  have hz2eq : z2 = 0 := by simpa using hport2
  rw [hlow2,hz2eq] at tail2
  obtain ⟨a3,z3,_s4,hs3,_ha3,hz3,hy3,hv3,tail3⟩ :=
    nongrowing_uncons tail2
  have hb : a3 ≤ 9 := by
    simp only [SevenColumn.carry] at hy3
    omega
  have hlast : a3 = 9 → w = 18 := by
    intro ha9
    simp only [ha9,SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3
    omega
  cases tail3
  exact ⟨a3,hb,by rw [hs0,hs1,hs2,hs3,h0,h1,h2],hlast⟩

private theorem five_six_eighteen_nongrowing_source
    (w : Nat) (hw : w ≤ 7) (s : List Nat)
    (h : NoOverflow [5,6,18,w] s 0 0) :
    ∃ v, 10 ≤ v ∧ v ≤ 13 ∧ s = [2,13,8,v] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ :=
    nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ :=
    nongrowing_inverse_unique (5) a0 (0) (0) z0
      (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 2 := by simpa using heq0
  have hz0eq : z0 = 1 := by simpa using hport0
  rw [hlow0,hz0eq] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ :=
    nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ :=
    nongrowing_inverse_unique (6) a1 (0) (1) z1
      (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 13 := by simpa using heq1
  have hz1eq : z1 = 0 := by simpa using hport1
  rw [hlow1,hz1eq] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ :=
    nongrowing_uncons tail1
  have h2 : a2 = 8 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2
    omega
  have hz2eq : z2 = 1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2
    omega
  have hlow2 : SevenColumn.carry a2 1 = 0 := by
    simp [h2,SevenColumn.carry]
  rw [hlow2,hz2eq] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ :=
    nongrowing_uncons tail2
  have hb : 10 ≤ a3 ∧ a3 ≤ 13 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3
    constructor <;> omega
  cases tail3
  exact ⟨a3,hb.1,hb.2,by rw [hs0,hs1,hs2,hs3,h0,h1,h2]⟩

def FiveSixSeventeenHistory (t L : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K, SameNongrowingFourStep t L d e K [5,6,17,18] [2,13,8,9] ∧
    ∃ f H, SameNongrowingFourStep (t-1) K e f H [2,13,8,9] [1,6,14,9]

theorem actual_five_six_seventeen_history
    (t L w : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [5,6,17,w]) :
    w = 18 ∧ FiveSixSeventeenHistory t L d := by
  obtain ⟨e,K,he,hKL,hw,hcols,ho,hno⟩ :=
    actual_nongrowing_four_relation t L 5 6 17 w d hL hd hp
      (five_six_high_forward_nongrowing 17 w (by decide))
  obtain ⟨v,hvb,hs,hlast⟩ := five_six_seventeen_nongrowing_source w _ hno
  obtain ⟨hv9,f,H,hstep⟩ := actual_two_thirteen_eight_bounded_history
    (t-1) K v e (by omega) (by omega) he hs
  have hw18 := hlast hv9
  have hp18 : wordPrefix (columnSum d L) 4 = [5,6,17,18] := by
    simpa [hw18] using hp
  have hs9 : wordPrefix (columnSum e K) 4 = [2,13,8,9] := by
    simpa [hv9] using hs
  have hno18 : NoOverflow [5,6,17,18] (wordPrefix (columnSum e K) 4) 0 0 := by
    simpa [hw18] using hno
  exact ⟨hw18,e,K,⟨he,hKL,hw,hcols,ho,hp18,hs9,hno18⟩,f,H,hstep⟩

theorem actual_five_six_eighteen_small_impossible
    (t L w : Nat) (d : Nat → Nat) (hL : 5 ≤ L) (hw : w ≤ 7)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [5,6,18,w]) : False := by
  obtain ⟨e,K,he,hKL,_hw,_hcols,_ho,hno⟩ :=
    actual_nongrowing_four_relation t L 5 6 18 w d hL hd hp
      (five_six_high_forward_nongrowing 18 w (by decide))
  obtain ⟨v,hvlo,hvhi,hs⟩ := five_six_eighteen_nongrowing_source w hw _ hno
  obtain ⟨hv9,_f,_H,_hstep⟩ := actual_two_thirteen_eight_bounded_history
    (t-1) K v e (by omega) (by omega) he hs
  omega

private theorem ten_thirteen_band_nongrowing_sources
    (j u r : Nat) (hj : j < 2) (hu : u < 2) (hr : r < 2)
    (s : List Nat)
    (h : NoOverflow [10,13,6+j+9*u,8-j+9*r] s 0 0) :
    ∃ v w, s = [5,6,v,w] ∧
      ((u = 0 ∧ v = 13 ∧ w ≤ 17) ∨
       (j = 0 ∧ u = 1 ∧ v = 17 ∧ w = 13+5*r) ∨
       (j = 1 ∧ u = 1 ∧ v = 18 ∧ w = 3+4*r)) := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ :=
    nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ :=
    nongrowing_inverse_unique (10) a0 (0) (0) z0
      (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 5 := by simpa using heq0
  have hz0eq : z0 = 0 := by simpa using hport0
  rw [hlow0,hz0eq] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ :=
    nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ :=
    nongrowing_inverse_unique (13) a1 (0) (0) z1
      (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 6 := by simpa using heq1
  have hz1eq : z1 = 1 := by simpa using hport1
  rw [hlow1,hz1eq] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ :=
    nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ :=
    nongrowing_inverse_unique (6+j+9*u) a2 0 1 z2
      (by omega) (by omega) (by omega) ha2 (by decide) hz2 hy2 hv2
  rw [hlow2] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ :=
    nongrowing_uncons tail2
  obtain ⟨heq3,_hport3,_hlow3⟩ :=
    nongrowing_inverse_unique (8-j+9*r) a3 1 z2 z3
      (by omega) (by omega) (by omega) ha3 (by decide) hz3 hy3 hv3
  have hcases :
      (u = 0 ∧ a2 = 13 ∧ a3 ≤ 17) ∨
      (j = 0 ∧ u = 1 ∧ a2 = 17 ∧ a3 = 13+5*r) ∨
      (j = 1 ∧ u = 1 ∧ a2 = 18 ∧ a3 = 3+4*r) := by
    have hjc : j = 0 ∨ j = 1 := by omega
    have huc : u = 0 ∨ u = 1 := by omega
    have hrc : r = 0 ∨ r = 1 := by omega
    rcases hjc with rfl | rfl <;>
      rcases huc with rfl | rfl <;>
      rcases hrc with rfl | rfl
    · have h2 : a2 = 13 := by simpa using heq2
      have hz2eq : z2 = 0 := by simpa using hport2
      have h3 : a3 = 3 := by simpa [hz2eq] using heq3
      exact Or.inl ⟨rfl,h2,by omega⟩
    · have h2 : a2 = 13 := by simpa using heq2
      have hz2eq : z2 = 0 := by simpa using hport2
      have h3 : a3 = 8 := by simpa [hz2eq] using heq3
      exact Or.inl ⟨rfl,h2,by omega⟩
    · have h2 : a2 = 17 := by simpa using heq2
      have hz2eq : z2 = 1 := by simpa using hport2
      have h3 : a3 = 13 := by simpa [hz2eq] using heq3
      exact Or.inr (Or.inl ⟨rfl,rfl,h2,by simpa using h3⟩)
    · have h2 : a2 = 17 := by simpa using heq2
      have hz2eq : z2 = 1 := by simpa using hport2
      have h3 : a3 = 18 := by simpa [hz2eq] using heq3
      exact Or.inr (Or.inl ⟨rfl,rfl,h2,by simpa using h3⟩)
    · have h2 : a2 = 13 := by simpa using heq2
      have hz2eq : z2 = 1 := by simpa using hport2
      have h3 : a3 = 13 := by simpa [hz2eq] using heq3
      exact Or.inl ⟨rfl,h2,by omega⟩
    · have h2 : a2 = 13 := by simpa using heq2
      have hz2eq : z2 = 1 := by simpa using hport2
      have h3 : a3 = 17 := by simpa [hz2eq] using heq3
      exact Or.inl ⟨rfl,h2,by omega⟩
    · have h2 : a2 = 18 := by simpa using heq2
      have hz2eq : z2 = 0 := by simpa using hport2
      have h3 : a3 = 3 := by simpa [hz2eq] using heq3
      exact Or.inr (Or.inr ⟨rfl,rfl,h2,by simpa using h3⟩)
    · have h2 : a2 = 18 := by simpa using heq2
      have hz2eq : z2 = 0 := by simpa using hport2
      have h3 : a3 = 7 := by simpa [hz2eq] using heq3
      exact Or.inr (Or.inr ⟨rfl,rfl,h2,by simpa using h3⟩)
  cases tail3
  exact ⟨a2,a3,by rw [hs0,hs1,hs2,hs3,h0,h1],hcases⟩

def BandP1SurvivorHistory (t L : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K, SameNongrowingFourStep t L d e K [10,13,15,17] [5,6,17,18] ∧
    FiveSixSeventeenHistory (t-1) K e

/-- Seven p=1 escape prefixes are excluded; the source-nine survivor is retained. -/
theorem actual_ten_thirteen_band_restriction
    (t L j u r : Nat) (d : Nat → Nat)
    (hL : 5 ≤ L) (hj : j < 2) (hu : u < 2) (hr : r < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [10,13,6+j+9*u,8-j+9*r]) :
    j = 0 ∧ u = 1 ∧ r = 1 ∧ BandP1SurvivorHistory t L d := by
  obtain ⟨e,K,he,hKL,hw,hcols,ho,hno⟩ :=
    actual_nongrowing_four_relation t L 10 13 (6+j+9*u) (8-j+9*r) d hL hd hp
      (ten_thirteen_forward_nongrowing (6+j+9*u) (8-j+9*r))
  obtain ⟨v,w,hs,hcases⟩ :=
    ten_thirteen_band_nongrowing_sources j u r hj hu hr _ hno
  rcases hcases with ⟨_hu0,hv13,hwb⟩ | ⟨hj0,hu1,hv17,hwbit⟩ | ⟨_hj1,_hu1,hv18,hwbit⟩
  · have hs13 : wordPrefix (columnSum e K) 4 = [5,6,13,w] := by
      simpa [hv13] using hs
    exact False.elim (actual_five_six_thirteen_small_impossible
      (t-1) K w e (by omega) hwb he hs13)
  · have hs17 : wordPrefix (columnSum e K) 4 = [5,6,17,w] := by
      simpa [hv17] using hs
    obtain ⟨hw18,htail⟩ := actual_five_six_seventeen_history
      (t-1) K w e (by omega) he hs17
    have hr1 : r = 1 := by omega
    have hp0 : wordPrefix (columnSum d L) 4 = [10,13,15,17] := by
      simpa [hj0,hu1,hr1] using hp
    have hs0 : wordPrefix (columnSum e K) 4 = [5,6,17,18] := by
      simpa [hw18] using hs17
    have hn0 : NoOverflow [10,13,15,17] (wordPrefix (columnSum e K) 4) 0 0 := by
      simpa [hj0,hu1,hr1] using hno
    exact ⟨hj0,hu1,hr1,e,K,⟨he,hKL,hw,hcols,ho,hp0,hs0,hn0⟩,htail⟩
  · have hs18 : wordPrefix (columnSum e K) 4 = [5,6,18,w] := by
      simpa [hv18] using hs
    exact False.elim (actual_five_six_eighteen_small_impossible
      (t-1) K w e (by omega) (by omega) he hs18)

#print axioms actual_one_six_thirteen_small_impossible
#print axioms actual_one_six_fourteen_small_impossible
#print axioms actual_two_thirteen_six_small_impossible
#print axioms actual_five_six_thirteen_small_impossible
#print axioms actual_two_thirteen_eight_bounded_history
#print axioms actual_five_six_seventeen_history
#print axioms actual_five_six_eighteen_small_impossible
#print axioms actual_ten_thirteen_band_restriction

end Actual196BandP1EscapeRestriction
