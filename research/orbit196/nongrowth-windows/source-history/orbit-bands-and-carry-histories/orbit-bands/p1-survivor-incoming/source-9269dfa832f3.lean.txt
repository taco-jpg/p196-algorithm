import P196.Actual196BandP1EscapeRestriction

/-!
Further actual ancestry of the surviving p=1 band escape.
The imported BandP1 source is source-only pending, with its exact current pin
retained in the author closure. This file has never been executed.
Every predecessor is the SAME chosen canonical row with the full nextColumns map.
The exceptional [10,5,9,0] arm is retained; no whole-band exclusion is asserted.
-/
namespace Actual196BandP1SurvivorIncoming

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneLowFourStepMode
open Actual196BandP1EscapeRestriction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

-- Exact private donor from FiveFiveThree d7a83fdf; zero new donor proof credit.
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

private theorem ten_high_forward_nongrowing
    (v w x : Nat) (hv : 10 ≤ v) (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 4 ≤ K)
    (hp : wordPrefix (nextColumns q K) 4 = [10,v,w,x]) :
    DecimalDigits.carry q K = 0 := by
  by_cases ho : DecimalDigits.carry q K = 0
  · exact ho
  · have hb := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K = 1 := by omega
    obtain ⟨_hhead,htail⟩ := ten_head_growing_four_frame v w x q K ha hK ho1 hp
    obtain ⟨a,z,_s1,_hs1,_ha,hz,hy,hemit,_tail1⟩ := overflow_uncons htail
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy hemit
    omega

private theorem two_thirteen_forward_nongrowing
    (v w : Nat) (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 4 ≤ K)
    (hp : wordPrefix (nextColumns q K) 4 = [2,13,v,w]) :
    DecimalDigits.carry q K = 0 := by
  apply short_forward_nongrowing 2 [13,v,w] (by decide) (by decide) ?_
    q K ha (by change 4 ≤ K; exact hK) hp
  intro s h
  obtain ⟨a,z,_s1,_hs1,_ha,hz,hy,hv,_tail1⟩ := overflow_uncons h
  have hb := growing_output_bounds 2 1 13 a z (by decide) hz hy hv
  omega

private theorem one_six_seventeen_growing_impossible
    (v : Nat) (s : List Nat)
    (h : OverflowTail [6,17,v] s 10 1 1) : False := by
  obtain ⟨a,z,_s1,_hs1,ha,hz,hy1,hv1,tail1⟩ := overflow_uncons h
  obtain ⟨b,w,_s2,_hs2,_hb,hw,hy2,hv2,_tail2⟩ := overflow_uncons tail1
  obtain ⟨heq,hlow⟩ := growing_source_balance 1 5 1 a z w
    (by decide) (by decide) (by decide) ha hz hw hy1 hv1 hy2
  rw [hlow,heq] at hv2
  rw [heq] at hy2
  have hb := growing_output_bounds 5 z 17 b w hz hw hy2 hv2
  omega

theorem actual_one_six_seventeen_impossible
    (t L v : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [1,6,17,v]) : False := by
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
  obtain ⟨_hq0,htail⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.growing_four_frame
      1 6 17 v (by decide) (by decide) q K ha (by omega) ho hip
  exact one_six_seventeen_growing_impossible v _ htail

private theorem two_thirteen_fourteen_one_nongrowing_source
    (s : List Nat) (h : NoOverflow [2,13,14,1] s 0 0) :
    s = [1,6,17,0] := by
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
    nongrowing_inverse_unique (14) a2 (0) (1) z2
      (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 17 := by simpa using heq2
  have hz2eq : z2 = 0 := by simpa using hport2
  rw [hlow2,hz2eq] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ :=
    nongrowing_uncons tail2
  obtain ⟨heq3,_hport3,_hlow3⟩ :=
    nongrowing_inverse_unique (1) a3 (1) (0) z3
      (by decide) (by decide) (by decide) ha3 (by decide) hz3 hy3 hv3
  have h3 : a3 = 0 := by simpa using heq3
  cases tail3
  rw [hs0,hs1,hs2,hs3,h0,h1,h2,h3]

theorem actual_two_thirteen_fourteen_one_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [2,13,14,1]) : False := by
  obtain ⟨e,K,he,hKL,_hw,_hcols,_ho,hno⟩ :=
    actual_nongrowing_four_relation t L 2 13 14 1 d hL hd hp
      (two_thirteen_forward_nongrowing 14 1)
  have hs := two_thirteen_fourteen_one_nongrowing_source _ hno
  exact actual_one_six_seventeen_impossible (t-1) K 0 e (by omega) he hs

private theorem five_seven_nine_small_growing_impossible
    (r : Nat) (hr : r < 2) (s : List Nat)
    (h : OverflowTail [7,9,4*r] s 14 1 1) : False := by
  obtain ⟨a,z,_s1,_hs1,ha,hz,hy1,hv1,tail1⟩ := overflow_uncons h
  obtain ⟨b,w,_s2,_hs2,hb,hw,hy2,hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨c,u,_s3,_hs3,_hc,hu,hy3,hv3,_tail3⟩ := overflow_uncons tail2
  obtain ⟨heq1,hlow1⟩ := growing_source_balance 5 2 1 a z w
    (by decide) (by decide) (by decide) ha hz hw hy1 hv1 hy2
  rw [hlow1,heq1] at hv2
  rw [heq1] at hy2
  obtain ⟨heq2,hlow2⟩ := growing_source_balance 2 7 z b w u
    (by decide) (by decide) hz hb hw hu hy2 hv2 hy3
  rw [hlow1,hlow2,heq2] at hv3
  rw [heq2] at hy3
  have hbnd := growing_output_bounds 7 w (4*r) c u hw hu hy3 hv3
  omega

private theorem five_seven_nine_small_nongrowing_source
    (r : Nat) (hr : r < 2) (s : List Nat)
    (h : NoOverflow [5,7,9,4*r] s 0 0) :
    r = 1 ∧ s = [2,13,14,1] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ :=
    nongrowing_inverse_unique 5 a0 0 0 z0
      (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 2 := by simpa using heq0
  have hz0eq : z0 = 1 := by simpa using hport0
  rw [hlow0,hz0eq] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ :=
    nongrowing_inverse_unique 7 a1 0 1 z1
      (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 13 := by simpa using heq1
  have hz1eq : z1 = 1 := by simpa using hport1
  rw [hlow1,hz1eq] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  have hcases2 : a2 = 14 ∧ z2 = 0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2
    omega
  obtain ⟨h2,hz2eq⟩ := hcases2
  have hlow2 : SevenColumn.carry a2 1 = 1 := by simp [h2,SevenColumn.carry]
  rw [hlow2,hz2eq] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  have hcases3 : r = 1 ∧ a3 = 1 := by
    have hr' : r = 0 ∨ r = 1 := by omega
    rcases hr' with rfl | rfl <;>
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3 <;> omega
  obtain ⟨hr1,h3⟩ := hcases3
  cases tail3
  exact ⟨hr1,by rw [hs0,hs1,hs2,hs3,h0,h1,h2,h3]⟩

theorem actual_five_seven_nine_small_impossible
    (t L r : Nat) (d : Nat → Nat) (hL : 5 ≤ L) (hr : r < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [5,7,9,4*r]) : False := by
  have hmode : ∀ q K, Admissible K q → 4 ≤ K →
      wordPrefix (nextColumns q K) 4 = [5,7,9,4*r] →
      DecimalDigits.carry q K = 0 := by
    intro q K ha hK hq
    exact short_forward_nongrowing 5 [7,9,4*r] (by decide) (by decide)
      (five_seven_nine_small_growing_impossible r hr) q K ha
      (by change 4 ≤ K; exact hK) hq
  obtain ⟨e,K,he,hKL,_hw,_hcols,_ho,hno⟩ :=
    actual_nongrowing_four_relation t L 5 7 9 (4*r) d hL hd hp hmode
  obtain ⟨_hr1,hs⟩ := five_seven_nine_small_nongrowing_source r hr _ hno
  exact actual_two_thirteen_fourteen_one_impossible (t-1) K e (by omega) he hs

private theorem ten_fourteen_eighteen_small_nongrowing_source
    (r : Nat) (hr : r < 2) (s : List Nat)
    (h : NoOverflow [10,14,18,9*r] s 0 0) :
    s = [5,7,9,4*r] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ :=
    nongrowing_inverse_unique 10 a0 0 0 z0
      (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 5 := by simpa using heq0
  have hz0eq : z0 = 0 := by simpa using hport0
  rw [hlow0,hz0eq] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ :=
    nongrowing_inverse_unique 14 a1 0 0 z1
      (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 7 := by simpa using heq1
  have hz1eq : z1 = 0 := by simpa using hport1
  rw [hlow1,hz1eq] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  have hcases2 : a2 = 9 ∧ z2 = 0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2
    omega
  obtain ⟨h2,hz2eq⟩ := hcases2
  have hlow2 : SevenColumn.carry a2 0 = 0 := by simp [h2,SevenColumn.carry]
  rw [hlow2,hz2eq] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  have h3 : a3 = 4*r := by
    have hr' : r = 0 ∨ r = 1 := by omega
    rcases hr' with rfl | rfl <;>
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3 <;> omega
  cases tail3
  rw [hs0,hs1,hs2,hs3,h0,h1,h2,h3]

theorem actual_ten_fourteen_eighteen_small_impossible
    (t L r : Nat) (d : Nat → Nat) (hL : 5 ≤ L) (hr : r < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [10,14,18,9*r]) : False := by
  obtain ⟨e,K,he,hKL,_hw,_hcols,_ho,hno⟩ :=
    actual_nongrowing_four_relation t L 10 14 18 (9*r) d hL hd hp
      (ten_high_forward_nongrowing 14 18 (9*r) (by decide))
  have hs := ten_fourteen_eighteen_small_nongrowing_source r hr _ hno
  exact actual_five_seven_nine_small_impossible (t-1) K r e (by omega) hr he hs

private theorem ten_five_eighteen_growing_impossible
    (v : Nat) (s : List Nat)
    (h : OverflowTail [5,18,v] s 9 0 1) : False := by
  obtain ⟨a,z,_s1,_hs1,ha,hz,hy1,hv1,tail1⟩ := overflow_uncons h
  obtain ⟨b,w,_s2,_hs2,_hb,hw,hy2,hv2,_tail2⟩ := overflow_uncons tail1
  have hfirst : z = 1 ∧ a = 15 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 hv1 hy2
    omega
  obtain ⟨_hz1,ha15⟩ := hfirst
  rw [ha15] at hv2
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at hv2
  omega

private theorem ten_five_eighteen_nongrowing_impossible
    (v : Nat) (s : List Nat)
    (h : NoOverflow [10,5,18,v] s 0 0) : False := by
  obtain ⟨a0,z0,_s1,_hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨_heq0,hport0,hlow0⟩ :=
    nongrowing_inverse_unique 10 a0 0 0 z0
      (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have hz0eq : z0 = 0 := by simpa using hport0
  rw [hlow0,hz0eq] at tail0
  obtain ⟨a1,z1,_s2,_hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨_heq1,hport1,hlow1⟩ :=
    nongrowing_inverse_unique 5 a1 0 0 z1
      (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have hz1eq : z1 = 1 := by simpa using hport1
  rw [hlow1,hz1eq] at tail1
  obtain ⟨a2,z2,_s3,_hs2,ha2,hz2,hy2,hv2,_tail2⟩ := nongrowing_uncons tail1
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2
  omega

theorem actual_ten_five_eighteen_impossible
    (t L v : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [10,5,18,v]) : False := by
  have hmode : ∀ q K, Admissible K q → 4 ≤ K →
      wordPrefix (nextColumns q K) 4 = [10,5,18,v] →
      DecimalDigits.carry q K = 0 := by
    intro q K ha hK hq
    by_cases ho : DecimalDigits.carry q K = 0
    · exact ho
    · have hb := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
      have ho1 : DecimalDigits.carry q K = 1 := by omega
      obtain ⟨_hhead,htail⟩ := ten_head_growing_four_frame 5 18 v q K ha hK ho1 hq
      exact False.elim (ten_five_eighteen_growing_impossible v _ htail)
  obtain ⟨_e,_K,_he,_hKL,_hw,_hcols,_ho,hno⟩ :=
    actual_nongrowing_four_relation t L 10 5 18 v d hL hd hp hmode
  exact ten_five_eighteen_nongrowing_impossible v _ hno

private theorem one_six_fourteen_nine_growing_sources
    (s : List Nat) (h : OverflowTail [6,14,9] s 10 1 1) :
    s = [5,9,0] ∨ s = [5,18,0] ∨ s = [5,18,9] ∨
      s = [14,18,0] ∨ s = [14,18,9] := by
  obtain ⟨a,z,_s1,hs0,ha,hz,hy1,hv1,tail1⟩ := overflow_uncons h
  obtain ⟨b,w,_s2,hs1,hb,hw,hy2,hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨c,u,_s3,hs2,hc,hu,hy3,hv3,tail3⟩ := overflow_uncons tail2
  obtain ⟨n,hn,hterminal⟩ := tail3.outer_carry
  have hcases :
      (a = 5 ∧ b = 9 ∧ c = 0) ∨
      (a = 5 ∧ b = 18 ∧ c = 0) ∨
      (a = 5 ∧ b = 18 ∧ c = 9) ∨
      (a = 14 ∧ b = 18 ∧ c = 0) ∨
      (a = 14 ∧ b = 18 ∧ c = 9) := by
    have hz' : z = 0 ∨ z = 1 := by omega
    have hw' : w = 0 ∨ w = 1 := by omega
    have hu' : u = 0 ∨ u = 1 := by omega
    have hn' : n = 0 ∨ n = 1 := by omega
    rcases hz' with rfl | rfl <;>
      rcases hw' with rfl | rfl <;>
      rcases hu' with rfl | rfl <;>
      rcases hn' with rfl | rfl <;>
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 hv1 hy2 hv2 hy3 hv3 hterminal <;> omega
  cases tail3
  rcases hcases with ⟨ha0,hb0,hc0⟩ | ⟨ha0,hb0,hc0⟩ |
    ⟨ha0,hb0,hc0⟩ | ⟨ha0,hb0,hc0⟩ | ⟨ha0,hb0,hc0⟩ <;>
    simp [hs0,hs1,hs2,ha0,hb0,hc0]

private theorem admissible_ten_small_fourth_width
    (q : Nat → Nat) (K a b c : Nat)
    (ha : Admissible K q) (hK : 4 ≤ K) (hc : c < 10)
    (hp : wordPrefix q 4 = [10,a,b,c]) : 5 ≤ K := by
  by_cases h4 : K = 4
  · have h0 := congrArg (fun s : List Nat => s.getD 0 0) hp
    have h3 := congrArg (fun s : List Nat => s.getD 3 0) hp
    change q 0 = 10 at h0
    change q 3 = c at h3
    have hsym := ha.2.2.2.1 0 ha.1
    have hs : q 0 = q 3 := by simpa [h4] using hsym
    omega
  · omega

def OneSixFourteenNineGrowingHistory (t L : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ 5 ≤ K ∧ K+1 = L ∧
    nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K = 1 ∧
    wordPrefix (columnSum d L) 4 = [1,6,14,9] ∧
    wordPrefix (columnSum e K) 4 = [10,5,9,0] ∧
    OverflowTail [6,14,9] (segment (columnSum e K) 1 3) 10 1 1

theorem actual_one_six_fourteen_nine_growing_history
    (t L : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [1,6,14,9]) :
    OneSixFourteenNineGrowingHistory t L d := by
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
  have hK : 4 ≤ K := by omega
  have hip := (image_four q K L d (by omega) hcols).trans hp
  obtain ⟨hhead,htail⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.growing_four_frame
      1 6 14 9 (by decide) (by decide) q K ha hK ho hip
  have hcases := one_six_fourteen_nine_growing_sources _ htail
  rcases hcases with hs0 | hs0 | hs0 | hs0 | hs0
  · have hs : wordPrefix q 4 = [10,5,9,0] := by
      change q 0 :: segment q 1 3 = [10,5,9,0]
      rw [hhead,hs0]
    have hK5 := admissible_ten_small_fourth_width q K 5 9 0
      ha hK (by decide) hs
    exact ⟨e,K,he,hK5,hKL,hw,hcols,ho,hp,hs,htail⟩
  · have hs : wordPrefix q 4 = [10,5,18,0] := by
      change q 0 :: segment q 1 3 = [10,5,18,0]
      rw [hhead,hs0]
    have hK5 := admissible_ten_small_fourth_width q K 5 18 0
      ha hK (by decide) hs
    exact False.elim (actual_ten_five_eighteen_impossible
      (t-1) K 0 e hK5 he hs)
  · have hs : wordPrefix q 4 = [10,5,18,9] := by
      change q 0 :: segment q 1 3 = [10,5,18,9]
      rw [hhead,hs0]
    have hK5 := admissible_ten_small_fourth_width q K 5 18 9
      ha hK (by decide) hs
    exact False.elim (actual_ten_five_eighteen_impossible
      (t-1) K 9 e hK5 he hs)
  · have hs : wordPrefix q 4 = [10,14,18,0] := by
      change q 0 :: segment q 1 3 = [10,14,18,0]
      rw [hhead,hs0]
    have hK5 := admissible_ten_small_fourth_width q K 14 18 0
      ha hK (by decide) hs
    have hs' : wordPrefix (columnSum e K) 4 = [10,14,18,9*0] := by
      simpa using hs
    exact False.elim (actual_ten_fourteen_eighteen_small_impossible
      (t-1) K 0 e hK5 (by decide) he hs')
  · have hs : wordPrefix q 4 = [10,14,18,9] := by
      change q 0 :: segment q 1 3 = [10,14,18,9]
      rw [hhead,hs0]
    have hK5 := admissible_ten_small_fourth_width q K 14 18 9
      ha hK (by decide) hs
    have hs' : wordPrefix (columnSum e K) 4 = [10,14,18,9*1] := by
      simpa using hs
    exact False.elim (actual_ten_fourteen_eighteen_small_impossible
      (t-1) K 1 e hK5 (by decide) he hs')

private theorem ten_five_nine_zero_growing_impossible
    (s : List Nat) (h : OverflowTail [5,9,0] s 9 0 1) : False := by
  obtain ⟨a,z,_s1,_hs1,ha,hz,hy1,hv1,tail1⟩ := overflow_uncons h
  obtain ⟨b,w,_s2,_hs2,hb,hw,hy2,hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨c,u,_s3,_hs3,_hc,hu,hy3,hv3,_tail3⟩ := overflow_uncons tail2
  have hfirst : z = 1 ∧ a = 15 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 hv1 hy2
    omega
  obtain ⟨hz1,ha15⟩ := hfirst
  have haCarry : SevenColumn.carry a 0 = 1 := by simp [ha15,SevenColumn.carry]
  have hy2' : SevenColumn.carry (6+9*1) w = 1 := by
    simpa [ha15,hz1] using hy2
  have hv2' : 6+3 = lowDigit b 1 + lowDigit (6+9*1) w := by
    simpa [haCarry,ha15] using hv2
  obtain ⟨heq,hlow⟩ := growing_source_balance 6 3 1 b w u
    (by decide) (by decide) (by decide) hb hw hu hy2' hv2' hy3
  rw [haCarry,hlow,heq] at hv3
  rw [heq] at hy3
  have hbnd := growing_output_bounds 3 w 0 c u hw hu hy3 hv3
  omega

private theorem ten_five_nine_zero_forward_nongrowing
    (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 4 ≤ K)
    (hp : wordPrefix (nextColumns q K) 4 = [10,5,9,0]) :
    DecimalDigits.carry q K = 0 := by
  by_cases ho : DecimalDigits.carry q K = 0
  · exact ho
  · have hb := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K = 1 := by omega
    obtain ⟨_hhead,htail⟩ := ten_head_growing_four_frame 5 9 0 q K ha hK ho1 hp
    exact False.elim (ten_five_nine_zero_growing_impossible _ htail)

private theorem ten_five_nine_zero_nongrowing_sources
    (s : List Nat) (h : NoOverflow [10,5,9,0] s 0 0) :
    s = [5,2,9,10] ∨ s = [5,2,14,9] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ :=
    nongrowing_inverse_unique 10 a0 0 0 z0
      (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 5 := by simpa using heq0
  have hz0eq : z0 = 0 := by simpa using hport0
  rw [hlow0,hz0eq] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ :=
    nongrowing_inverse_unique 5 a1 0 0 z1
      (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 2 := by simpa using heq1
  have hz1eq : z1 = 1 := by simpa using hport1
  rw [hlow1,hz1eq] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  have hcases : (a2 = 9 ∧ a3 = 10) ∨ (a2 = 14 ∧ a3 = 9) := by
    have hz2' : z2 = 0 ∨ z2 = 1 := by omega
    have hz3' : z3 = 0 ∨ z3 = 1 := by omega
    rcases hz2' with rfl | rfl <;>
      rcases hz3' with rfl | rfl <;>
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2 hy3 hv3 <;> omega
  cases tail3
  rcases hcases with ⟨h2,h3⟩ | ⟨h2,h3⟩ <;>
    simp [hs0,hs1,hs2,hs3,h0,h1,h2,h3]

def TenFiveNineZeroNongrowingHistory (t L : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K,
    SameNongrowingFourStep t L d e K [10,5,9,0] [5,2,9,10] ∨
    SameNongrowingFourStep t L d e K [10,5,9,0] [5,2,14,9]

theorem actual_ten_five_nine_zero_nongrowing_history
    (t L : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [10,5,9,0]) :
    TenFiveNineZeroNongrowingHistory t L d := by
  obtain ⟨e,K,he,hKL,hw,hcols,ho,hno⟩ :=
    actual_nongrowing_four_relation t L 10 5 9 0 d hL hd hp
      ten_five_nine_zero_forward_nongrowing
  have hcases := ten_five_nine_zero_nongrowing_sources _ hno
  rcases hcases with hs | hs
  · exact ⟨e,K,Or.inl ⟨he,hKL,hw,hcols,ho,hp,hs,hno⟩⟩
  · exact ⟨e,K,Or.inr ⟨he,hKL,hw,hcols,ho,hp,hs,hno⟩⟩

def BandP1ExtendedHistory (t L : Nat) (d : Nat → Nat) : Prop :=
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
          TenFiveNineZeroNongrowingHistory ((((t-1)-1)-1)-1) A a

theorem actual_ten_thirteen_band_extended_history
    (t L j u r : Nat) (d : Nat → Nat)
    (hL : 5 ≤ L) (hj : j < 2) (hu : u < 2) (hr : r < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [10,13,6+j+9*u,8-j+9*r]) :
    j = 0 ∧ u = 1 ∧ r = 1 ∧ BandP1ExtendedHistory t L d := by
  obtain ⟨hj0,hu1,hr1,hprevious⟩ :=
    actual_ten_thirteen_band_restriction t L j u r d hL hj hu hr hd hp
  obtain ⟨e,K,h01,hf⟩ := hprevious
  obtain ⟨f,H,h12,g,J,h23⟩ := hf
  have hKL := h01.2.1
  have hHK := h12.2.1
  have hJH := h23.2.1
  have hg := h23.1
  have hgp := h23.2.2.2.2.2.2.1
  obtain ⟨a,A,ha,hA5,hAJ,hw,hcols,ho,hgp0,hap,htail⟩ :=
    actual_one_six_fourteen_nine_growing_history (((t-1)-1)-1) J g
      (by omega) hg hgp
  have hnext := actual_ten_five_nine_zero_nongrowing_history
    ((((t-1)-1)-1)-1) A a hA5 ha hap
  exact ⟨hj0,hu1,hr1,e,K,h01,f,H,h12,g,J,h23,
    a,A,ha,hA5,hAJ,hw,hcols,ho,hgp0,hap,htail,hnext⟩

end Actual196BandP1SurvivorIncoming

#print axioms Actual196BandP1SurvivorIncoming.actual_one_six_seventeen_impossible
#print axioms Actual196BandP1SurvivorIncoming.actual_two_thirteen_fourteen_one_impossible
#print axioms Actual196BandP1SurvivorIncoming.actual_five_seven_nine_small_impossible
#print axioms Actual196BandP1SurvivorIncoming.actual_ten_fourteen_eighteen_small_impossible
#print axioms Actual196BandP1SurvivorIncoming.actual_ten_five_eighteen_impossible
#print axioms Actual196BandP1SurvivorIncoming.actual_one_six_fourteen_nine_growing_history
#print axioms Actual196BandP1SurvivorIncoming.actual_ten_five_nine_zero_nongrowing_history
#print axioms Actual196BandP1SurvivorIncoming.actual_ten_thirteen_band_extended_history
