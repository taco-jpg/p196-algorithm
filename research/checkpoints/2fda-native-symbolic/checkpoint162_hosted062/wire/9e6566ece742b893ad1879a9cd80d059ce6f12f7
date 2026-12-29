import P196.Actual196TenNineSixIncomingModes

/-!
The actual [10,9,6,2+9*r] family has a forced growing predecessor.
Its same canonical source has prefix [9,9,16,u] with u at least three.
All forward columns and exact widths are retained. The result is conditional
on the displayed actual prefix and does not claim resolution of decimal196.
Private constructor and prefix utilities are attributed inherited copies.
This source is pending independent review and strict Lean execution.
-/
namespace Actual196TenNineSixGrowingMode

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowReturnObstruction
open Actual196BSecondNongrowingRootOneLowFourStepMode
open Actual196TenNineSixIncomingModes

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

private theorem first_three_of_four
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

/- Reflection excludes the only width which would shorten a four-column source. -/

/-- At head one, a first tail output cannot exceed ten. -/
theorem one_sixteen_two_growing_impossible
    (s : List Nat) (h : OverflowTail [16,2] s 10 1 1) : False := by
  obtain ⟨a,z,_r,_hs,_ha,hz,_hy,hv,_tail⟩ := overflow_uncons h
  have hmod := Nat.mod_lt (a+1) (by decide : 0 < 10)
  simp only [SevenColumn.lowDigit] at hv
  omega

theorem actual_one_sixteen_two_impossible
    (t L : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [1,16,2]) : False := by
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
  have hz := short_forward_nongrowing 1 [16,2] (by decide) (by decide)
    one_sixteen_two_growing_impossible q K ha (by change 3 ≤ K; omega) hip
  omega

/-- The same next reverse carry forces source eighteen before output five. -/
theorem three_twelve_five_growing_impossible
    (s : List Nat) (h : OverflowTail [12,5] s 12 1 1) : False := by
  obtain ⟨a,z,_r,_hs,ha,hz,_hy,hv,tail⟩ := overflow_uncons h
  obtain ⟨_b,w,_r2,_hs2,_hb,hw,hy2,hv2,_tail2⟩ := overflow_uncons tail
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
    change 5 = (_b+1)%10+(18+w)%10 at hv2
    have hwCases : w = 0 ∨ w = 1 := by omega
    rcases hwCases with hw0 | hw1
    · rw [hw0] at hv2
      change 5 = (_b+1)%10+8 at hv2
      omega
    · rw [hw1] at hv2
      change 5 = (_b+1)%10+9 at hv2
      omega

theorem seven_four_eleven_growing_impossible
    (s : List Nat) (h : OverflowTail [4,11] s 16 1 1) : False := by
  obtain ⟨a,z,_r,_hs,_ha,hz,hy,hv,_tail⟩ := overflow_uncons h
  have hb := growing_output_bounds 7 1 4 a z (by decide) hz hy hv
  omega

/-- This broadens the earlier zero-fourth-column obstruction to a prefix of length three. -/
theorem two_twelve_six_growing_impossible
    (s : List Nat) (h : OverflowTail [12,6] s 11 1 1) : False := by
  obtain ⟨a,z,_r,_hs,_ha,hz,_hy,hv,_tail⟩ := overflow_uncons h
  have hmod := Nat.mod_lt (a+1) (by decide : 0 < 10)
  simp only [SevenColumn.lowDigit] at hv
  omega

theorem three_twelve_five_nongrowing_source
    (s : List Nat) (h : NoOverflow [3,12,5] s 0 0) :
    s = [1,16,2] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hzport0,hlow0⟩ := nongrowing_inverse_unique 3 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 1 := by simpa using heq0
  have hport0 : z0 = 1 := by simpa using hzport0
  rw [hlow0,hport0] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hzport1,hlow1⟩ := nongrowing_inverse_unique 12 a1 0 1 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 16 := by simpa using heq1
  have hport1 : z1 = 0 := by simpa using hzport1
  rw [hlow1,hport1] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,_hzport2,_hlow2⟩ := nongrowing_inverse_unique 5 a2 1 0 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 2 := by simpa using heq2
  cases tail2
  rw [hs0,hs1,hs2,h0,h1,h2]

theorem seven_four_eleven_nongrowing_source
    (s : List Nat) (h : NoOverflow [7,4,11] s 0 0) :
    s = [3,12,5] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hzport0,hlow0⟩ := nongrowing_inverse_unique 7 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 3 := by simpa using heq0
  have hport0 : z0 = 1 := by simpa using hzport0
  rw [hlow0,hport0] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hzport1,hlow1⟩ := nongrowing_inverse_unique 4 a1 0 1 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 12 := by simpa using heq1
  have hport1 : z1 = 0 := by simpa using hzport1
  rw [hlow1,hport1] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,_hzport2,_hlow2⟩ := nongrowing_inverse_unique 11 a2 1 0 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 5 := by simpa using heq2
  cases tail2
  rw [hs0,hs1,hs2,h0,h1,h2]

theorem fourteen_nine_three_nongrowing_source
    (s : List Nat) (h : NoOverflow [14,9,3] s 0 0) :
    s = [7,4,11] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hzport0,hlow0⟩ := nongrowing_inverse_unique 14 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 7 := by simpa using heq0
  have hport0 : z0 = 0 := by simpa using hzport0
  rw [hlow0,hport0] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨h1,hport1,hlow1⟩ := nine_zero_ports a1 z1 ha1 hz1 hy1 hv1
  rw [hlow1,hport1] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,_hzport2,_hlow2⟩ := nongrowing_inverse_unique 3 a2 0 1 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 11 := by simpa using heq2
  cases tail2
  rw [hs0,hs1,hs2,h0,h1,h2]

theorem two_twelve_six_nongrowing_source
    (s : List Nat) (h : NoOverflow [2,12,6] s 0 0) :
    s = [1,6,3] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hzport0,hlow0⟩ := nongrowing_inverse_unique 2 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 1 := by simpa using heq0
  have hport0 : z0 = 0 := by simpa using hzport0
  rw [hlow0,hport0] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hzport1,hlow1⟩ := nongrowing_inverse_unique 12 a1 0 0 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 6 := by simpa using heq1
  have hport1 : z1 = 0 := by simpa using hzport1
  rw [hlow1,hport1] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,_hzport2,_hlow2⟩ := nongrowing_inverse_unique 6 a2 0 0 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 3 := by simpa using heq2
  cases tail2
  rw [hs0,hs1,hs2,h0,h1,h2]

theorem five_four_thirteen_nongrowing_source
    (s : List Nat) (h : NoOverflow [5,4,13] s 0 0) :
    s = [2,12,6] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hzport0,hlow0⟩ := nongrowing_inverse_unique 5 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 2 := by simpa using heq0
  have hport0 : z0 = 1 := by simpa using hzport0
  rw [hlow0,hport0] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hzport1,hlow1⟩ := nongrowing_inverse_unique 4 a1 0 1 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 12 := by simpa using heq1
  have hport1 : z1 = 0 := by simpa using hzport1
  rw [hlow1,hport1] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,_hzport2,_hlow2⟩ := nongrowing_inverse_unique 13 a2 1 0 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 6 := by simpa using heq2
  cases tail2
  rw [hs0,hs1,hs2,h0,h1,h2]

theorem ten_nine_six_nongrowing_source
    (s : List Nat) (h : NoOverflow [10,9,6] s 0 0) :
    s = [5,4,13] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hzport0,hlow0⟩ := nongrowing_inverse_unique 10 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 5 := by simpa using heq0
  have hport0 : z0 = 0 := by simpa using hzport0
  rw [hlow0,hport0] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨h1,hport1,hlow1⟩ := nine_zero_ports a1 z1 ha1 hz1 hy1 hv1
  rw [hlow1,hport1] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,_hzport2,_hlow2⟩ := nongrowing_inverse_unique 6 a2 0 1 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 13 := by simpa using heq2
  cases tail2
  rw [hs0,hs1,hs2,h0,h1,h2]

theorem actual_three_twelve_five_impossible
    (t L : Nat) (d : Nat → Nat)
    (ht : 2 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [3,12,5]) : False := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 3 ≤ K := by omega
  have hip := (image_three q K L d (by omega) hcols).trans hp
  have ho := short_forward_nongrowing 3 [12,5] (by decide) (by decide)
    three_twelve_five_growing_impossible q K ha (by change 3 ≤ K; omega) hip
  have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_prefix q K 3 [3,12,5] ha hK ho hip
  have hsource := three_twelve_five_nongrowing_source _ hno
  exact actual_one_sixteen_two_impossible (t-1) K e (by omega) (by omega) he hsource

theorem actual_seven_four_eleven_impossible
    (t L : Nat) (d : Nat → Nat)
    (ht : 3 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [7,4,11]) : False := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 3 ≤ K := by omega
  have hip := (image_three q K L d (by omega) hcols).trans hp
  have ho := short_forward_nongrowing 7 [4,11] (by decide) (by decide)
    seven_four_eleven_growing_impossible q K ha (by change 3 ≤ K; omega) hip
  have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_prefix q K 3 [7,4,11] ha hK ho hip
  have hsource := seven_four_eleven_nongrowing_source _ hno
  exact actual_three_twelve_five_impossible (t-1) K e (by omega) (by omega) he hsource

theorem actual_fourteen_nine_three_impossible
    (t L : Nat) (d : Nat → Nat)
    (ht : 4 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [14,9,3]) : False := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 3 ≤ K := by omega
  have hip := (image_three q K L d (by omega) hcols).trans hp
  have hhead := congrArg (fun s : List Nat => s.headD 0) hip
  change nextColumns q K 0 = 14 at hhead
  have ho : DecimalDigits.carry q K = 0 := by
    by_cases hzero : DecimalDigits.carry q K = 0
    · exact hzero
    · have hb := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
      have ho1 : DecimalDigits.carry q K = 1 := by omega
      have hemit := folded_emission_overflow q K 0 ha.1 ho1
      have houter : nextColumns q K 0 = 1 + SevenColumn.lowDigit (q 0) 0 := by
        simpa only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false,ho1,
          DecimalDigits.carry,SevenColumn.lowDigit,Nat.add_comm] using hemit
      simp only [SevenColumn.lowDigit] at houter
      omega
  have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_prefix q K 3 [14,9,3] ha hK ho hip
  have hsource := fourteen_nine_three_nongrowing_source _ hno
  exact actual_seven_four_eleven_impossible (t-1) K e (by omega) (by omega) he hsource

theorem actual_two_twelve_six_impossible
    (t L : Nat) (d : Nat → Nat)
    (ht : 2 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [2,12,6]) : False := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 3 ≤ K := by omega
  have hip := (image_three q K L d (by omega) hcols).trans hp
  have ho := short_forward_nongrowing 2 [12,6] (by decide) (by decide)
    two_twelve_six_growing_impossible q K ha (by change 3 ≤ K; omega) hip
  have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_prefix q K 3 [2,12,6] ha hK ho hip
  have hsource := two_twelve_six_nongrowing_source _ hno
  exact actual_one_six_three_impossible (t-1) K e (by omega) (by omega) he hsource

/-- The final outer carry is retained even though only three columns are requested. -/
theorem five_four_thirteen_growing_source
    (s : List Nat) (h : OverflowTail [4,13] s 14 1 1) :
    s = [9,3] := by
  obtain ⟨a,z,_s1,hs0,ha,hz,hy,hv,tail⟩ := overflow_uncons h
  obtain ⟨_hpone,hzzero,ha9,hlow⟩ := growing_minus_one_balance
    5 1 a z (by decide) (by decide) ha hz hy hv
  rw [hlow,ha9,hzzero] at tail
  obtain ⟨b,w,_s2,hs1,hb,hw,hy2,hv2,tail2⟩ := overflow_uncons tail
  obtain ⟨v,hvbit,hreverse⟩ := tail2.outer_carry
  have hb3 : b = 3 := by
    simp only [SevenColumn.carry] at hy2 hreverse
    simp only [SevenColumn.lowDigit] at hv2
    omega
  cases tail2
  rw [hs0,hs1,ha9,hb3]

private theorem five_four_thirteen_forward_growing_source
    (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 3 ≤ K)
    (ho : DecimalDigits.carry q K = 1)
    (hp : wordPrefix (nextColumns q K) 3 = [5,4,13]) :
    wordPrefix q 3 = [14,9,3] := by
  have htail := actual_overflowTail q K 1 2 ha (by decide) (by omega) ho
  have hidx : K-1+1 = K := by omega
  rw [Nat.sub_self,hidx,ho] at htail
  change OverflowTail (segment (nextColumns q K) 1 2)
    (segment q 1 2) (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
  have hhead := congrArg (fun s : List Nat => s.headD 0) hp
  change nextColumns q K 0 = 5 at hhead
  have hemit := folded_emission_overflow q K 0 ha.1 ho
  have hout : nextColumns q K 0 = 1 + SevenColumn.lowDigit (q 0) 0 := by
    simpa only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false,ho,
      DecimalDigits.carry,SevenColumn.lowDigit,Nat.add_comm] using hemit
  have houter : 5 = 1 + SevenColumn.lowDigit (q 0) 0 := hhead.symm.trans hout
  have hq0 : q 0 < 19 := by
    have hh := ha.2.2.1 0 ha.1
    omega
  obtain ⟨z,hz,hy⟩ := htail.outer_carry
  obtain ⟨_hv,heq⟩ := overflowFirst_eq hq0 hz hy houter
  have hzero : q 0 = 14 := by
    change 14 = q 0 at heq
    exact heq.symm
  have hrest := congrArg List.tail hp
  change segment (nextColumns q K) 1 2 = [4,13] at hrest
  rw [hrest,hzero] at htail
  change OverflowTail [4,13] (segment q 1 2) 14 1 1 at htail
  have hs := five_four_thirteen_growing_source _ htail
  change q 0 :: segment q 1 2 = [14,9,3]
  rw [hzero,hs]

private theorem width_five_of_unequal_middle_three
    (q : Nat → Nat) (L a b c : Nat)
    (ha : Admissible L q) (hL : 4 ≤ L)
    (hp : wordPrefix q 3 = [a,b,c]) (hne : b ≠ c) : 5 ≤ L := by
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hp
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) hp
  change q 1 = b at h1
  change q 2 = c at h2
  by_cases h4 : L = 4
  · have hr := ha.2.2.2.1 1 (by omega)
    have heq : q 1 = q 2 := by simpa only [h4] using hr
    omega
  · omega

/-- Both actual incoming modes are impossible; the fourth coefficient is unrestricted. -/
theorem actual_five_four_thirteen_impossible
    (t L : Nat) (d : Nat → Nat)
    (ht : 5 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [5,4,13]) : False := by
  have hL5 := width_five_of_unequal_middle_three (columnSum d L) L 5 4 13
    (canonical_admissible _ _ _ hd) hL hp (by decide)
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 4 ≤ K := by omega
  have hip := (image_three q K L d (by omega) hcols).trans hp
  by_cases ho : DecimalDigits.carry q K = 0
  · have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
    have hno := nongrowing_prefix q K 3 [5,4,13] ha (by omega) ho hip
    have hsource := five_four_thirteen_nongrowing_source _ hno
    exact actual_two_twelve_six_impossible (t-1) K e (by omega) (by omega) he hsource
  · have hb := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K = 1 := by omega
    have hsource := five_four_thirteen_forward_growing_source q K ha (by omega) ho1 hip
    exact actual_fourteen_nine_three_impossible (t-1) K e (by omega) hK he hsource

/-- The same three growing constructors force the final source coefficient positive. -/
theorem ten_nine_six_growing_source
    (r : Nat) (hr : r < 2) (s : List Nat)
    (h : OverflowTail [9,6,2+9*r] s 9 0 1) :
    r = 1 ∧ ∃ u, 3 ≤ u ∧ s = [9,16,u] := by
  obtain ⟨a,z,_s1,hs0,ha,hz,hy,hv,tail⟩ := overflow_uncons h
  have hfirst : a = 9 ∧ z = 1 := by
    simp only [SevenColumn.carry] at hy
    simp only [SevenColumn.lowDigit] at hv
    omega
  rw [hfirst.1,hfirst.2] at tail
  change OverflowTail [6,2+9*r] _s1 9 0 1 at tail
  obtain ⟨b,w,_s2,hs1,hb,hw,hy2,hv2,tail2⟩ := overflow_uncons tail
  obtain ⟨c,v,_s3,hs2,hc,hvbit,hy3,hv3,tail3⟩ := overflow_uncons tail2
  have hsecond : b = 16 ∧ w = 1 := by
    simp only [SevenColumn.carry] at hy2 hy3
    simp only [SevenColumn.lowDigit] at hv2
    omega
  rw [hsecond.1] at hv3
  change 2+9*r = lowDigit c 1 + lowDigit 16 v at hv3
  have hrone : r = 1 := by
    simp only [SevenColumn.lowDigit] at hv3
    omega
  have hcpos : 3 ≤ c := by
    simp only [SevenColumn.lowDigit] at hv3
    omega
  refine ⟨hrone,c,hcpos,?_⟩
  cases tail3
  rw [hs0,hs1,hs2,hfirst.1,hsecond.1]

theorem ten_nine_six_forward_growing_source
    (q : Nat → Nat) (K r : Nat)
    (ha : Admissible K q) (hK : 4 ≤ K) (hr : r < 2)
    (ho : DecimalDigits.carry q K = 1)
    (hp : wordPrefix (nextColumns q K) 4 = [10,9,6,2+9*r]) :
    r = 1 ∧ ∃ u, 3 ≤ u ∧ wordPrefix q 4 = [9,9,16,u] := by
  have htail := actual_overflowTail q K 1 3 ha (by decide) (by omega) ho
  have hidx : K-1+1 = K := by omega
  rw [Nat.sub_self,hidx,ho] at htail
  change OverflowTail (segment (nextColumns q K) 1 3)
    (segment q 1 3) (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
  have hhead := congrArg (fun s : List Nat => s.headD 0) hp
  change nextColumns q K 0 = 10 at hhead
  have hemit := folded_emission_overflow q K 0 ha.1 ho
  have hout : nextColumns q K 0 = 1 + SevenColumn.lowDigit (q 0) 0 := by
    simpa only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false,ho,
      DecimalDigits.carry,SevenColumn.lowDigit,Nat.add_comm] using hemit
  have houter : 10 = 1 + SevenColumn.lowDigit (q 0) 0 := hhead.symm.trans hout
  have hq0 : q 0 < 19 := by
    have hh := ha.2.2.1 0 ha.1
    omega
  obtain ⟨z,hz,hy⟩ := htail.outer_carry
  obtain ⟨_hv,heq⟩ := overflowFirst_eq hq0 hz hy houter
  have hzero : q 0 = 9 := by
    change 9 = q 0 at heq
    exact heq.symm
  have hrest := congrArg List.tail hp
  change segment (nextColumns q K) 1 3 = [9,6,2+9*r] at hrest
  rw [hrest,hzero] at htail
  change OverflowTail [9,6,2+9*r] (segment q 1 3) 9 0 1 at htail
  obtain ⟨hrone,u,hu,hs⟩ := ten_nine_six_growing_source r hr _ htail
  refine ⟨hrone,u,hu,?_⟩
  change q 0 :: segment q 1 3 = [9,9,16,u]
  rw [hzero,hs]

/-- Retain the same actual older row, exact width and every forward column.
The fourth source coefficient is an actual column, not a detached carry guess. -/
theorem actual_ten_nine_six_growing_predecessor
    (t L r : Nat) (d : Nat → Nat)
    (ht : 6 ≤ t) (hL : 4 ≤ L) (hr : r < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [10,9,6,2+9*r]) :
    r = 1 ∧ ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 1 ∧
      K+1 = L ∧ 5 ≤ K ∧
      ∃ u, 3 ≤ u ∧ wordPrefix (columnSum e K) 4 = [9,9,16,u] := by
  have hp3 := first_three_of_four (columnSum d L) 10 9 6 (2+9*r) hp
  have hL5 := width_five_of_unequal_middle_three (columnSum d L) L 10 9 6
    (canonical_admissible _ _ _ hd) hL hp3 (by decide)
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 4 ≤ K := by omega
  have hip := (image_four q K L d hL hcols).trans hp
  have hip3 := first_three_of_four (nextColumns q K) 10 9 6 (2+9*r) hip
  have ho1 : DecimalDigits.carry q K = 1 := by
    by_cases ho : DecimalDigits.carry q K = 0
    · have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
      have hno := nongrowing_prefix q K 3 [10,9,6] ha (by omega) ho hip3
      have hsource := ten_nine_six_nongrowing_source _ hno
      exact False.elim (actual_five_four_thirteen_impossible
        (t-1) K e (by omega) (by omega) he hsource)
    · have hb := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
      omega
  have hKeq : K+1 = L := by simpa [nextWidth,ho1] using hwidth
  obtain ⟨hrone,u,hu,hsource⟩ := ten_nine_six_forward_growing_source q K r ha hK hr ho1 hip
  have hsource3 := first_three_of_four q 9 9 16 u hsource
  have hK5 := width_five_of_unequal_middle_three q K 9 9 16 ha hK hsource3 (by decide)
  exact ⟨hrone,e,K,he,hwidth,hcols,ho1,hKeq,hK5,u,hu,hsource⟩

#print axioms one_sixteen_two_growing_impossible
#print axioms actual_one_sixteen_two_impossible
#print axioms three_twelve_five_growing_impossible
#print axioms seven_four_eleven_growing_impossible
#print axioms two_twelve_six_growing_impossible
#print axioms three_twelve_five_nongrowing_source
#print axioms seven_four_eleven_nongrowing_source
#print axioms fourteen_nine_three_nongrowing_source
#print axioms two_twelve_six_nongrowing_source
#print axioms five_four_thirteen_nongrowing_source
#print axioms ten_nine_six_nongrowing_source
#print axioms actual_three_twelve_five_impossible
#print axioms actual_seven_four_eleven_impossible
#print axioms actual_fourteen_nine_three_impossible
#print axioms actual_two_twelve_six_impossible
#print axioms five_four_thirteen_growing_source
#print axioms actual_five_four_thirteen_impossible
#print axioms ten_nine_six_growing_source
#print axioms ten_nine_six_forward_growing_source
#print axioms actual_ten_nine_six_growing_predecessor

end Actual196TenNineSixGrowingMode
