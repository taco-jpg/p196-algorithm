import P196.Actual196BSecondNongrowingRootOneLowFourStepMode

/-!
Actual predecessor restrictions for the low-case history endpoint.
The source establishes the r=0 obstruction for [10,9,6,2+9*r].
Only the supplied actual canonical row and its genuine predecessors are used.
Nine private structural utilities are attributed copies from HeadBit/MiddleBit;
the imported LowFourStepMode is an already accepted original Core17 input.
This source is pending independent review and strict Lean execution.
-/
namespace Actual196TenNineSixIncomingModes

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowReturnObstruction
open Actual196BSecondNongrowingRootOneLowFourStepMode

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


private theorem zero_zero_ports
    (a z : Nat) (_ha : a < 19) (hz : z < 2)
    (hy : SevenColumn.carry a z = 0)
    (hv : 0 = lowDigit a 0 + lowDigit a z) :
    a = 0 ∧ z = 0 ∧ SevenColumn.carry a 0 = 0 := by
  have hreverse := Nat.mod_add_div (a+z) 10
  have hsource := Nat.mod_add_div a 10
  simp only [SevenColumn.carry] at hy
  simp only [SevenColumn.lowDigit] at hv
  have ha0 : a = 0 := by omega
  have hz0 : z = 0 := by omega
  exact ⟨ha0,hz0,by simp [ha0,SevenColumn.carry]⟩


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

/-- The second constructor uses the same source coefficient and reverse port. -/
theorem one_six_three_growing_impossible
    (s : List Nat) (h : OverflowTail [6,3] s 10 1 1) : False := by
  obtain ⟨a,z,_s1,_hs,ha,hz,_hy,hv,tail⟩ := overflow_uncons h
  obtain ⟨_b,w,_s2,_hs2,_hb,hw,hy2,hv2,_tail2⟩ := overflow_uncons tail
  have hsource := Nat.mod_add_div (a+1) 10
  have hz_cases : z = 0 ∨ z = 1 := by omega
  rcases hz_cases with hz0 | hz1
  · rw [hz0] at hv hy2
    have ha5 : a = 5 := by
      change (a+w)/10 = 0 at hy2
      change 6 = (a+1)%10 + 0 at hv
      omega
    have hlast : 5 ≤ lowDigit a w := by
      rw [ha5]
      change 5 ≤ (5+w)%10
      omega
    omega
  · rw [hz1] at hv hy2
    have ha14 : a = 14 := by
      change (a+w)/10 = 1 at hy2
      change 6 = (a+1)%10 + 1 at hv
      omega
    have hlast : 4 ≤ lowDigit a w := by
      rw [ha14]
      change 4 ≤ (14+w)%10
      omega
    omega

/-- This is an actual-row obstruction, not a statement about a finite State certificate. -/
theorem actual_one_six_three_impossible
    (t L : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [1,6,3]) : False := by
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
  have hz := short_forward_nongrowing 1 [6,3] (by decide) (by decide)
    one_six_three_growing_impossible q K ha (by change 3 ≤ K; omega) hip
  omega

/-- The first output is at most eleven, including the source-nine boundary. -/
theorem two_twelve_six_zero_growing_impossible
    (s : List Nat) (h : OverflowTail [12,6,0] s 11 1 1) : False := by
  obtain ⟨a,z,_s1,_hs,_ha,hz,_hy,hv,_tail⟩ := overflow_uncons h
  have hmod := Nat.mod_lt (a+1) (by decide : 0 < 10)
  simp only [SevenColumn.lowDigit] at hv
  omega

/-- The following zero excludes the same source-nine reverse boundary. -/
theorem five_four_thirteen_zero_growing_impossible
    (s : List Nat) (h : OverflowTail [4,13,0] s 14 1 1) : False := by
  obtain ⟨a,z,_s1,_hs,ha,hz,hy,hv,tail⟩ := overflow_uncons h
  obtain ⟨_hpone,hzzero,ha9,hlow⟩ := growing_minus_one_balance
    5 1 a z (by decide) (by decide) ha hz hy hv
  rw [hlow,ha9,hzzero] at tail
  obtain ⟨b,w,_s2,_hs2,hb,hw,hy2,hv2,tail2⟩ := overflow_uncons tail
  obtain ⟨_c,v,_s3,_hs3,_hc,hvbit,hy3,hv3,_tail3⟩ := overflow_uncons tail2
  simp only [SevenColumn.carry] at hy2 hy3
  simp only [SevenColumn.lowDigit] at hv2 hv3
  omega

/-- The same third reverse carry forces source sixteen before the small output. -/
theorem ten_nine_six_two_growing_impossible
    (s : List Nat) (h : OverflowTail [9,6,2] s 9 0 1) : False := by
  obtain ⟨a,z,_s1,_hs,ha,hz,hy,hv,tail⟩ := overflow_uncons h
  obtain ⟨b,w,_s2,_hs2,hb,hw,hy2,hv2,tail2⟩ := overflow_uncons tail
  obtain ⟨_c,v,_s3,_hs3,_hc,hvbit,hy3,hv3,_tail3⟩ := overflow_uncons tail2
  simp only [SevenColumn.carry] at hy hy2 hy3
  simp only [SevenColumn.lowDigit,SevenColumn.carry] at hv hv2 hv3
  omega

/-- Head ten uses source nine and low carry zero, unlike heads one through nine. -/
private theorem ten_forward_nongrowing
    (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 4 ≤ K)
    (hp : wordPrefix (nextColumns q K) 4 = [10,9,6,2]) :
    DecimalDigits.carry q K = 0 := by
  by_cases ho : DecimalDigits.carry q K = 0
  · exact ho
  · have hb := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K = 1 := by omega
    have htail := actual_overflowTail q K 1 3 ha (by decide) (by omega) ho1
    have hidx : K-1+1 = K := by omega
    rw [Nat.sub_self,hidx,ho1] at htail
    change OverflowTail (segment (nextColumns q K) 1 3)
      (segment q 1 3) (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
    have hhead := congrArg (fun s : List Nat => s.headD 0) hp
    change nextColumns q K 0 = 10 at hhead
    have hemit := folded_emission_overflow q K 0 ha.1 ho1
    have hout : nextColumns q K 0 = 1 + SevenColumn.lowDigit (q 0) 0 := by
      simpa only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false,ho1,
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
    change segment (nextColumns q K) 1 3 = [9,6,2] at hrest
    rw [hrest,hzero] at htail
    change OverflowTail [9,6,2] (segment q 1 3) 9 0 1 at htail
    exact False.elim (ten_nine_six_two_growing_impossible _ htail)

theorem two_twelve_six_zero_nongrowing_source
    (s : List Nat) (h : NoOverflow [2,12,6,0] s 0 0) :
    s = [1,6,3,0] := by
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
  obtain ⟨heq2,hzport2,hlow2⟩ := nongrowing_inverse_unique 6 a2 0 0 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 3 := by simpa using heq2
  have hport2 : z2 = 0 := by simpa using hzport2
  rw [hlow2,hport2] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨h3,_hport3,_hlow3⟩ := zero_zero_ports a3 z3 ha3 hz3 hy3 hv3
  cases tail3
  rw [hs0,hs1,hs2,hs3,h0,h1,h2,h3]

theorem five_four_thirteen_zero_nongrowing_source
    (s : List Nat) (h : NoOverflow [5,4,13,0] s 0 0) :
    s = [2,12,6,0] := by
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
  obtain ⟨heq2,hzport2,hlow2⟩ := nongrowing_inverse_unique 13 a2 1 0 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 6 := by simpa using heq2
  have hport2 : z2 = 0 := by simpa using hzport2
  rw [hlow2,hport2] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨h3,_hport3,_hlow3⟩ := zero_zero_ports a3 z3 ha3 hz3 hy3 hv3
  cases tail3
  rw [hs0,hs1,hs2,hs3,h0,h1,h2,h3]

theorem ten_nine_six_two_nongrowing_source
    (s : List Nat) (h : NoOverflow [10,9,6,2] s 0 0) :
    s = [5,4,13,0] := by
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
  obtain ⟨heq2,hzport2,hlow2⟩ := nongrowing_inverse_unique 6 a2 0 1 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 13 := by simpa using heq2
  have hport2 : z2 = 0 := by simpa using hzport2
  rw [hlow2,hport2] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨heq3,_hzport3,_hlow3⟩ := nongrowing_inverse_unique 2 a3 1 0 z3
    (by decide) (by decide) (by decide) ha3 (by decide) hz3 hy3 hv3
  have h3 : a3 = 0 := by simpa using heq3
  cases tail3
  rw [hs0,hs1,hs2,hs3,h0,h1,h2,h3]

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

/-- Reflection excludes the only width which would shorten a four-column source. -/
private theorem width_five_of_unequal_outer_four
    (q : Nat → Nat) (L a b c v : Nat)
    (ha : Admissible L q) (hL : 4 ≤ L)
    (hp : wordPrefix q 4 = [a,b,c,v]) (hne : a ≠ v) : 5 ≤ L := by
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hp
  have h3 := congrArg (fun s : List Nat => s.getD 3 0) hp
  change q 0 = a at h0
  change q 3 = v at h3
  by_cases h4 : L = 4
  · have hr := ha.2.2.2.1 0 (by omega)
    have heq : q 0 = q 3 := by simpa only [h4] using hr
    omega
  · omega

theorem actual_two_twelve_six_zero_impossible
    (t L : Nat) (d : Nat → Nat)
    (ht : 2 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [2,12,6,0]) : False := by
  have hL5 := width_five_of_unequal_outer_four (columnSum d L) L 2 12 6 0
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
  have hip := (image_four q K L d hL hcols).trans hp
  have ho := short_forward_nongrowing 2 [12,6,0] (by decide) (by decide)
    two_twelve_six_zero_growing_impossible q K ha (by change 4 ≤ K; omega) hip
  have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_prefix q K 4 [2,12,6,0] ha hK ho hip
  have hsource := two_twelve_six_zero_nongrowing_source _ hno
  have hshort := first_three_of_four q 1 6 3 0 hsource
  exact actual_one_six_three_impossible (t-1) K e (by omega) (by omega) he hshort

theorem actual_five_four_thirteen_zero_impossible
    (t L : Nat) (d : Nat → Nat)
    (ht : 3 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [5,4,13,0]) : False := by
  have hL5 := width_five_of_unequal_outer_four (columnSum d L) L 5 4 13 0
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
  have hip := (image_four q K L d hL hcols).trans hp
  have ho := short_forward_nongrowing 5 [4,13,0] (by decide) (by decide)
    five_four_thirteen_zero_growing_impossible q K ha (by change 4 ≤ K; omega) hip
  have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_prefix q K 4 [5,4,13,0] ha hK ho hip
  have hsource := five_four_thirteen_zero_nongrowing_source _ hno
  exact actual_two_twelve_six_zero_impossible (t-1) K e (by omega) (by omega) he hsource

theorem actual_ten_nine_six_two_impossible
    (t L : Nat) (d : Nat → Nat)
    (ht : 4 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [10,9,6,2]) : False := by
  have hL5 := width_five_of_unequal_outer_four (columnSum d L) L 10 9 6 2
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
  have hip := (image_four q K L d hL hcols).trans hp
  have ho := ten_forward_nongrowing q K ha hK hip
  have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_prefix q K 4 [10,9,6,2] ha hK ho hip
  have hsource := ten_nine_six_two_nongrowing_source _ hno
  exact actual_five_four_thirteen_zero_impossible (t-1) K e (by omega) (by omega) he hsource

/-- Only r=1 survives on the same supplied actual row. -/
theorem actual_ten_nine_six_port_one
    (t L r : Nat) (d : Nat → Nat)
    (ht : 4 ≤ t) (hL : 4 ≤ L) (hr : r < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [10,9,6,2+9*r]) :
    r = 1 := by
  by_cases hrzero : r = 0
  · have hpzero : wordPrefix (columnSum d L) 4 = [10,9,6,2] := by
      simpa only [hrzero,Nat.mul_zero,Nat.add_zero] using hp
    exact False.elim (actual_ten_nine_six_two_impossible t L d ht hL hd hpzero)
  · omega

#print axioms one_six_three_growing_impossible
#print axioms actual_one_six_three_impossible
#print axioms two_twelve_six_zero_growing_impossible
#print axioms five_four_thirteen_zero_growing_impossible
#print axioms ten_nine_six_two_growing_impossible
#print axioms two_twelve_six_zero_nongrowing_source
#print axioms five_four_thirteen_zero_nongrowing_source
#print axioms ten_nine_six_two_nongrowing_source
#print axioms actual_two_twelve_six_zero_impossible
#print axioms actual_five_four_thirteen_zero_impossible
#print axioms actual_ten_nine_six_two_impossible
#print axioms actual_ten_nine_six_port_one

end Actual196TenNineSixIncomingModes
