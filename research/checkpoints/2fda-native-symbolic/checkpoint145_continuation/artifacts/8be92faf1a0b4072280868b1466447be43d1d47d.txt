import P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroZeroPorts

/-!
Continue the same actual zero-port row through two forced nongrowing
predecessors. If the following predecessor is also nongrowing, both
remaining bits vanish. Structural utilities are attributed unchanged
copies from LowFiveSixSixTransport; no inverse enumeration.
-/
namespace Actual196BSecondNongrowingRootOneLowNineThirteenBZeroTailModes

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowReturnObstruction
open Actual196BSecondNongrowingRootOneLowFourStepMode
open Actual196BSecondNongrowingRootOneLowNineThirteenTransport
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroContinuation
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroZeroPorts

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

private theorem growing_five_frame
    (v a b c d : Nat) (hv1 : 1 ≤ v) (hv9 : v ≤ 9)
    (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 5 ≤ K)
    (ho : DecimalDigits.carry q K = 1)
    (hp : wordPrefix (nextColumns q K) 5 = [v,a,b,c,d]) :
    q 0 = v+9 ∧
      OverflowTail [a,b,c,d] (segment q 1 4) (v+9) 1 1 := by
  have htail := actual_overflowTail q K 1 4 ha (by decide) (by omega) ho
  have hidx : K-1+1 = K := by omega
  rw [Nat.sub_self,hidx,ho] at htail
  change OverflowTail (segment (nextColumns q K) 1 4) (segment q 1 4)
    (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
  have hhead := congrArg (fun w : List Nat => w.headD 0) hp
  change nextColumns q K 0 = v at hhead
  have hemit := folded_emission_overflow q K 0 ha.1 ho
  have houter : v = 1 + SevenColumn.lowDigit (q 0) 0 := by
    rw [← hhead]
    simpa only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false,ho,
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
  change segment (nextColumns q K) 1 4 = [a,b,c,d] at hrest
  rw [hrest,hzero,hport] at htail
  exact ⟨hzero,htail⟩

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

theorem ten_three_zero_forward_nongrowing
    (w : Nat)
    (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 4 ≤ K)
    (hp : wordPrefix (nextColumns q K) 4 = [10,3,0,w]) :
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
    change nextColumns q K 0 = 10 at hhead
    have hemit := folded_emission_overflow q K 0 ha.1 ho1
    have houter : 10 = 1 + SevenColumn.lowDigit (q 0) 0 := by
      rw [← hhead]
      simpa only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false,ho1,
        DecimalDigits.carry,SevenColumn.lowDigit,Nat.add_comm] using hemit
    have hq0 : q 0 < 19 := by
      have hh := ha.2.2.1 0 ha.1
      omega
    have hzero : q 0 = 9 := by
      have hsum := Nat.mod_add_div (q 0) 10
      simp only [SevenColumn.lowDigit] at houter
      omega
    have hport : SevenColumn.carry 9 0 = 0 := by decide
    have hrest := congrArg List.tail hp
    change segment (nextColumns q K) 1 3 = [3,0,w] at hrest
    rw [hrest,hzero,hport] at htail
    obtain ⟨a1,z1,_s1,_hs1,ha1,hz1,hy1,hv1,tail1⟩ := overflow_uncons htail
    have hz1one : z1 = 1 := by
      simp only [SevenColumn.carry] at hy1
      omega
    rw [hz1one] at hv1 tail1
    obtain ⟨r1,hr1,hrev1⟩ := tail1.outer_carry
    have hsum := Nat.mod_add_div a1 10
    have ha13 : a1 = 13 := by
      simp only [SevenColumn.carry] at hrev1
      simp only [SevenColumn.lowDigit] at hv1
      omega
    have hlow : SevenColumn.carry a1 0 = 1 := by
      simp [ha13,SevenColumn.carry]
    rw [hlow,ha13] at tail1
    obtain ⟨a2,z2,_s2,_hs2,_ha2,hz2,_hy2,hv2,_tail2⟩ := overflow_uncons tail1
    simp only [SevenColumn.lowDigit] at hv2
    omega

theorem five_one_growing_impossible
    (b c : Nat) (s : List Nat)
    (h : OverflowTail [1,b,c] s 14 1 1) : False := by
  obtain ⟨a,z,_r,_hs,_ha,hz,hy,hv,_tail⟩ := overflow_uncons h
  have hb := growing_output_bounds 5 1 1 a z (by decide) hz hy hv
  omega

theorem zero_ports_nongrowing_source
    (r z : Nat) (hr : r ≤ 1) (hz : z ≤ 1)
    (s : List Nat) (h : NoOverflow [10,3,0,8+9*r,5+9*z] s 0 0) :
    s = [5,1,10,3+5*r,12+5*z-10*r] := by
  obtain ⟨a0,c0,_s1,hs0,ha0,hc0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique (10) a0 (0) (0) c0
    (by omega) (by omega) (by omega) ha0 (by omega) hc0 hy0 hv0
  have heq0' : a0 = 5 := by omega
  have hport0' : c0 = 0 := by omega
  rw [hlow0,hport0'] at tail0
  obtain ⟨a1,c1,_s2,hs1,ha1,hc1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique (3) a1 (0) (0) c1
    (by omega) (by omega) (by omega) ha1 (by omega) hc1 hy1 hv1
  have heq1' : a1 = 1 := by omega
  have hport1' : c1 = 1 := by omega
  rw [hlow1,hport1'] at tail1
  obtain ⟨a2,c2,_s3,hs2,ha2,hc2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := zero_one_ports a2 c2 ha2 hc2 hy2 hv2
  have heq2' : a2 = 10 := by omega
  have hport2' : c2 = 0 := by omega
  rw [hlow2,hport2'] at tail2
  obtain ⟨a3,c3,_s4,hs3,ha3,hc3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨heq3,hport3,hlow3⟩ := nongrowing_inverse_unique (8+9*r) a3 (1) (0) c3
    (by omega) (by omega) (by omega) ha3 (by omega) hc3 hy3 hv3
  have heq3' : a3 = 3+5*r := by omega
  have hport3' : c3 = 1-r := by omega
  rw [hlow3,hport3'] at tail3
  obtain ⟨a4,c4,_s5,hs4,ha4,hc4,hy4,hv4,tail4⟩ := nongrowing_uncons tail3
  obtain ⟨heq4,hport4,hlow4⟩ := nongrowing_inverse_unique (5+9*z) a4 (0) (1-r) c4
    (by omega) (by omega) (by omega) ha4 (by omega) hc4 hy4 hv4
  have heq4' : a4 = 12+5*z-10*r := by omega
  cases tail4
  rw [hs0,hs1,hs2,hs3,hs4,heq0',heq1',heq2',heq3',heq4']

theorem five_one_ten_nongrowing_source
    (r z : Nat) (hr : r ≤ 1) (hz : z ≤ 1)
    (s : List Nat) (h : NoOverflow [5,1,10,3+5*r,12+5*z-10*r] s 0 0) :
    s = [2,10,14,11+2*r,5+5*r+3*z] := by
  obtain ⟨a0,c0,_s1,hs0,ha0,hc0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique (5) a0 (0) (0) c0
    (by omega) (by omega) (by omega) ha0 (by omega) hc0 hy0 hv0
  have heq0' : a0 = 2 := by omega
  have hport0' : c0 = 1 := by omega
  rw [hlow0,hport0'] at tail0
  obtain ⟨a1,c1,_s2,hs1,ha1,hc1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique (1) a1 (0) (1) c1
    (by omega) (by omega) (by omega) ha1 (by omega) hc1 hy1 hv1
  have heq1' : a1 = 10 := by omega
  have hport1' : c1 = 1 := by omega
  rw [hlow1,hport1'] at tail1
  obtain ⟨a2,c2,_s3,hs2,ha2,hc2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique (10) a2 (1) (1) c2
    (by omega) (by omega) (by omega) ha2 (by omega) hc2 hy2 hv2
  have heq2' : a2 = 14 := by omega
  have hport2' : c2 = 1 := by omega
  rw [hlow2,hport2'] at tail2
  obtain ⟨a3,c3,_s4,hs3,ha3,hc3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨heq3,hport3,hlow3⟩ := nongrowing_inverse_unique (3+5*r) a3 (1) (1) c3
    (by omega) (by omega) (by omega) ha3 (by omega) hc3 hy3 hv3
  have heq3' : a3 = 11+2*r := by omega
  have hport3' : c3 = r := by omega
  rw [hlow3,hport3'] at tail3
  obtain ⟨a4,c4,_s5,hs4,ha4,hc4,hy4,hv4,tail4⟩ := nongrowing_uncons tail3
  obtain ⟨heq4,hport4,hlow4⟩ := nongrowing_inverse_unique (12+5*z-10*r) a4 (1) (r) c4
    (by omega) (by omega) (by omega) ha4 (by omega) hc4 hy4 hv4
  have heq4' : a4 = 5+5*r+3*z := by omega
  cases tail4
  rw [hs0,hs1,hs2,hs3,hs4,heq0',heq1',heq2',heq3',heq4']

theorem two_ten_fourteen_nongrowing_source
    (r z : Nat) (hr : r ≤ 1) (hz : z ≤ 1)
    (s : List Nat) (h : NoOverflow [2,10,14,11+2*r,5+5*r+3*z] s 0 0) :
    s = [1,5,7,5+r,10+(5+5*r+3*z)/2] := by
  obtain ⟨a0,c0,_s1,hs0,ha0,hc0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique (2) a0 (0) (0) c0
    (by omega) (by omega) (by omega) ha0 (by omega) hc0 hy0 hv0
  have heq0' : a0 = 1 := by omega
  have hport0' : c0 = 0 := by omega
  rw [hlow0,hport0'] at tail0
  obtain ⟨a1,c1,_s2,hs1,ha1,hc1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique (10) a1 (0) (0) c1
    (by omega) (by omega) (by omega) ha1 (by omega) hc1 hy1 hv1
  have heq1' : a1 = 5 := by omega
  have hport1' : c1 = 0 := by omega
  rw [hlow1,hport1'] at tail1
  obtain ⟨a2,c2,_s3,hs2,ha2,hc2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique (14) a2 (0) (0) c2
    (by omega) (by omega) (by omega) ha2 (by omega) hc2 hy2 hv2
  have heq2' : a2 = 7 := by omega
  have hport2' : c2 = 0 := by omega
  rw [hlow2,hport2'] at tail2
  obtain ⟨a3,c3,_s4,hs3,ha3,hc3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨heq3,hport3,hlow3⟩ := nongrowing_inverse_unique (11+2*r) a3 (0) (0) c3
    (by omega) (by omega) (by omega) ha3 (by omega) hc3 hy3 hv3
  have heq3' : a3 = 5+r := by omega
  have hport3' : c3 = 1 := by omega
  rw [hlow3,hport3'] at tail3
  obtain ⟨a4,c4,_s5,hs4,ha4,hc4,hy4,hv4,tail4⟩ := nongrowing_uncons tail3
  obtain ⟨heq4,hport4,hlow4⟩ := nongrowing_inverse_unique (5+5*r+3*z) a4 (0) (1) c4
    (by omega) (by omega) (by omega) ha4 (by omega) hc4 hy4 hv4
  have heq4' : a4 = 10+(5+5*r+3*z)/2 := by omega
  cases tail4
  rw [hs0,hs1,hs2,hs3,hs4,heq0',heq1',heq2',heq3',heq4']

private theorem first_four_of_five
    (q : Nat → Nat) (a b c d e : Nat)
    (h : wordPrefix q 5 = [a,b,c,d,e]) :
    wordPrefix q 4 = [a,b,c,d] := by
  rw [prefix_five] at h
  have hfour := congrArg (fun w : List Nat => w.take 4) h
  change [q 0,q 1,q 2,q 3] = [a,b,c,d] at hfour
  rw [prefix_four]
  exact hfour

theorem one_five_seven_growing_bits
    (r z : Nat) (hr : r ≤ 1) (hz : z ≤ 1)
    (s : List Nat)
    (h : OverflowTail [5,7,5+r,10+(5+5*r+3*z)/2] s 10 1 1) :
    r = 0 ∧ z = 0 := by
  obtain ⟨a1,c1,_s1,_hs1,ha1,hc1,hy1,hv1,tail1⟩ := overflow_uncons h
  obtain ⟨u1,hu1,hrev1⟩ := tail1.outer_carry
  obtain ⟨heq1,hlow1⟩ := growing_source_balance 1 4 1 a1 c1 u1
    (by decide) (by decide) (by decide) ha1 hc1 hu1 hy1 hv1 hrev1
  rw [hlow1,heq1] at tail1
  obtain ⟨a2,c2,_s2,_hs2,ha2,hc2,hy2,hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨u2,hu2,hrev2⟩ := tail2.outer_carry
  obtain ⟨heq2,hlow2⟩ := growing_source_balance 4 3 c1 a2 c2 u2
    (by decide) (by decide) hc1 ha2 hc2 hu2 hy2 hv2 hrev2
  rw [hlow2,heq2] at tail2
  obtain ⟨a3,c3,_s3,_hs3,ha3,hc3,hy3,hv3,tail3⟩ := overflow_uncons tail2
  obtain ⟨u3,hu3,hrev3⟩ := tail3.outer_carry
  have hv3' : 3+(2+r) = lowDigit a3 c2 + lowDigit (3+9*c2) c3 := by
    omega
  obtain ⟨heq3,hlow3⟩ := growing_source_balance 3 (2+r) c2 a3 c3 u3
    (by omega) (by omega) hc2 ha3 hc3 hu3 hy3 hv3' hrev3
  rw [hlow3,heq3] at tail3
  obtain ⟨a4,c4,_s4,_hs4,_ha4,hc4,hy4,hv4,_tail4⟩ := overflow_uncons tail3
  have hb := growing_output_bounds (2+r) c3 (10+(5+5*r+3*z)/2)
    a4 c4 hc3 hc4 hy4 hv4
  constructor <;> omega

theorem actual_one_five_seven_bits
    (t L : Nat) (d : Nat → Nat) (r z : Nat)
    (ht : 0 < t) (hL : 6 ≤ L) (hr : r ≤ 1) (hz : z ≤ 1)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [1,5,7,5+r,10+(5+5*r+3*z)/2]) :
    r = 0 ∧ z = 0 := by
  have hhead := congrArg (fun w : List Nat => w.headD 0) hp
  change columnSum d L 0 = 1 at hhead
  obtain ⟨e,K,he,hwidth,hcols,ho⟩ :=
    actual_head_one_growing_predecessor t L d ht (by omega) hd hhead
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  change DecimalDigits.carry q K = 1 at ho
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 5 ≤ K := by omega
  have hip := (image_five q K L d (by omega) hcols).trans hp
  obtain ⟨_hzero,htail⟩ := growing_five_frame
    1 5 7 (5+r) (10+(5+5*r+3*z)/2) (by decide) (by decide)
    q K ha hK ho hip
  exact one_five_seven_growing_bits r z hr hz _ htail

theorem actual_zero_ports_nongrowing_predecessor
    (t L : Nat) (d : Nat → Nat) (r z : Nat)
    (ht : 0 < t) (hL : 6 ≤ L) (hr : r ≤ 1) (hz : z ≤ 1)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [10,3,0,8+9*r,5+9*z]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      wordPrefix (columnSum e K) 5 = [5,1,10,3+5*r,12+5*z-10*r] := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 5 ≤ K := by omega
  have hip := (image_five q K L d (by omega) hcols).trans hp
  have hfour := first_four_of_five (nextColumns q K) 10 3 0 (8+9*r) (5+9*z) hip
  have ho := ten_three_zero_forward_nongrowing (8+9*r) q K ha (by omega) hfour
  have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
  have hsource := zero_ports_nongrowing_source r z hr hz _
    (nongrowing_five q K _ ha hK ho hip)
  exact ⟨e,K,he,hKeq,hwidth,hcols,ho,hsource⟩

theorem actual_five_one_ten_nongrowing_predecessor
    (t L : Nat) (d : Nat → Nat) (r z : Nat)
    (ht : 0 < t) (hL : 6 ≤ L) (hr : r ≤ 1) (hz : z ≤ 1)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [5,1,10,3+5*r,12+5*z-10*r]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      wordPrefix (columnSum e K) 5 = [2,10,14,11+2*r,5+5*r+3*z] := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 5 ≤ K := by omega
  have hip := (image_five q K L d (by omega) hcols).trans hp
  have hfour := first_four_of_five (nextColumns q K) 5 1 10 (3+5*r) (12+5*z-10*r) hip
  have ho := four_forward_nongrowing 5 1 10 (3+5*r)
    (by decide) (by decide) (five_one_growing_impossible 10 (3+5*r))
    q K ha (by omega) hfour
  have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
  have hsource := five_one_ten_nongrowing_source r z hr hz _
    (nongrowing_five q K _ ha hK ho hip)
  exact ⟨e,K,he,hKeq,hwidth,hcols,ho,hsource⟩

theorem actual_two_ten_fourteen_predecessor_choice
    (t L : Nat) (d : Nat → Nat) (r z : Nat)
    (ht : 2 ≤ t) (hL : 6 ≤ L) (hr : r ≤ 1) (hz : z ≤ 1)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [2,10,14,11+2*r,5+5*r+3*z]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      ((DecimalDigits.carry (columnSum e K) K = 1) ∨
       (DecimalDigits.carry (columnSum e K) K = 0 ∧ K = L ∧
        wordPrefix (columnSum e K) 5 = [1,5,7,5+r,10+(5+5*r+3*z)/2] ∧
        r = 0 ∧ z = 0)) := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 5 ≤ K := by omega
  have hip := (image_five q K L d (by omega) hcols).trans hp
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  by_cases ho : DecimalDigits.carry q K = 0
  · have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
    have hsource := two_ten_fourteen_nongrowing_source r z hr hz _
      (nongrowing_five q K _ ha hK ho hip)
    have hbits := actual_one_five_seven_bits
      (t-1) K e r z (by omega) (by omega) hr hz he hsource
    exact Or.inr ⟨ho,hKeq,hsource,hbits⟩
  · have hc := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    exact Or.inl (by
      change DecimalDigits.carry q K = 1
      omega)

def ZeroPortTailHistory (t L : Nat) (d : Nat → Nat) (r z : Nat) : Prop :=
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
        ((DecimalDigits.carry (columnSum g J) J = 1) ∨
         (DecimalDigits.carry (columnSum g J) J = 0 ∧ J = H ∧
          wordPrefix (columnSum g J) 5 = [1,5,7,5+r,10+(5+5*r+3*z)/2] ∧
          r = 0 ∧ z = 0))

theorem actual_zero_ports_three_predecessors
    (t L : Nat) (d : Nat → Nat) (r z : Nat)
    (ht : 4 ≤ t) (hL : 6 ≤ L) (hr : r ≤ 1) (hz : z ≤ 1)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [10,3,0,8+9*r,5+9*z]) :
    ZeroPortTailHistory t L d r z := by
  obtain ⟨e,K,he,hKeq,hewidth,hecols,heo,hE⟩ :=
    actual_zero_ports_nongrowing_predecessor t L d r z
      (by omega) hL hr hz hd hp
  obtain ⟨f,H,hf,hHeq,hfwidth,hfcols,hfo,hF⟩ :=
    actual_five_one_ten_nongrowing_predecessor (t-1) K e r z
      (by omega) (by omega) hr hz he hE
  have ht2 : (t-1)-1 = t-2 := by omega
  rw [ht2] at hf
  obtain ⟨g,J,hg,hgwidth,hgcols,hchoice⟩ :=
    actual_two_ten_fourteen_predecessor_choice (t-2) H f r z
      (by omega) (by omega) hr hz hf hF
  have ht3 : (t-2)-1 = t-3 := by omega
  rw [ht3] at hg
  exact ⟨e,K,he,hKeq,hewidth,hecols,heo,hE,
    f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,g,J,hg,hgwidth,hgcols,hchoice⟩

theorem actual_nine_thirteen_bzero_tail_modes_history
    (t L : Nat) (d : Nat → Nat)
    (ht : 8 ≤ t) (hL : 7 ≤ L)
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
                ZeroPortTailHistory (t-4) N h r z))) := by
  obtain ⟨e,K,he,hwidth,hcols,hchoice⟩ :=
    actual_nine_thirteen_bzero_zero_ports_history t L d ht (by omega) hd hp
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  rcases hchoice with hG | hN
  · exact Or.inl hG
  · obtain ⟨heo,hKeq,hE,f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
      g,J,hg,hJeq,hgwidth,hgcols,hgo,hGprefix,
      h,N,hh,hNeq,hhwidth,hhcols,hho,hNext⟩ := hN
    obtain ⟨r,z,hr,hz,hV⟩ := hNext
    have htail := actual_zero_ports_three_predecessors
      (t-4) N h r z (by omega) (by omega) hr hz hh hV
    exact Or.inr ⟨heo,hKeq,hE,f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
      g,J,hg,hJeq,hgwidth,hgcols,hgo,hGprefix,
      h,N,hh,hNeq,hhwidth,hhcols,hho,r,z,hr,hz,hV,htail⟩


#print axioms ten_three_zero_forward_nongrowing
#print axioms five_one_growing_impossible
#print axioms zero_ports_nongrowing_source
#print axioms five_one_ten_nongrowing_source
#print axioms two_ten_fourteen_nongrowing_source
#print axioms one_five_seven_growing_bits
#print axioms actual_one_five_seven_bits
#print axioms actual_zero_ports_nongrowing_predecessor
#print axioms actual_five_one_ten_nongrowing_predecessor
#print axioms actual_two_ten_fourteen_predecessor_choice
#print axioms actual_zero_ports_three_predecessors
#print axioms actual_nine_thirteen_bzero_tail_modes_history

end Actual196BSecondNongrowingRootOneLowNineThirteenBZeroTailModes
