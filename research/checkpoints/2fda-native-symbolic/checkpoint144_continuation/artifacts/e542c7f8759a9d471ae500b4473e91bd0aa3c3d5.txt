import P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortBitRestriction

/-!
The two genuine earlier rows of the surviving six-eight-eight family retain
both source-nine and source-fourteen cases and every actual carry.
Six local structural utilities are exact private copies from BitRestriction4f5c;
growing_four_frame is an exact attributed private copy from Continuation2552.
The two-column adapters prefix_two and image_two are exact private copies from
LowFiveSixSixTransport sourcec118fdcc, with complete donor bodies bound in the API.
The current result is a necessary same-history transport, not a whole-family exclusion.
-/
namespace Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortAlternatingHistory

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

open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNext (NextGrowingSources)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortBitRestriction
open Actual196BSecondNongrowingRootOneLowFourStepMode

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

private theorem growing_four_frame
    (v a b c : Nat) (hv1 : 1 ≤ v) (hv9 : v ≤ 9)
    (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 4 ≤ K)
    (ho : DecimalDigits.carry q K = 1)
    (hp : wordPrefix (nextColumns q K) 4 = [v,a,b,c]) :
    q 0 = v+9 ∧
      OverflowTail [a,b,c] (segment q 1 3) (v+9) 1 1 := by
  have htail := actual_overflowTail q K 1 3 ha (by decide) (by omega) ho
  have hidx : K-1+1 = K := by omega
  rw [Nat.sub_self,hidx,ho] at htail
  change OverflowTail (segment (nextColumns q K) 1 3) (segment q 1 3)
    (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
  have hhead := congrArg (fun s : List Nat => s.headD 0) hp
  change nextColumns q K 0 = v at hhead
  have hemit := folded_emission_overflow q K 0 ha.1 ho
  have hout : nextColumns q K 0 = 1 + SevenColumn.lowDigit (q 0) 0 := by
    simpa only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false,ho,
      DecimalDigits.carry,SevenColumn.lowDigit,Nat.add_comm] using hemit
  have houter : v = 1 + SevenColumn.lowDigit (q 0) 0 := hhead.symm.trans hout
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
  exact ⟨hzero,htail⟩


/-- Actual reverse carries, including the final port, accompany the source bits. -/
def FourColumnGrowingPorts
    (q : Nat → Nat) (K a b c r B : Nat) : Prop :=
  a < 2 ∧ b < 2 ∧ c < 2 ∧ r < 2 ∧
    DecimalDigits.carry q 1 = 1 ∧
    DecimalDigits.carry q 2 = a ∧
    DecimalDigits.carry q 3 = b ∧
    DecimalDigits.carry q 4 = c ∧
    DecimalDigits.carry q (K-1) = a ∧
    DecimalDigits.carry q (K-2) = b ∧
    DecimalDigits.carry q (K-3) = c ∧
    DecimalDigits.carry q (K-4) = r ∧
    SevenColumn.carry (B+9*c) r = c

/-- The public scalar balance is applied to the SAME actual forward and reverse ports. -/
theorem growing_actual_interior_balance
    (q : Nat → Nat) (K i A B p : Nat)
    (ha : Admissible K q) (hi : 0 < i) (hKi : i < K)
    (ho : DecimalDigits.carry q K = 1)
    (hB : 1 ≤ B) (hB8 : B ≤ 8) (hp : p < 2)
    (hprev : q (i-1) = A+9*p)
    (hlow : DecimalDigits.carry q i = p)
    (hupper : DecimalDigits.carry q (K-i+1) = p)
    (hout : nextColumns q K i = A+B) :
    q i = B+9*DecimalDigits.carry q (K-i) ∧
      DecimalDigits.carry q (i+1) = DecimalDigits.carry q (K-i) := by
  have hi0 : i-1+1 = i := by omega
  have hi1 : K-1-(i-1) = K-i := by omega
  have hi2 : K-(i-1) = K-i+1 := by omega
  have hdelay := folded_delay_update q K (i-1) (by omega) ha.2.2.2.1
  rw [hi0,hi1,hprev] at hdelay
  have hemit := folded_emission_overflow q K i hKi ho
  rw [hout,hlow,hdelay] at hemit
  change A+B = SevenColumn.lowDigit (q i) p +
    SevenColumn.lowDigit (A+9*p) (DecimalDigits.carry q (K-i)) at hemit
  have hprevious := (folded_carry_transition q K (i-1)
    (by omega) ha.2.2.2.1).2
  rw [hi1,hi2,hprev,hupper] at hprevious
  have hy : SevenColumn.carry (A+9*p) (DecimalDigits.carry q (K-i)) = p := by
    exact hprevious.symm
  have hreverse := (folded_carry_transition q K i hKi ha.2.2.2.1).2
  have hr : SevenColumn.carry (q i) (DecimalDigits.carry q (K-1-i)) =
      DecimalDigits.carry q (K-i) := by
    exact hreverse.symm
  have hbound := ha.2.2.1 i hKi
  have hzbound := DecimalDigits.carry_bounded q K ha.2.2.1 (K-i) (by omega)
  have hrbound := DecimalDigits.carry_bounded q K ha.2.2.1 (K-1-i) (by omega)
  obtain ⟨hsource,hnext⟩ := growing_source_balance A B p (q i)
    (DecimalDigits.carry q (K-i)) (DecimalDigits.carry q (K-1-i))
    hB hB8 hp (by omega) (by omega) (by omega) hy hemit hr
  refine ⟨hsource,?_⟩
  change SevenColumn.carry (q i) (DecimalDigits.carry q i) =
    DecimalDigits.carry q (K-i)
  rw [hlow]
  exact hnext

/-- Three interior balances retain all four actual reverse ports. -/
theorem growing_four_interior_shape
    (v B1 B2 B3 : Nat)
    (hv : 1 ≤ v) (hv9 : v ≤ 9)
    (hB1 : 1 ≤ B1) (hB18 : B1 ≤ 8)
    (hB2 : 1 ≤ B2) (hB28 : B2 ≤ 8)
    (hB3 : 1 ≤ B3) (hB38 : B3 ≤ 8)
    (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 4 ≤ K)
    (ho : DecimalDigits.carry q K = 1)
    (hp : wordPrefix (nextColumns q K) 4 =
      [v,v+B1,B1+B2,B2+B3]) :
    ∃ a b c r, FourColumnGrowingPorts q K a b c r B3 ∧
      wordPrefix q 4 = [v+9,B1+9*a,B2+9*b,B3+9*c] := by
  obtain ⟨h0,_tail⟩ := growing_four_frame v (v+B1) (B1+B2) (B2+B3)
    hv hv9 q K ha hK ho hp
  have hl1 : DecimalDigits.carry q 1 = 1 := by
    change (q 0 + 0) / 10 = 1
    rw [h0]
    omega
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hp
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) hp
  have h3 := congrArg (fun s : List Nat => s.getD 3 0) hp
  change nextColumns q K 1 = v+B1 at h1
  change nextColumns q K 2 = B1+B2 at h2
  change nextColumns q K 3 = B2+B3 at h3
  let a := DecimalDigits.carry q (K-1)
  let b := DecimalDigits.carry q (K-2)
  let c := DecimalDigits.carry q (K-3)
  let r := DecimalDigits.carry q (K-4)
  have ha2 : a < 2 := by
    have h := DecimalDigits.carry_bounded q K ha.2.2.1 (K-1) (by omega)
    dsimp only [a]
    omega
  have hb2 : b < 2 := by
    have h := DecimalDigits.carry_bounded q K ha.2.2.1 (K-2) (by omega)
    dsimp only [b]
    omega
  have hc2 : c < 2 := by
    have h := DecimalDigits.carry_bounded q K ha.2.2.1 (K-3) (by omega)
    dsimp only [c]
    omega
  have hr2 : r < 2 := by
    have h := DecimalDigits.carry_bounded q K ha.2.2.1 (K-4) (by omega)
    dsimp only [r]
    omega
  have hupper1 : DecimalDigits.carry q (K-1+1) = 1 := by
    have hidx : K-1+1 = K := by omega
    rw [hidx]
    exact ho
  obtain ⟨hs1,hl2⟩ := growing_actual_interior_balance q K 1 v B1 1
    ha (by decide) (by omega) ho hB1 hB18 (by decide) h0 hl1 hupper1 h1
  have hupper2 : DecimalDigits.carry q (K-2+1) = a := by
    have hidx : K-2+1 = K-1 := by omega
    rw [hidx]
  obtain ⟨hs2,hl3⟩ := growing_actual_interior_balance q K 2 B1 B2 a
    ha (by decide) (by omega) ho hB2 hB28 ha2 hs1 hl2 hupper2 h2
  have hupper3 : DecimalDigits.carry q (K-3+1) = b := by
    have hidx : K-3+1 = K-2 := by omega
    rw [hidx]
  obtain ⟨hs3,hl4⟩ := growing_actual_interior_balance q K 3 B2 B3 b
    ha (by decide) (by omega) ho hB3 hB38 hb2 hs2 hl3 hupper3 h3
  have hlast := (folded_carry_transition q K 3 (by omega) ha.2.2.2.1).2
  have hidx : K-1-3 = K-4 := by omega
  rw [hidx,hs3] at hlast
  have hterminal : SevenColumn.carry (B3+9*c) r = c := by
    exact hlast.symm
  refine ⟨a,b,c,r,⟨ha2,hb2,hc2,hr2,hl1,hl2,hl3,hl4,rfl,rfl,rfl,rfl,hterminal⟩,?_⟩
  rw [prefix_four,h0,hs1,hs2,hs3]

private theorem prefix_two (q : Nat → Nat) :
    wordPrefix q 2 = [q 0,q 1] := by
  rw [wordPrefix_eq_range_map]
  rfl

private theorem image_two
    (q : Nat → Nat) (K L : Nat) (d : Nat → Nat)
    (hL : 2 ≤ L)
    (hcols : ∀ i, i < L → nextColumns q K i = columnSum d L i) :
    wordPrefix (nextColumns q K) 2 = wordPrefix (columnSum d L) 2 := by
  rw [prefix_two,prefix_two,hcols 0 (by omega),hcols 1 (by omega)]

private theorem one_twelve_growing_impossible
    (s : List Nat) (h : OverflowTail [12] s 10 1 1) : False := by
  obtain ⟨a,z,_r,_hs,_ha,hz,hy,hv,_tail⟩ := overflow_uncons h
  have hb := growing_output_bounds 1 1 12 a z (by decide) hz hy hv
  omega

private theorem three_four_nongrowing_source
    (s : List Nat) (h : NoOverflow [3,4] s 0 0) :
    s = [1,12] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 3 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 1 := by simpa using heq0
  have hz : z0 = 1 := by simpa using hport0
  rw [hlow0,hz] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,_hport1,_hlow1⟩ := nongrowing_inverse_unique 4 a1 0 1 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 12 := by simpa using heq1
  cases tail1
  rw [hs0,hs1,h0,h1]

/-- The emitted-nine zero-port case is handled by the existing public boundary lemma. -/
theorem six_eight_eight_nongrowing_source
    (u : Nat) (hu : u = 9 ∨ u = 14)
    (s : List Nat) (h : NoOverflow [6,8,8,u] s 0 0) :
    s = [3,4,4,u/2] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 6 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 3 := by simpa using heq0
  have hz0' : z0 = 0 := by simpa using hport0
  rw [hlow0,hz0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 8 a1 0 0 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 4 := by simpa using heq1
  have hz1' : z1 = 0 := by simpa using hport1
  rw [hlow1,hz1'] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 8 a2 0 0 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 4 := by simpa using heq2
  have hz2' : z2 = 0 := by simpa using hport2
  rw [hlow2,hz2'] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  have h3 : a3 = u/2 := by
    rcases hu with rfl | rfl
    · have h := nine_zero_ports a3 z3 ha3 hz3 hy3 hv3
      simpa using h.1
    · have h := nongrowing_inverse_unique 14 a3 0 0 z3
        (by decide) (by decide) (by decide) ha3 (by decide) hz3 hy3 hv3
      simpa using h.1
  cases tail3
  rw [hs0,hs1,hs2,hs3,h0,h1,h2,h3]

/-- The same nongrowing source retains the terminal parity of the original u. -/
theorem six_eight_eight_nongrowing_actual_ports
    (u : Nat) (hu : u = 9 ∨ u = 14)
    (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 4 ≤ K)
    (ho : DecimalDigits.carry q K = 0)
    (hp : wordPrefix (nextColumns q K) 4 = [6,8,8,u])
    (hs : wordPrefix q 4 = [3,4,4,u/2]) :
    DecimalDigits.carry q 3 = 0 ∧ DecimalDigits.carry q 4 = 0 ∧
      DecimalDigits.carry q (K-4) = u%2 := by
  have h0 := congrArg (fun s : List Nat => s.headD 0) hs
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hs
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) hs
  have h3 := congrArg (fun s : List Nat => s.getD 3 0) hs
  change q 0 = 3 at h0
  change q 1 = 4 at h1
  change q 2 = 4 at h2
  change q 3 = u/2 at h3
  have hl3 : DecimalDigits.carry q 3 = 0 := by
    simp only [DecimalDigits.carry,h0,h1,h2] <;> decide
  have hl4 : DecimalDigits.carry q 4 = 0 := by
    change (q 3 + DecimalDigits.carry q 3) / 10 = 0
    rw [h3,hl3]
    rcases hu with rfl | rfl <;> decide
  have hemit := folded_emission_no_overflow q K 3 (by omega) ha.2.2.2.1 ho
  have heq := congrArg (fun s : List Nat => s.getD 3 0) hp
  change nextColumns q K 3 = u at heq
  have hidx : K-1-3 = K-4 := by omega
  rw [heq,h3,hl3,hidx] at hemit
  have hb := DecimalDigits.carry_bounded q K ha.2.2.1 (K-4) (by omega)
  have hreverse : DecimalDigits.carry q (K-4) = u%2 := by
    rcases hu with rfl | rfl <;> omega
  exact ⟨hl3,hl4,hreverse⟩

/-- The growing source's next nongrowing source is fixed by the SAME original bits. -/
theorem fifteen_family_nongrowing_source
    (u a b c : Nat) (hu : u = 9 ∨ u = 14)
    (ha : a < 2) (hb : b < 2) (hc : c < 2)
    (s : List Nat)
    (h : NoOverflow [15,2+9*a,6+9*b,u-6+9*c] s 0 0) :
    s = [7,11+4*a,10*a+2+5*b,10*(1-b)+(u-6+9*c-a)/2] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 15 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 7 := by simpa using heq0
  have hz0' : z0 = 1 := by simpa using hport0
  rw [hlow0,hz0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique (2+9*a) a1 0 1 z1
    (by omega) (by omega) (by omega) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 11+4*a := by omega
  have hz1' : z1 = a := by omega
  rw [hlow1,hz1'] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique (6+9*b) a2 1 a z2
    (by omega) (by omega) (by omega) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 10*a+2+5*b := by omega
  have hz2' : z2 = 1-b := by omega
  rw [hlow2,hz2'] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  have hV : 1 ≤ u-6+9*c ∧ u-6+9*c ≤ 17 ∧ u-6+9*c ≠ 9 := by
    rcases hu with rfl | rfl <;> omega
  obtain ⟨heq3,_hport3,_hlow3⟩ := nongrowing_inverse_unique (u-6+9*c) a3 a (1-b) z3
    hV.1 hV.2.1 hV.2.2 ha3 ha hz3 hy3 hv3
  cases tail3
  rw [hs0,hs1,hs2,hs3,h0,h1,h2,heq3]

/-- Actual reflection rules out width four for either retained value of u. -/
theorem six_eight_eight_width
    (u L : Nat) (q : Nat → Nat)
    (hu : u = 9 ∨ u = 14) (hL : 4 ≤ L)
    (ha : Admissible L q) (hp : wordPrefix q 4 = [6,8,8,u]) :
    5 ≤ L := by
  have h0 := congrArg (fun s : List Nat => s.headD 0) hp
  have h3 := congrArg (fun s : List Nat => s.getD 3 0) hp
  change q 0 = 6 at h0
  change q 3 = u at h3
  by_cases hfour : L = 4
  · have hsym := ha.2.2.2.1 0 (by omega)
    rw [hfour] at hsym
    change q 0 = q 3 at hsym
    rw [h0,h3] at hsym
    rcases hu with hu9 | hu14 <;> omega
  · omega

/-- A private interface adapter reuses the accepted actual head-one mode theorem. -/
private theorem actual_one_twelve_impossible
    (t L : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hL : 3 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 2 = [1,12]) : False := by
  have hhead := congrArg (fun s : List Nat => s.headD 0) hp
  change columnSum d L 0 = 1 at hhead
  obtain ⟨e,K,he,hwidth,hcols,ho⟩ :=
    actual_head_one_growing_predecessor t L d ht (by omega) hd hhead
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  change DecimalDigits.carry q K = 1 at ho
  have hK : K+1 = L := by simpa [nextWidth,ho] using hwidth
  have hip := (image_two q K L d (by omega) hcols).trans hp
  have hz := short_forward_nongrowing 1 [12] (by decide) (by decide)
    one_twelve_growing_impossible q K ha (by change 2 ≤ K; omega) hip
  omega

/-- Any actual row with this first pair must have a growing predecessor after two steps. -/
theorem actual_three_four_growing_predecessor
    (t L : Nat) (d : Nat → Nat)
    (ht : 2 ≤ t) (hL : 3 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 2 = [3,4]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 1 := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hip := (image_two q K L d (by omega) hcols).trans hp
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  change DecimalDigits.carry q K = 1
  by_cases ho : DecimalDigits.carry q K = 0
  · have hK : K = L := by simpa [nextWidth,ho] using hwidth
    have hno := nongrowing_prefix q K 2 [3,4] ha (by omega) ho hip
    have hs := three_four_nongrowing_source _ hno
    exact False.elim (actual_one_twelve_impossible (t-1) K e
      (by omega) (by omega) he hs)
  · have hb := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    omega

/-- Both retained values of u and both incoming modes have complete genuine two-row histories. -/
def SixEightEightTwoStepHistory (u t L : Nat) (d : Nat → Nat) : Prop :=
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
            wordPrefix (columnSum f H) 4 = [12,1+9*a,3+9*b,u/2-3+9*c]) ∨
       (DecimalDigits.carry (columnSum e K) K = 1 ∧ K+1 = L ∧
        ∃ a b c r, FourColumnGrowingPorts (columnSum e K) K a b c r (u-6) ∧
          wordPrefix (columnSum e K) 4 = [15,2+9*a,6+9*b,u-6+9*c] ∧
          ∃ f H, Canonical (orbit 196 (t-2)) f H ∧ H = K ∧
            nextWidth (columnSum f H) H = K ∧
            (∀ i, i < K → nextColumns (columnSum f H) H i = columnSum e K i) ∧
            DecimalDigits.carry (columnSum f H) H = 0 ∧
            wordPrefix (columnSum f H) 4 =
              [7,11+4*a,10*a+2+5*b,10*(1-b)+(u-6+9*c-a)/2]))

theorem actual_six_eight_eight_two_step_history
    (t L u : Nat) (d : Nat → Nat)
    (ht : 3 ≤ t) (hL : 4 ≤ L) (hu : u = 9 ∨ u = 14)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [6,8,8,u]) :
    SixEightEightTwoStepHistory u t L d := by
  have hLfive := six_eight_eight_width u L (columnSum d L)
    hu hL (canonical_admissible _ _ _ hd) hp
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hip := (image_four q K L d hL hcols).trans hp
  refine ⟨hu,e,K,he,hwidth,hcols,?_⟩
  by_cases ho : DecimalDigits.carry q K = 0
  · have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
    have hno := nongrowing_prefix q K 4 [6,8,8,u] ha (by omega) ho hip
    have hE := six_eight_eight_nongrowing_source u hu _ hno
    obtain ⟨hl3,hl4,hr4⟩ :=
      six_eight_eight_nongrowing_actual_ports u hu q K ha (by omega) ho hip hE
    have hE2 := congrArg (List.take 2) hE
    change wordPrefix (columnSum e K) 2 = [3,4] at hE2
    obtain ⟨f,H,hf,hfwidth,hfcols,hfo⟩ :=
      actual_three_four_growing_predecessor (t-1) K e
        (by omega) (by omega) he hE2
    have htime : t-1-1 = t-2 := by omega
    rw [htime] at hf
    let qf := columnSum f H
    have hfa : Admissible H qf := canonical_admissible _ _ _ hf
    change nextWidth qf H = K at hfwidth
    change DecimalDigits.carry qf H = 1 at hfo
    have hHeq : H+1 = K := by simpa [nextWidth,hfo] using hfwidth
    have hfimage := (image_four qf H K e (by omega) hfcols).trans hE
    have hB : 1 ≤ u/2-3 ∧ u/2-3 ≤ 8 := by
      rcases hu with rfl | rfl <;> omega
    have hsum : 3+(u/2-3) = u/2 := by
      rcases hu with rfl | rfl <;> omega
    have hfimage' : wordPrefix (nextColumns qf H) 4 =
        [3,3+1,1+3,3+(u/2-3)] := by
      simpa only [hsum] using hfimage
    obtain ⟨a,b,c,r,hports,hF⟩ := growing_four_interior_shape 3 1 3 (u/2-3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hB.1 hB.2 qf H hfa (by omega) hfo hfimage'
    exact Or.inl ⟨ho,hKeq,hE,hl3,hl4,hr4,
      f,H,hf,hHeq,hfwidth,hfcols,hfo,a,b,c,r,hports,hF⟩
  · have hb := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K = 1 := by omega
    have hKeq : K+1 = L := by simpa [nextWidth,ho1] using hwidth
    have hB : 1 ≤ u-6 ∧ u-6 ≤ 8 := by
      rcases hu with rfl | rfl <;> omega
    have hsum : 6+(u-6) = u := by
      rcases hu with rfl | rfl <;> omega
    have hip' : wordPrefix (nextColumns q K) 4 = [6,6+2,2+6,6+(u-6)] := by
      simpa only [hsum] using hip
    obtain ⟨a,b,c,r,hports,hE⟩ := growing_four_interior_shape 6 2 6 (u-6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hB.1 hB.2 q K ha (by omega) ho1 hip'
    obtain ⟨f,H,hf,hfwidth,hfcols⟩ :=
      ZeroGapASecondActual.previous_columns (t-1) K e (by omega) he
    have htime : t-1-1 = t-2 := by omega
    rw [htime] at hf
    let qf := columnSum f H
    have hfa : Admissible H qf := canonical_admissible _ _ _ hf
    change nextWidth qf H = K at hfwidth
    have hfimage := (image_four qf H K e (by omega) hfcols).trans hE
    have hhead := congrArg (fun s : List Nat => s.headD 0) hfimage
    change nextColumns qf H 0 = 15 at hhead
    have hfo := forward_head_gt_ten_nongrowing qf H hfa (by omega)
    have hHeq : H = K := by simpa [nextWidth,hfo] using hfwidth
    have hfn := nongrowing_prefix qf H 4
      [15,2+9*a,6+9*b,u-6+9*c] hfa (by omega) hfo hfimage
    have hF := fifteen_family_nongrowing_source u a b c hu
      hports.1 hports.2.1 hports.2.2.1 _ hfn
    exact Or.inr ⟨ho1,hKeq,a,b,c,r,hports,hE,
      f,H,hf,hHeq,hfwidth,hfcols,hfo,hF⟩
def TerminalSixStepHistory (w t L : Nat) (d : Nat → Nat) : Prop :=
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
              SixEightEightTwoStepHistory u (t-4) N h


/-- Every earlier witness and both original carry4 alternatives survive this refinement. -/
theorem refine_terminal_four_step_alternating_history
    (w t L : Nat) (d : Nat → Nat)
    (ht : 7 ≤ t) (hL : 5 ≤ L)
    (history : TerminalFourStepBitHistory w t L d) :
    TerminalSixStepHistory w t L d := by
  obtain ⟨e,K,he,hKeq,hewidth,hecols,heo,hE,
    f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
    g,J,hg,hJeq,hgwidth,hgcols,hgo,p,hpbit,hG,hl3,hl4,hr3,hr4,hpone,
    h,N,hh,hNeq,hhwidth,hhcols,hho,u,hu,hU,hh3,hhrev3,hhrev4,hcases⟩ := history
  have hearlier := actual_six_eight_eight_two_step_history (t-4) N u h
    (by omega) (by omega) hu hh hU
  exact ⟨e,K,he,hKeq,hewidth,hecols,heo,hE,
    f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
    g,J,hg,hJeq,hgwidth,hgcols,hgo,p,hpbit,hG,hl3,hl4,hr3,hr4,hpone,
    h,N,hh,hNeq,hhwidth,hhcols,hho,u,hu,hU,hh3,hhrev3,hhrev4,hcases,hearlier⟩

theorem actual_terminal_six_step_history
    (t L w : Nat) (d : Nat → Nat)
    (ht : 7 ≤ t) (hL : 4 ≤ L) (hw : w ≤ 1)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [14,3,3,12+w]) :
    TerminalSixStepHistory w t L d := by
  have hLfive := fourteen_terminal_width w L (columnSum d L)
    hw hL (canonical_admissible _ _ _ hd) hp
  apply refine_terminal_four_step_alternating_history w t L d ht hLfive
  exact actual_terminal_four_step_bit_history t L w d (by omega) hL hw hd hp

def AlternatingTerminalBranchGrowingHistory
    (v w c t L : Nat) (d : Nat → Nat) : Prop :=
  c = 1 ∧ v = 0 ∧
    ∃ r, wordPrefix (columnSum d L) 4 = [14,3,3,12+w] ∧
      BranchGrowingFourth 0 w 1 0 (12+w) 1 r ∧ TerminalSixStepHistory w t L d

theorem refine_terminal_branch_alternating_history
    (v w c t L : Nat) (d : Nat → Nat)
    (hw : w ≤ 1) (ht : 7 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (history : BitRestrictedTerminalBranchGrowingHistory v w c t L d) :
    AlternatingTerminalBranchGrowingHistory v w c t L d := by
  obtain ⟨hc,hv,r,hp,hterminal,hprevious⟩ := history
  have hLfive := fourteen_terminal_width w L (columnSum d L)
    hw hL (canonical_admissible _ _ _ hd) hp
  have hnew := refine_terminal_four_step_alternating_history w t L d
    ht hLfive hprevious
  exact ⟨hc,hv,r,hp,hterminal,hnew⟩

theorem actual_both_ports_alternating_terminal_history
    (v w c t L : Nat) (d : Nat → Nat)
    (hw : w ≤ 1) (ht : 7 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hs : BothPortsBranchGrowingSources v w c (wordPrefix (columnSum d L) 4)) :
    AlternatingTerminalBranchGrowingHistory v w c t L d := by
  apply refine_terminal_branch_alternating_history v w c t L d hw ht hL hd
  exact actual_both_ports_bit_restricted_terminal_history v w c t L d
    hw (by omega) hL hd hs

def AlternatingTerminalNongrowingBranchHistory (a b c v w t L : Nat) (d : Nat → Nat) : Prop :=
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
      a = 1 ∧ b = 1 ∧ AlternatingTerminalBranchGrowingHistory v w c (t-1) K e))

theorem refine_nongrowing_branch_alternating_history
    (a b c v w t L : Nat) (d : Nat → Nat)
    (hw : w ≤ 1) (ht : 8 ≤ t) (hL : 5 ≤ L)
    (history : BitRestrictedTerminalNongrowingBranchHistory a b c v w t L d) :
    AlternatingTerminalNongrowingBranchHistory a b c v w t L d := by
  obtain ⟨e,K,he,hwidth,hcols,hchoice⟩ := history
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  rcases hchoice with hN | hG
  · exact Or.inl hN
  · obtain ⟨ho,hK,ha,hb,hprevious⟩ := hG
    have hnew := refine_terminal_branch_alternating_history v w c (t-1) K e
      hw (by omega) (by omega) he hprevious
    exact Or.inr ⟨ho,hK,ha,hb,hnew⟩

theorem actual_five_three_plus_alternating_history
    (a b c v w t L : Nat) (d : Nat → Nat)
    (ha : a < 2) (hb : b < 2) (hc : c < 2)
    (hv : v ≤ 1) (hw : w ≤ 1) (ht : 8 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 =
      [5,3+5*a,10*(1-a)+(3+v+9*b)/2,
        10*((3+v+9*b)%2)+(3+a+2*v+w+9*c)/2]) :
    AlternatingTerminalNongrowingBranchHistory a b c v w t L d := by
  have hLfive := five_three_plus_width a b c v w L (columnSum d L)
    ha hb hc hv hw hL (canonical_admissible _ _ _ hd) hp
  apply refine_nongrowing_branch_alternating_history a b c v w t L d hw ht hLfive
  exact actual_five_three_plus_terminal_bit_history a b c v w t L d
    ha hb hc hv hw (by omega) hL hd hp

def AlternatingTerminalRefinedNextPredecessorHistory (a b c v w t L : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
    nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    ((DecimalDigits.carry (columnSum e K) K = 0 ∧ K = L ∧
      wordPrefix (columnSum e K) 4 =
        [5,3+5*a,10*(1-a)+(3+v+9*b)/2,
          10*((3+v+9*b)%2)+(3+a+2*v+w+9*c)/2] ∧
      AlternatingTerminalNongrowingBranchHistory a b c v w (t-1) K e) ∨
     (DecimalDigits.carry (columnSum e K) K = 1 ∧ K+1 = L ∧
      a = 0 ∧ b = 1 ∧ NextGrowingSources v w c (wordPrefix (columnSum e K) 4)))

theorem refine_next_alternating_history
    (a b c v w t L : Nat) (d : Nat → Nat)
    (ha : a < 2) (hb : b < 2) (hc : c < 2)
    (hv : v ≤ 1) (hw : w ≤ 1) (ht : 9 ≤ t) (hL : 4 ≤ L)
    (history : BitRestrictedTerminalRefinedNextPredecessorHistory a b c v w t L d) :
    AlternatingTerminalRefinedNextPredecessorHistory a b c v w t L d := by
  obtain ⟨e,K,he,hwidth,hcols,hchoice⟩ := history
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  rcases hchoice with hN | hG
  · obtain ⟨ho,hK,hsource,hprevious⟩ := hN
    have hKfive := five_three_plus_width a b c v w K (columnSum e K)
      ha hb hc hv hw (by omega) (canonical_admissible _ _ _ he) hsource
    have hnext := refine_nongrowing_branch_alternating_history a b c v w (t-1) K e
      hw (by omega) hKfive hprevious
    exact Or.inl ⟨ho,hK,hsource,hnext⟩
  · exact Or.inr hG

def AlternatingTerminalZeroPortThirdGrowingNongrowingHistory (t L : Nat) (d : Nat → Nat) (r z : Nat) : Prop :=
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
                      AlternatingTerminalRefinedNextPredecessorHistory a b c v w (t-7) R l) ∨
         (DecimalDigits.carry (columnSum g J) J = 0 ∧ J = H ∧
          wordPrefix (columnSum g J) 5 = [1,5,7,5+r,10+(5+5*r+3*z)/2] ∧
          r = 0 ∧ z = 0))


theorem refine_third_growing_alternating_history
    (t L : Nat) (d : Nat → Nat) (r z : Nat)
    (ht : 16 ≤ t) (hL : 6 ≤ L)
    (history : BitRestrictedTerminalZeroPortThirdGrowingNongrowingHistory t L d r z) :
    AlternatingTerminalZeroPortThirdGrowingNongrowingHistory t L d r z := by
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
    have hnext := refine_next_alternating_history a b c v w (t-7) R l
      ha hb hc (by omega) (by omega) (by omega) hR hprevious
    exact Or.inl ⟨hgo,hJeq,v,w,k,hv,hw,hk,hGprefix,
      h,N,hh,hNeq,hhwidth,hhcols,hho,hHprefix,hbound,
      i,P,hi,hPeq,hiwidth,hicols,hio,hI,
      j,Q,hj,hQeq,hjwidth,hjcols,hjo,hT,
      l,R,hl,hReq,hlwidth,hlcols,hlo,a,b,c,ha,hb,hc,hU,hnext⟩
  · exact Or.inr hN

theorem actual_zero_ports_third_growing_alternating_history
    (t L : Nat) (d : Nat → Nat) (r z : Nat)
    (ht : 16 ≤ t) (hL : 6 ≤ L) (hr : r ≤ 1) (hz : z ≤ 1)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [10,3,0,8+9*r,5+9*z]) :
    AlternatingTerminalZeroPortThirdGrowingNongrowingHistory t L d r z := by
  apply refine_third_growing_alternating_history t L d r z ht hL
  exact actual_zero_ports_third_growing_terminal_bit_history t L d r z
    (by omega) hL hr hz hd hp

theorem actual_nine_thirteen_bzero_third_growing_alternating_history
    (t L : Nat) (d : Nat → Nat)
    (ht : 20 ≤ t) (hL : 7 ≤ L)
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
                AlternatingTerminalZeroPortThirdGrowingNongrowingHistory (t-4) N h r z))) := by
  obtain ⟨e,K,he,hwidth,hcols,hchoice⟩ :=
    actual_nine_thirteen_bzero_third_growing_terminal_bit_history t L d
      (by omega) hL hd hp
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  rcases hchoice with hG | hN
  · exact Or.inl hG
  · obtain ⟨heo,hKeq,hE,f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
      g,J,hg,hJeq,hgwidth,hgcols,hgo,hGprefix,
      h,N,hh,hNeq,hhwidth,hhcols,hho,r,z,hr,hz,hV,htail⟩ := hN
    have hrefined := refine_third_growing_alternating_history (t-4) N h r z
      (by omega) (by omega) htail
    exact Or.inr ⟨heo,hKeq,hE,f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
      g,J,hg,hJeq,hgwidth,hgcols,hgo,hGprefix,
      h,N,hh,hNeq,hhwidth,hhcols,hho,r,z,hr,hz,hV,hrefined⟩

#print axioms growing_actual_interior_balance
#print axioms growing_four_interior_shape
#print axioms six_eight_eight_nongrowing_source
#print axioms six_eight_eight_nongrowing_actual_ports
#print axioms fifteen_family_nongrowing_source
#print axioms six_eight_eight_width
#print axioms actual_three_four_growing_predecessor
#print axioms actual_six_eight_eight_two_step_history
#print axioms refine_terminal_four_step_alternating_history
#print axioms actual_terminal_six_step_history
#print axioms refine_terminal_branch_alternating_history
#print axioms actual_both_ports_alternating_terminal_history
#print axioms refine_nongrowing_branch_alternating_history
#print axioms actual_five_three_plus_alternating_history
#print axioms refine_next_alternating_history
#print axioms refine_third_growing_alternating_history
#print axioms actual_zero_ports_third_growing_alternating_history
#print axioms actual_nine_thirteen_bzero_third_growing_alternating_history

end Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortAlternatingHistory
