import P196.Actual196FourteenSourceEighteenBranch

/-!
Continue the same actual twelve-eighteen-eighteen source family.
The actual [6,9,9,1+r+4*c] row retains both incoming modes with exact ports.
The c=0 growing mode is impossible. Its nongrowing predecessor has only
the two scalar boundary alternatives retained below.
Eight private structural utilities are exact attributed R26 copies.
The interior-balance utility changes only visibility from its existing source.
No inverse query or actual reachability assumption is introduced.
Strict compilation and independent source review are pending.
-/
namespace Actual196FourteenSourceEighteenModes

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196FourteenSourceEighteenBranch

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem overflow_uncons
    {v prev x y : Nat} {p s : List Nat}
    (h : OverflowTail (v :: p) s prev x y) :
    ∃ a z r, s = a :: r ∧ a < 19 ∧ z < 2 ∧
      SevenColumn.carry prev z = y ∧
      v = lowDigit a x + lowDigit prev z ∧
      OverflowTail p r a (SevenColumn.carry a x) z := by
  cases h with
  | cons ha hz hy hv tail => exact ⟨_,_,_,rfl,ha,hz,hy,hv,tail⟩

private theorem nongrowing_uncons
    {v x y : Nat} {p s : List Nat}
    (h : NoOverflow (v :: p) s x y) :
    ∃ a z r, s = a :: r ∧ a < 19 ∧ z < 2 ∧
      SevenColumn.carry a z = y ∧
      v = lowDigit a x + lowDigit a z ∧
      NoOverflow p r (SevenColumn.carry a x) z := by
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

private theorem actual_width_five_three
    (t L : Nat) (d : Nat → Nat)
    (hL : 5 ≤ L) (hd : Canonical (orbit 196 t) d L) : 3 ≤ t := by
  obtain ⟨e,W,he,_hl,hu⟩ := DecimalWidthGrowth.numeric196_width_bounds t
  have hW : L = W :=
    (DecimalQuantitativeMass.decimalLength_of_canonical _ _ _ hd).symm.trans
      (DecimalQuantitativeMass.decimalLength_of_canonical _ _ _ he)
  rw [← hW] at hu
  omega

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

private theorem growing_actual_interior_balance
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

/-- A fourth output below five cannot follow the forced balances six, three, six. -/
theorem six_nine_nine_small_growing_impossible
    (v : Nat) (hv : v ≤ 4) (s : List Nat)
    (h : OverflowTail [9,9,v] s 15 1 1) : False := by
  obtain ⟨a1,z1,_s1,_hs1,ha1,hz1,hy1,hv1,tail1⟩ := overflow_uncons h
  obtain ⟨r1,hr1,hreverse1⟩ := tail1.outer_carry
  obtain ⟨heq1,hlow1⟩ := growing_source_balance 6 3 1 a1 z1 r1
    (by decide) (by decide) (by decide) ha1 hz1 hr1 hy1 hv1 hreverse1
  rw [hlow1,heq1] at tail1
  obtain ⟨a2,z2,_s2,_hs2,ha2,hz2,hy2,hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨r2,hr2,hreverse2⟩ := tail2.outer_carry
  obtain ⟨heq2,hlow2⟩ := growing_source_balance 3 6 z1 a2 z2 r2
    (by decide) (by decide) hz1 ha2 hz2 hr2 hy2 hv2 hreverse2
  rw [hlow2,heq2] at tail2
  obtain ⟨a3,z3,_s3,_hs3,_ha3,hz3,hy3,hv3,_tail3⟩ := overflow_uncons tail2
  have hbound := growing_output_bounds 6 z2 v a3 z3 hz2 hz3 hy3 hv3
  omega

theorem six_nine_nine_small_forward_nongrowing
    (q : Nat → Nat) (K v : Nat)
    (ha : Admissible K q) (hK : 4 ≤ K) (hv : v ≤ 4)
    (hp : wordPrefix (nextColumns q K) 4 = [6,9,9,v]) :
    DecimalDigits.carry q K = 0 := by
  exact short_forward_nongrowing 6 [9,9,v] (by decide) (by decide)
    (fun s h => six_nine_nine_small_growing_impossible v hv s h)
    q K ha hK hp

/-- This is the exceptional coefficient nine with incoming upper port one. -/
theorem nine_upper_one_boundary
    (a z : Nat) (_ha : a < 19) (hz : z < 2)
    (hy : SevenColumn.carry a z = 1)
    (hv : 9 = lowDigit a 0 + lowDigit a z) :
    ∃ b, b < 2 ∧ a = 9+5*b ∧ z = 1 ∧ SevenColumn.carry a 0 = b := by
  by_cases h : a = 9
  · refine ⟨0,by decide,?_,?_,?_⟩
    · omega
    · simp only [SevenColumn.carry,SevenColumn.lowDigit] at *
      omega
    · simp only [SevenColumn.carry]
      omega
  · refine ⟨1,by decide,?_,?_,?_⟩ <;>
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at * <;> omega

theorem six_nine_nine_nongrowing_source
    (v : Nat) (hvpos : 1 ≤ v) (hvmax : v ≤ 6) (s : List Nat)
    (h : NoOverflow [6,9,9,v] s 0 0) :
    ∃ b, b < 2 ∧ s = [3,4,9+5*b,10+(v-b)/2] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 6 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 3 := by simpa using heq0
  have hz0' : z0 = 0 := by simpa using hport0
  rw [hlow0,hz0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨h1,hport1,hlow1⟩ := nine_zero_ports a1 z1 ha1 hz1 hy1 hv1
  rw [hlow1,hport1] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨b,hb,h2,hport2,hlow2⟩ := nine_upper_one_boundary a2 z2 ha2 hz2 hy2 hv2
  rw [hlow2,hport2] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨heq3,_hport3,_hlow3⟩ := nongrowing_inverse_unique
    v a3 b 1 z3 hvpos (by omega) (by omega) ha3 hb hz3 hy3 hv3
  have h3 : a3 = 10+(v-b)/2 := by simpa using heq3
  cases tail3
  refine ⟨b,hb,?_⟩
  rw [hs0,hs1,hs2,hs3,h0,h1,h2,h3]

def SixNineNineNongrowingPorts (q : Nat → Nat) (K v b : Nat) : Prop :=
  b < 2 ∧ DecimalDigits.carry q K = 0 ∧
    DecimalDigits.carry q 1 = 0 ∧ DecimalDigits.carry q 2 = 0 ∧
    DecimalDigits.carry q 3 = b ∧ DecimalDigits.carry q 4 = 1 ∧
    DecimalDigits.carry q (K-1) = 0 ∧
    DecimalDigits.carry q (K-2) = 1 ∧
    DecimalDigits.carry q (K-3) = 1 ∧
    DecimalDigits.carry q (K-4) = (v-b)%2 ∧
    wordPrefix q 4 = [3,4,9+5*b,10+(v-b)/2]

theorem six_nine_nine_nongrowing_ports
    (q : Nat → Nat) (K v : Nat)
    (ha : Admissible K q) (hK : 4 ≤ K) (hv1 : 1 ≤ v) (hv6 : v ≤ 6)
    (ho : DecimalDigits.carry q K = 0)
    (hp : wordPrefix (nextColumns q K) 4 = [6,9,9,v]) :
    ∃ b, SixNineNineNongrowingPorts q K v b := by
  have hno := nongrowing_prefix q K 4 [6,9,9,v] ha hK ho hp
  obtain ⟨b,hb,hsource⟩ := six_nine_nine_nongrowing_source v hv1 hv6 _ hno
  have hq0 := congrArg (fun w : List Nat => w.getD 0 0) hsource
  have hq1 := congrArg (fun w : List Nat => w.getD 1 0) hsource
  have hq2 := congrArg (fun w : List Nat => w.getD 2 0) hsource
  have hq3 := congrArg (fun w : List Nat => w.getD 3 0) hsource
  change q 0 = 3 at hq0
  change q 1 = 4 at hq1
  change q 2 = 9+5*b at hq2
  change q 3 = 10+(v-b)/2 at hq3
  have hc1 : DecimalDigits.carry q 1 = 0 := by
    change (q 0+0)/10 = 0
    rw [hq0]
  have hc2 : DecimalDigits.carry q 2 = 0 := by
    change (q 1+DecimalDigits.carry q 1)/10 = 0
    rw [hq1,hc1]
  have hc3 : DecimalDigits.carry q 3 = b := by
    change (q 2+DecimalDigits.carry q 2)/10 = b
    rw [hq2,hc2]
    omega
  have hc4 : DecimalDigits.carry q 4 = 1 := by
    change (q 3+DecimalDigits.carry q 3)/10 = 1
    rw [hq3,hc3]
    omega
  have hb0 := DecimalDigits.carry_bounded q K ha.2.2.1 (K-1) (by omega)
  have hb1 := DecimalDigits.carry_bounded q K ha.2.2.1 (K-2) (by omega)
  have hb2 := DecimalDigits.carry_bounded q K ha.2.2.1 (K-3) (by omega)
  have hb3 := DecimalDigits.carry_bounded q K ha.2.2.1 (K-4) (by omega)
  have hp0 := congrArg (fun w : List Nat => w.getD 0 0) hp
  have hp1 := congrArg (fun w : List Nat => w.getD 1 0) hp
  have hp2 := congrArg (fun w : List Nat => w.getD 2 0) hp
  have hp3 := congrArg (fun w : List Nat => w.getD 3 0) hp
  change nextColumns q K 0 = 6 at hp0
  change nextColumns q K 1 = 9 at hp1
  change nextColumns q K 2 = 9 at hp2
  change nextColumns q K 3 = v at hp3
  have he0 := folded_emission_no_overflow q K 0 (by omega) ha.2.2.2.1 ho
  have he1 := folded_emission_no_overflow q K 1 (by omega) ha.2.2.2.1 ho
  have he2 := folded_emission_no_overflow q K 2 (by omega) ha.2.2.2.1 ho
  have he3 := folded_emission_no_overflow q K 3 (by omega) ha.2.2.2.1 ho
  have hi1 : K-1-1 = K-2 := by omega
  have hi2 : K-1-2 = K-3 := by omega
  have hi3 : K-1-3 = K-4 := by omega
  rw [hp0,hq0] at he0
  change 6 = (3+0)%10+(3+DecimalDigits.carry q (K-1))%10 at he0
  rw [hp1,hq1,hc1,hi1] at he1
  rw [hp2,hq2,hc2,hi2] at he2
  rw [hp3,hq3,hc3,hi3] at he3
  have hz0 : DecimalDigits.carry q (K-1) = 0 := by omega
  have hz1 : DecimalDigits.carry q (K-2) = 1 := by omega
  have hz2 : DecimalDigits.carry q (K-3) = 1 := by omega
  have hz3 : DecimalDigits.carry q (K-4) = (v-b)%2 := by omega
  exact ⟨b,hb,ho,hc1,hc2,hc3,hc4,hz0,hz1,hz2,hz3,hsource⟩

/-- The lower port differs from the reverse port at this minus-one boundary. -/
theorem growing_five_after_six_boundary
    (b a z n : Nat) (hb : b < 2) (ha : a < 19) (hz : z < 2) (hn : n < 2)
    (hy : SevenColumn.carry (6+9*b) z = b)
    (hv : 5 = lowDigit a b + lowDigit (6+9*b) z)
    (hreverse : SevenColumn.carry a n = z) :
    b = 1 ∧ z = 0 ∧ a = 9 ∧ SevenColumn.carry a b = 1 ∧ n = 0 := by
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at *
  refine ⟨?_,?_,?_,?_,?_⟩ <;> omega

theorem growing_six_after_six_boundary
    (b a z n : Nat) (_hb : b < 2) (ha : a < 19) (hz : z < 2) (hn : n < 2)
    (hy : SevenColumn.carry (6+9*b) z = b)
    (hv : 6 = lowDigit a b + lowDigit (6+9*b) z)
    (hreverse : SevenColumn.carry a n = z) :
    a = 9*z ∧ SevenColumn.carry a b = z ∧ z ≤ b ∧ z ≤ n := by
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at *
  refine ⟨?_,?_,?_,?_⟩ <;> omega

def SixNineNineGrowingPorts
    (q : Nat → Nat) (K a b z n u : Nat) : Prop :=
  a < 2 ∧ b < 2 ∧ z < 2 ∧ n < 2 ∧ u < 2 ∧
    DecimalDigits.carry q K = 1 ∧
    DecimalDigits.carry q 1 = 1 ∧ DecimalDigits.carry q 2 = a ∧
    DecimalDigits.carry q 3 = b ∧ DecimalDigits.carry q 4 = u ∧
    DecimalDigits.carry q (K-1) = a ∧
    DecimalDigits.carry q (K-2) = b ∧
    DecimalDigits.carry q (K-3) = z ∧
    DecimalDigits.carry q (K-4) = n

def SixNineNineGrowingCases (q : Nat → Nat) (K r c : Nat) : Prop :=
  c = 1 ∧ ∃ a b z n u, SixNineNineGrowingPorts q K a b z n u ∧
    ((r = 0 ∧ b = 1 ∧ z = 0 ∧ n = 0 ∧ u = 1 ∧
      wordPrefix q 4 = [15,3+9*a,15,9]) ∨
     (r = 1 ∧ u = z ∧ z ≤ b ∧ z ≤ n ∧
      wordPrefix q 4 = [15,3+9*a,6+9*b,9*z]))

theorem six_nine_nine_growing_cases
    (q : Nat → Nat) (K r c : Nat)
    (ha : Admissible K q) (hK : 4 ≤ K) (hr : r < 2) (hc : c < 2)
    (ho : DecimalDigits.carry q K = 1)
    (hp : wordPrefix (nextColumns q K) 4 = [6,9,9,1+r+4*c]) :
    SixNineNineGrowingCases q K r c := by
  obtain ⟨h0,_tail⟩ := growing_four_frame 6 9 9 (1+r+4*c)
    (by decide) (by decide) q K ha hK ho hp
  change q 0 = 15 at h0
  have hc1 : DecimalDigits.carry q 1 = 1 := by
    change (q 0+0)/10 = 1
    rw [h0]
  let a := DecimalDigits.carry q (K-1)
  let b := DecimalDigits.carry q (K-2)
  let z := DecimalDigits.carry q (K-3)
  let n := DecimalDigits.carry q (K-4)
  let u := DecimalDigits.carry q 4
  have hab : a < 2 := by
    have h := DecimalDigits.carry_bounded q K ha.2.2.1 (K-1) (by omega)
    change DecimalDigits.carry q (K-1) < 2
    omega
  have hbb : b < 2 := by
    have h := DecimalDigits.carry_bounded q K ha.2.2.1 (K-2) (by omega)
    change DecimalDigits.carry q (K-2) < 2
    omega
  have hzb : z < 2 := by
    have h := DecimalDigits.carry_bounded q K ha.2.2.1 (K-3) (by omega)
    change DecimalDigits.carry q (K-3) < 2
    omega
  have hnb : n < 2 := by
    have h := DecimalDigits.carry_bounded q K ha.2.2.1 (K-4) (by omega)
    change DecimalDigits.carry q (K-4) < 2
    omega
  have hub : u < 2 := by
    have h := DecimalDigits.carry_bounded q K ha.2.2.1 4 hK
    change DecimalDigits.carry q 4 < 2
    omega
  have he1 := congrArg (fun w : List Nat => w.getD 1 0) hp
  have he2 := congrArg (fun w : List Nat => w.getD 2 0) hp
  have he3 := congrArg (fun w : List Nat => w.getD 3 0) hp
  change nextColumns q K 1 = 9 at he1
  change nextColumns q K 2 = 9 at he2
  change nextColumns q K 3 = 1+r+4*c at he3
  have hi1 : K-1+1 = K := by omega
  have hi2 : K-2+1 = K-1 := by omega
  have hu1 : DecimalDigits.carry q (K-1+1) = 1 := by rw [hi1]; exact ho
  have hu2 : DecimalDigits.carry q (K-2+1) = a := by rw [hi2]
  obtain ⟨h1,hc2⟩ := growing_actual_interior_balance q K 1 6 3 1 ha
    (by decide) (by omega) ho (by decide) (by decide) (by decide)
    (by simpa using h0) hc1 hu1 he1
  change q 1 = 3+9*a at h1
  change DecimalDigits.carry q 2 = a at hc2
  obtain ⟨h2,hc3⟩ := growing_actual_interior_balance q K 2 3 6 a ha
    (by decide) (by omega) ho (by decide) (by decide) hab h1 hc2 hu2 he2
  change q 2 = 6+9*b at h2
  change DecimalDigits.carry q 3 = b at hc3
  have hi23 : K-1-2 = K-3 := by omega
  have hi34 : K-1-3 = K-4 := by omega
  have hprev := (folded_carry_transition q K 2 (by omega) ha.2.2.2.1).2
  rw [hi23,h2] at hprev
  have hy : SevenColumn.carry (6+9*b) z = b := hprev.symm
  have hdelay := folded_delay_update q K 2 (by omega) ha.2.2.2.1
  rw [hi23,h2] at hdelay
  have hemit := folded_emission_overflow q K 3 (by omega) ho
  rw [he3,hc3,hdelay] at hemit
  change 1+r+4*c = lowDigit (q 3) b + lowDigit (6+9*b) z at hemit
  have hlast := (folded_carry_transition q K 3 (by omega) ha.2.2.2.1).2
  rw [hi34] at hlast
  have hreverse : SevenColumn.carry (q 3) n = z := hlast.symm
  have hq3 : q 3 < 19 := by
    have h := ha.2.2.1 3 (by omega)
    omega
  have hbound := growing_output_bounds 6 b (1+r+4*c) (q 3) z hbb hzb hy hemit
  have hcOne : c = 1 := by omega
  have hports : SixNineNineGrowingPorts q K a b z n u := by
    exact ⟨hab,hbb,hzb,hnb,hub,ho,hc1,hc2,hc3,rfl,rfl,rfl,rfl,rfl⟩
  refine ⟨hcOne,a,b,z,n,u,hports,?_⟩
  have hrCases : r = 0 ∨ r = 1 := by omega
  rcases hrCases with hrZero | hrOne
  · have hout : 5 = lowDigit (q 3) b + lowDigit (6+9*b) z := by
      simpa only [hrZero,hcOne] using hemit
    obtain ⟨hbOne,hzZero,h3,hc4,hnZero⟩ :=
      growing_five_after_six_boundary b (q 3) z n hbb hq3 hzb hnb hy hout hreverse
    have huOne : u = 1 := by
      change SevenColumn.carry (q 3) (DecimalDigits.carry q 3) = 1
      rw [hc3]
      exact hc4
    left
    refine ⟨hrZero,hbOne,hzZero,hnZero,huOne,?_⟩
    rw [prefix_four,h0,h1,h2,hbOne,h3]
  · have hout : 6 = lowDigit (q 3) b + lowDigit (6+9*b) z := by
      simpa only [hrOne,hcOne] using hemit
    obtain ⟨h3,hc4,hzbLe,hznLe⟩ :=
      growing_six_after_six_boundary b (q 3) z n hbb hq3 hzb hnb hy hout hreverse
    have huZ : u = z := by
      change SevenColumn.carry (q 3) (DecimalDigits.carry q 3) = z
      rw [hc3]
      exact hc4
    right
    refine ⟨hrOne,huZ,hzbLe,hznLe,?_⟩
    rw [prefix_four,h0,h1,h2,h3]

def SixNineNineIncomingHistory
    (t L r c : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
    nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    ((K = L ∧ ∃ b, SixNineNineNongrowingPorts (columnSum e K) K (1+r+4*c) b) ∨
     (K+1 = L ∧ SixNineNineGrowingCases (columnSum e K) K r c))

/-- Both incoming modes refer to one genuine canonical predecessor. -/
theorem actual_six_nine_nine_incoming_history
    (t L r c : Nat) (d : Nat → Nat)
    (hL : 5 ≤ L) (hr : r < 2) (hc : c < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [6,9,9,1+r+4*c]) :
    SixNineNineIncomingHistory t L r c d := by
  have ht := actual_width_five_three t L d hL hd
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
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  by_cases ho : DecimalDigits.carry q K = 0
  · have hKL : K = L := by simpa [nextWidth,ho] using hwidth
    obtain ⟨b,hports⟩ := six_nine_nine_nongrowing_ports q K (1+r+4*c)
      ha hK (by omega) (by omega) ho hip
    exact Or.inl ⟨hKL,b,hports⟩
  · have hb := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have hoOne : DecimalDigits.carry q K = 1 := by omega
    have hKL : K+1 = L := by simpa [nextWidth,hoOne] using hwidth
    have hcases := six_nine_nine_growing_cases q K r c ha hK hr hc hoOne hip
    exact Or.inr ⟨hKL,hcases⟩

def TwelveEighteenZeroContinuation
    (t L r : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
    nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    EighteenBranchNongrowingPorts (columnSum e K) K r 0 ∧
    ∃ f H, Canonical (orbit 196 ((t-1)-1)) f H ∧ H = K ∧
      nextWidth (columnSum f H) H = K ∧
      (∀ i, i < K → nextColumns (columnSum f H) H i = columnSum e K i) ∧
      ∃ b, SixNineNineNongrowingPorts (columnSum f H) H (1+r) b

/-- The c=0 family forces two consecutive nongrowing actual incoming steps. -/
theorem actual_twelve_eighteen_zero_continuation
    (t L r : Nat) (d : Nat → Nat)
    (hL : 5 ≤ L) (hr : r < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [12,18,18,2+2*r]) :
    TwelveEighteenZeroContinuation t L r d := by
  have hparent := actual_twelve_eighteen_eighteen_nongrowing_history
    t L r 0 d hL hr (by decide) hd (by simpa using hp)
  obtain ⟨e,K,he,hKL,hwidth,hcols,hports⟩ := hparent
  have hportsCopy := hports
  obtain ⟨_hr,_hc,_ho,_hc1,_hc2,_hc3,_hc4,_hz0,_hz1,_hz2,_hz3,hep⟩ := hportsCopy
  have hnext := actual_six_nine_nine_incoming_history (t-1) K r 0 e
    (by omega) hr (by decide) he hep
  obtain ⟨f,H,hf,hw,hcols2,hmodes⟩ := hnext
  rcases hmodes with hng | hg
  · obtain ⟨hHK,b,hfports⟩ := hng
    refine ⟨e,K,he,hKL,hwidth,hcols,hports,f,H,hf,hHK,hw,hcols2,b,?_⟩
    simpa using hfports
  · obtain ⟨_hHK,hcases⟩ := hg
    have hfalse : (0 : Nat) = 1 := hcases.1
    omega

#print axioms six_nine_nine_small_growing_impossible
#print axioms six_nine_nine_small_forward_nongrowing
#print axioms nine_upper_one_boundary
#print axioms six_nine_nine_nongrowing_source
#print axioms six_nine_nine_nongrowing_ports
#print axioms growing_five_after_six_boundary
#print axioms growing_six_after_six_boundary
#print axioms six_nine_nine_growing_cases
#print axioms actual_six_nine_nine_incoming_history
#print axioms actual_twelve_eighteen_zero_continuation

end Actual196FourteenSourceEighteenModes
