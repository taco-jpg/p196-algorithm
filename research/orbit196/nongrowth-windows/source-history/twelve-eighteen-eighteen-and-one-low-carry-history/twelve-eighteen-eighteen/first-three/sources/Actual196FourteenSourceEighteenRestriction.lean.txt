import P196.Actual196FourteenSourceEighteenModes

/-!
Restrict the same actual Eighteen nongrowing branch to source coefficient9.
The existing actual-three-four-high obstruction is reused through19
explicitly attributed private declarations. Fifteen are exact private copies;
four change only public visibility to private. Their proof bodies are exact.
Only the already reviewed EighteenModes candidate is imported; its ancestor
base is the accepted LowFourStepMode. No pending R26 module is imported.
The first six public conclusions and their proof bodies are unchanged from the
first attachment candidate. The continuation adds the same actual third growing
ancestor and its exact source/port family. Both original incoming modes remain.
Independent review and strict compilation are pending.
-/
namespace Actual196FourteenSourceEighteenRestriction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowFourStepMode
open Actual196FourteenSourceEighteenBranch
open Actual196FourteenSourceEighteenModes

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

private theorem actual_three_four_growing_predecessor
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

private theorem actual_width_five_three
    (t L : Nat) (d : Nat → Nat)
    (hL : 5 ≤ L) (hd : Canonical (orbit 196 t) d L) : 3 ≤ t := by
  obtain ⟨e,W,he,_hl,hu⟩ := DecimalWidthGrowth.numeric196_width_bounds t
  have hW : L = W :=
    (DecimalQuantitativeMass.decimalLength_of_canonical _ _ _ hd).symm.trans
      (DecimalQuantitativeMass.decimalLength_of_canonical _ _ _ he)
  rw [← hW] at hu
  omega

private theorem three_four_high_growing_impossible
    (v : Nat) (s : List Nat) (hv : 12 ≤ v)
    (h : OverflowTail [4,v] s 12 1 1) : False := by
  obtain ⟨a,z,_s1,_hs,ha,hz,hy,he,tail⟩ := overflow_uncons h
  obtain ⟨b,w,_s2,_hs2,_hb,hw,hy2,he2,_tail2⟩ := overflow_uncons tail
  obtain ⟨h1,hlow⟩ := growing_source_balance 3 1 1 a z w
    (by decide) (by decide) (by decide) ha hz hw hy he hy2
  have hy' : SevenColumn.carry (1+9*z) w = z := by
    simpa only [h1] using hy2
  have he' : v = lowDigit b z + lowDigit (1+9*z) w := by
    rw [hlow,h1] at he2
    exact he2
  have hbound := growing_output_bounds 1 z v b w hz hw hy' he'
  omega

private theorem actual_three_four_high_impossible
    (t L v : Nat) (d : Nat → Nat)
    (hL : 5 ≤ L) (hv : 12 ≤ v)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [3,4,v]) : False := by
  have ht := actual_width_five_three t L d hL hd
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hp
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hp
  change columnSum d L 0 = 3 at h0
  change columnSum d L 1 = 4 at h1
  have hpair : wordPrefix (columnSum d L) 2 = [3,4] := by
    rw [prefix_two,h0,h1]
  obtain ⟨e,K,he,hwidth,hcols,ho⟩ :=
    actual_three_four_growing_predecessor t L d (by omega) (by omega) hd hpair
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  change DecimalDigits.carry q K = 1 at ho
  have hKL : K+1 = L := by simpa [nextWidth,ho] using hwidth
  have hip := (image_three q K L d (by omega) hcols).trans hp
  have hK : ([4,v] : List Nat).length+1 ≤ K := by change 3 ≤ K; omega
  have hz := short_forward_nongrowing 3 [4,v] (by decide) (by decide)
    (fun s h => three_four_high_growing_impossible v s hv h) q K ha hK hip
  omega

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

/-- The exceptional high-nine inverse cannot be this actual source. -/
theorem actual_six_nine_nine_nongrowing_boundary_zero
    (t K v b : Nat) (e : Nat → Nat)
    (hK : 5 ≤ K) (he : Canonical (orbit 196 t) e K)
    (ports : SixNineNineNongrowingPorts (columnSum e K) K v b) :
    b = 0 := by
  obtain ⟨hb,_ho,_hc1,_hc2,_hc3,_hc4,_hz1,_hz2,_hz3,_hz4,hsource⟩ := ports
  by_cases hzero : b = 0
  · exact hzero
  have hbOne : b = 1 := by omega
  have h0 := congrArg (fun w : List Nat => w.getD 0 0) hsource
  have h1 := congrArg (fun w : List Nat => w.getD 1 0) hsource
  have h2 := congrArg (fun w : List Nat => w.getD 2 0) hsource
  change columnSum e K 0 = 3 at h0
  change columnSum e K 1 = 4 at h1
  change columnSum e K 2 = 9+5*b at h2
  have hp : wordPrefix (columnSum e K) 3 = [3,4,14] := by
    rw [wordPrefix_eq_range_map]
    change [columnSum e K 0,columnSum e K 1,columnSum e K 2] = [3,4,14]
    rw [h0,h1,h2,hbOne]
  exact (actual_three_four_high_impossible t K 14 e hK (by decide) he hp).elim

def SixNineNineRestrictedHistory
    (t L r c : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
    nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    ((K = L ∧ SixNineNineNongrowingPorts (columnSum e K) K (1+r+4*c) 0) ∨
     (K+1 = L ∧ SixNineNineGrowingCases (columnSum e K) K r c))

theorem actual_six_nine_nine_restricted_history
    (t L r c : Nat) (d : Nat → Nat)
    (hL : 5 ≤ L) (hr : r < 2) (hc : c < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [6,9,9,1+r+4*c]) :
    SixNineNineRestrictedHistory t L r c d := by
  obtain ⟨e,K,he,hw,hcols,hmodes⟩ :=
    actual_six_nine_nine_incoming_history t L r c d hL hr hc hd hp
  refine ⟨e,K,he,hw,hcols,?_⟩
  rcases hmodes with hng | hg
  · obtain ⟨hKL,b,hports⟩ := hng
    have hb := actual_six_nine_nine_nongrowing_boundary_zero
      (t-1) K (1+r+4*c) b e (by omega) he hports
    rw [hb] at hports
    exact Or.inl ⟨hKL,hports⟩
  · exact Or.inr hg

/-- The restriction only removes the high boundary; it preserves the prior history. -/
theorem six_nine_nine_restriction_preserves_incoming_history
    (t L r c : Nat) (d : Nat → Nat)
    (history : SixNineNineRestrictedHistory t L r c d) :
    SixNineNineIncomingHistory t L r c d := by
  obtain ⟨e,K,he,hw,hcols,hmodes⟩ := history
  refine ⟨e,K,he,hw,hcols,?_⟩
  rcases hmodes with hng | hg
  · exact Or.inl ⟨hng.1,0,hng.2⟩
  · exact Or.inr hg

def TwelveEighteenRestrictedHistory
    (t L r c : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
    nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    EighteenBranchNongrowingPorts (columnSum e K) K r c ∧
    SixNineNineRestrictedHistory (t-1) K r c e

theorem actual_twelve_eighteen_restricted_history
    (t L r c : Nat) (d : Nat → Nat)
    (hL : 5 ≤ L) (hr : r < 2) (hc : c < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [12,18,18,2+2*r+9*c]) :
    TwelveEighteenRestrictedHistory t L r c d := by
  obtain ⟨e,K,he,hKL,hw,hcols,hports⟩ :=
    actual_twelve_eighteen_eighteen_nongrowing_history t L r c d hL hr hc hd hp
  have hportsCopy := hports
  obtain ⟨_hr,_hc,_ho,_hc1,_hc2,_hc3,_hc4,_hz1,_hz2,_hz3,_hz4,hep⟩ := hportsCopy
  have hnext := actual_six_nine_nine_restricted_history (t-1) K r c e
    (by omega) hr hc he hep
  exact ⟨e,K,he,hKL,hw,hcols,hports,hnext⟩

def TwelveEighteenZeroRestrictedHistory
    (t L r : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
    nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    EighteenBranchNongrowingPorts (columnSum e K) K r 0 ∧
    ∃ f H, Canonical (orbit 196 ((t-1)-1)) f H ∧ H = K ∧
      nextWidth (columnSum f H) H = K ∧
      (∀ i, i < K → nextColumns (columnSum f H) H i = columnSum e K i) ∧
      SixNineNineNongrowingPorts (columnSum f H) H (1+r) 0 ∧
      wordPrefix (columnSum f H) 4 = [3,4,9,10+r]

theorem actual_twelve_eighteen_zero_restricted_history
    (t L r : Nat) (d : Nat → Nat)
    (hL : 5 ≤ L) (hr : r < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [12,18,18,2+2*r]) :
    TwelveEighteenZeroRestrictedHistory t L r d := by
  obtain ⟨e,K,he,hKL,hw,hcols,hports,f,H,hf,hHK,hw2,hcols2,b,hfports⟩ :=
    actual_twelve_eighteen_zero_continuation t L r d hL hr hd hp
  have hb := actual_six_nine_nine_nongrowing_boundary_zero
    ((t-1)-1) H (1+r) b f (by omega) hf hfports
  rw [hb] at hfports
  have hfportsCopy := hfports
  obtain ⟨_hb,_ho,_hc1,_hc2,_hc3,_hc4,_hz1,_hz2,_hz3,_hz4,hfp⟩ := hfportsCopy
  have hhalf : (1+r-0)/2 = r := by omega
  have hsource : wordPrefix (columnSum f H) 4 = [3,4,9,10+r] := by
    simpa only [Nat.mul_zero,Nat.add_zero,hhalf] using hfp
  exact ⟨e,K,he,hKL,hw,hcols,hports,f,H,hf,hHK,hw2,hcols2,hfports,hsource⟩

theorem twelve_eighteen_zero_restriction_preserves_continuation
    (t L r : Nat) (d : Nat → Nat)
    (history : TwelveEighteenZeroRestrictedHistory t L r d) :
    TwelveEighteenZeroContinuation t L r d := by
  obtain ⟨e,K,he,hKL,hw,hcols,hports,f,H,hf,hHK,hw2,hcols2,hfports,_hsource⟩ := history
  exact ⟨e,K,he,hKL,hw,hcols,hports,f,H,hf,hHK,hw2,hcols2,0,hfports⟩

/-- The actual zero-boundary source has its fourth column in the original r,c bits. -/
theorem six_nine_nine_zero_ports_source
    (q : Nat → Nat) (K r c : Nat) (hr : r < 2) (hc : c < 2)
    (ports : SixNineNineNongrowingPorts q K (1+r+4*c) 0) :
    wordPrefix q 4 = [3,4,9,10+r+2*c] := by
  obtain ⟨_hb,_ho,_hc1,_hc2,_hc3,_hc4,_hz1,_hz2,_hz3,_hz4,hsource⟩ := ports
  have hhalf : (1+r+4*c-0)/2 = r+2*c := by omega
  have hp : wordPrefix q 4 = [3,4,9,10+(r+2*c)] := by
    simpa only [Nat.mul_zero,Nat.add_zero,hhalf] using hsource
  simpa only [Nat.add_assoc] using hp

def ThreeFourNineGrowingPorts (q : Nat → Nat) (K r c a b z n : Nat) : Prop :=
  a < 2 ∧ b < 2 ∧ z < 2 ∧ n < 2 ∧
    DecimalDigits.carry q K = 1 ∧
    DecimalDigits.carry q 1 = 1 ∧ DecimalDigits.carry q 2 = a ∧
    DecimalDigits.carry q 3 = b ∧ DecimalDigits.carry q 4 = z ∧
    DecimalDigits.carry q (K-1) = a ∧
    DecimalDigits.carry q (K-2) = b ∧
    DecimalDigits.carry q (K-3) = z ∧
    DecimalDigits.carry q (K-4) = n ∧
    wordPrefix q 4 = [12,1+9*a,8+9*b,2+r+2*c+9*z]

theorem three_four_nine_low_growing_ports
    (q : Nat → Nat) (K r c : Nat)
    (ha : Admissible K q) (hK : 4 ≤ K) (hr : r < 2) (hc : c < 2)
    (ho : DecimalDigits.carry q K = 1)
    (hp : wordPrefix (nextColumns q K) 4 = [3,4,9,10+r+2*c]) :
    ∃ a b z n, ThreeFourNineGrowingPorts q K r c a b z n := by
  obtain ⟨h0,_tail⟩ := growing_four_frame 3 4 9 (10+r+2*c)
    (by decide) (by decide) q K ha hK ho hp
  change q 0 = 12 at h0
  have hc1 : DecimalDigits.carry q 1 = 1 := by
    change (q 0+0)/10 = 1
    rw [h0]
  let a := DecimalDigits.carry q (K-1)
  let b := DecimalDigits.carry q (K-2)
  let z := DecimalDigits.carry q (K-3)
  let n := DecimalDigits.carry q (K-4)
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
  have he1 := congrArg (fun w : List Nat => w.getD 1 0) hp
  have he2 := congrArg (fun w : List Nat => w.getD 2 0) hp
  have he3 := congrArg (fun w : List Nat => w.getD 3 0) hp
  change nextColumns q K 1 = 4 at he1
  change nextColumns q K 2 = 9 at he2
  change nextColumns q K 3 = 10+r+2*c at he3
  have hi1 : K-1+1 = K := by omega
  have hi2 : K-2+1 = K-1 := by omega
  have hi3 : K-3+1 = K-2 := by omega
  have hu1 : DecimalDigits.carry q (K-1+1) = 1 := by rw [hi1]; exact ho
  have hu2 : DecimalDigits.carry q (K-2+1) = a := by rw [hi2]
  have hu3 : DecimalDigits.carry q (K-3+1) = b := by rw [hi3]
  obtain ⟨h1,hc2⟩ := growing_actual_interior_balance q K 1 3 1 1 ha
    (by decide) (by omega) ho (by decide) (by decide) (by decide)
    (by simpa using h0) hc1 hu1 he1
  change q 1 = 1+9*a at h1
  change DecimalDigits.carry q 2 = a at hc2
  obtain ⟨h2,hc3⟩ := growing_actual_interior_balance q K 2 1 8 a ha
    (by decide) (by omega) ho (by decide) (by decide) hab h1 hc2 hu2 he2
  change q 2 = 8+9*b at h2
  change DecimalDigits.carry q 3 = b at hc3
  have hout : nextColumns q K 3 = 8+(2+r+2*c) := by omega
  obtain ⟨h3,hc4⟩ := growing_actual_interior_balance q K 3 8 (2+r+2*c) b ha
    (by decide) (by omega) ho (by omega) (by omega) hbb h2 hc3 hu3 hout
  change q 3 = 2+r+2*c+9*z at h3
  change DecimalDigits.carry q 4 = z at hc4
  refine ⟨a,b,z,n,hab,hbb,hzb,hnb,ho,hc1,hc2,hc3,hc4,rfl,rfl,rfl,rfl,?_⟩
  rw [prefix_four,h0,h1,h2,h3]

def ThreeFourNineGrowingHistory
    (t L r c : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K+1 = L ∧
    nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    ∃ a b z n, ThreeFourNineGrowingPorts (columnSum e K) K r c a b z n

theorem actual_three_four_nine_low_growing_history
    (t L r c : Nat) (d : Nat → Nat)
    (hL : 5 ≤ L) (hr : r < 2) (hc : c < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [3,4,9,10+r+2*c]) :
    ThreeFourNineGrowingHistory t L r c d := by
  have ht := actual_width_five_three t L d hL hd
  have h0 := congrArg (fun w : List Nat => w.getD 0 0) hp
  have h1 := congrArg (fun w : List Nat => w.getD 1 0) hp
  change columnSum d L 0 = 3 at h0
  change columnSum d L 1 = 4 at h1
  have hpair : wordPrefix (columnSum d L) 2 = [3,4] := by
    rw [prefix_two,h0,h1]
  obtain ⟨e,K,he,hw,hcols,ho⟩ :=
    actual_three_four_growing_predecessor t L d (by omega) (by omega) hd hpair
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hw
  change DecimalDigits.carry q K = 1 at ho
  have hKL : K+1 = L := by simpa [nextWidth,ho] using hw
  have hip := (image_four q K L d (by omega) hcols).trans hp
  obtain ⟨a,b,z,n,hports⟩ := three_four_nine_low_growing_ports
    q K r c ha (by omega) hr hc ho hip
  exact ⟨e,K,he,hKL,hw,hcols,a,b,z,n,hports⟩

def TwelveEighteenAncestryHistory
    (t L r c : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
    nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    EighteenBranchNongrowingPorts (columnSum e K) K r c ∧
    ∃ f H, Canonical (orbit 196 ((t-1)-1)) f H ∧
      nextWidth (columnSum f H) H = K ∧
      (∀ i, i < K → nextColumns (columnSum f H) H i = columnSum e K i) ∧
      ((H = K ∧ SixNineNineNongrowingPorts (columnSum f H) H (1+r+4*c) 0 ∧
        ThreeFourNineGrowingHistory ((t-1)-1) H r c f) ∨
       (H+1 = K ∧ SixNineNineGrowingCases (columnSum f H) H r c))

theorem actual_twelve_eighteen_ancestry_history
    (t L r c : Nat) (d : Nat → Nat)
    (hL : 5 ≤ L) (hr : r < 2) (hc : c < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [12,18,18,2+2*r+9*c]) :
    TwelveEighteenAncestryHistory t L r c d := by
  obtain ⟨e,K,he,hKL,hw,hcols,hports,hnext⟩ :=
    actual_twelve_eighteen_restricted_history t L r c d hL hr hc hd hp
  obtain ⟨f,H,hf,hw2,hcols2,hmodes⟩ := hnext
  refine ⟨e,K,he,hKL,hw,hcols,hports,f,H,hf,hw2,hcols2,?_⟩
  rcases hmodes with hng | hg
  · obtain ⟨hHK,hfports⟩ := hng
    have hsource := six_nine_nine_zero_ports_source (columnSum f H) H r c hr hc hfports
    have hthird := actual_three_four_nine_low_growing_history
      ((t-1)-1) H r c f (by omega) hr hc hf hsource
    exact Or.inl ⟨hHK,hfports,hthird⟩
  · exact Or.inr hg

theorem twelve_eighteen_ancestry_preserves_restricted_history
    (t L r c : Nat) (d : Nat → Nat)
    (history : TwelveEighteenAncestryHistory t L r c d) :
    TwelveEighteenRestrictedHistory t L r c d := by
  obtain ⟨e,K,he,hKL,hw,hcols,hports,f,H,hf,hw2,hcols2,hmodes⟩ := history
  refine ⟨e,K,he,hKL,hw,hcols,hports,f,H,hf,hw2,hcols2,?_⟩
  rcases hmodes with hng | hg
  · exact Or.inl ⟨hng.1,hng.2.1⟩
  · exact Or.inr hg

def TwelveEighteenZeroThreeStepHistory
    (t L r : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
    nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    EighteenBranchNongrowingPorts (columnSum e K) K r 0 ∧
    ∃ f H, Canonical (orbit 196 ((t-1)-1)) f H ∧ H = K ∧
      nextWidth (columnSum f H) H = K ∧
      (∀ i, i < K → nextColumns (columnSum f H) H i = columnSum e K i) ∧
      SixNineNineNongrowingPorts (columnSum f H) H (1+r) 0 ∧
      wordPrefix (columnSum f H) 4 = [3,4,9,10+r] ∧
      ThreeFourNineGrowingHistory ((t-1)-1) H r 0 f

theorem actual_twelve_eighteen_zero_three_step_history
    (t L r : Nat) (d : Nat → Nat)
    (hL : 5 ≤ L) (hr : r < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [12,18,18,2+2*r]) :
    TwelveEighteenZeroThreeStepHistory t L r d := by
  obtain ⟨e,K,he,hKL,hw,hcols,hports,f,H,hf,hHK,hw2,hcols2,hfports,hsource⟩ :=
    actual_twelve_eighteen_zero_restricted_history t L r d hL hr hd hp
  have hthird := actual_three_four_nine_low_growing_history
    ((t-1)-1) H r 0 f (by omega) hr (by decide) hf (by simpa using hsource)
  exact ⟨e,K,he,hKL,hw,hcols,hports,f,H,hf,hHK,hw2,hcols2,hfports,hsource,hthird⟩

#print axioms actual_six_nine_nine_nongrowing_boundary_zero
#print axioms actual_six_nine_nine_restricted_history
#print axioms six_nine_nine_restriction_preserves_incoming_history
#print axioms actual_twelve_eighteen_restricted_history
#print axioms actual_twelve_eighteen_zero_restricted_history
#print axioms twelve_eighteen_zero_restriction_preserves_continuation
#print axioms six_nine_nine_zero_ports_source
#print axioms three_four_nine_low_growing_ports
#print axioms actual_three_four_nine_low_growing_history
#print axioms actual_twelve_eighteen_ancestry_history
#print axioms twelve_eighteen_ancestry_preserves_restricted_history
#print axioms actual_twelve_eighteen_zero_three_step_history

end Actual196FourteenSourceEighteenRestriction
