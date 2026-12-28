import P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalIncomingMode

/-!
The same actual [9,9,11,...] source has a nongrowing predecessor.
The source-nine ambiguity and every terminal reverse carry are retained.
Eight private structural utilities are exact attributed copies from the
imported HighTerminalIncomingMode source. No inverse evaluator is used.
This source remains pending independent review and strict Lean execution.
-/
namespace Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalNongrowingHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowReturnObstruction
open Actual196NineNineSixteenIncomingModes
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalIncomingMode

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

/-- The same next reverse carry makes the shifted base zero, so the next output is at most ten. -/
theorem nine_nine_large_growing_impossible
    (v : Nat) (hvlarge : 11 ≤ v) (s : List Nat)
    (h : OverflowTail [9,v] s 18 1 1) : False := by
  obtain ⟨a,z,_s1,_hs1,ha,hz,hy,hv,tail⟩ := overflow_uncons h
  obtain ⟨b,w,_s2,_hs2,_hb,hw,hy2,hv2,_tail2⟩ := overflow_uncons tail
  obtain ⟨heq,hlow⟩ := growing_zero_balance 9 1 a z w
    (by decide) ha hz hw hy hv hy2
  rw [hlow,heq] at hv2
  rw [heq] at hy2
  have hbound := growing_output_bounds 0 z v b w hz hw hy2 hv2
  omega

theorem forward_nine_nine_large_nongrowing
    (q : Nat → Nat) (K v : Nat)
    (ha : Admissible K q) (hK : 3 ≤ K) (hv : 11 ≤ v)
    (hp : wordPrefix (nextColumns q K) 3 = [9,9,v]) :
    DecimalDigits.carry q K = 0 := by
  exact short_forward_nongrowing 9 [9,v] (by decide) (by decide)
    (nine_nine_large_growing_impossible v hv) q K ha (by change 3 ≤ K; omega) hp

/-- The supplied actual row determines the same nongrowing predecessor and all forward columns. -/
theorem actual_nine_nine_large_nongrowing_predecessor
    (t L v : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hL : 4 ≤ L) (hv : 11 ≤ v)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [9,9,v]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hip := (image_three q K L d (by omega) hcols).trans hp
  have ho := forward_nine_nine_large_nongrowing q K v ha (by omega) hv hip
  have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
  exact ⟨e,K,he,hKeq,hwidth,hcols,ho⟩

/-- Emitted nine at the second column retains both source-nine and source-fourteen. -/
theorem nine_nine_eleven_nongrowing_prefix
    (s : List Nat) (h : NoOverflow [9,9,11] s 0 0) :
    s = [4,9,15] ∨ s = [4,14,15] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨h0,hzport0,hlow0⟩ := nine_zero_ports a0 z0 ha0 hz0 hy0 hv0
  rw [hlow0,hzport0] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  rcases nine_zero_one_sources a1 z1 ha1 hz1 hy1 hv1 with hsmall | hlarge
  · obtain ⟨h1,hzport1,hlow1⟩ := hsmall
    rw [hlow1,hzport1] at tail1
    obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
    obtain ⟨heq2,_hzport2,_hlow2⟩ := nongrowing_inverse_unique 11 a2 0 1 z2
      (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
    have h2 : a2 = 15 := by simpa using heq2
    cases tail2
    left
    rw [hs0,hs1,hs2,h0,h1,h2]
  · obtain ⟨h1,hzport1,hlow1⟩ := hlarge
    rw [hlow1,hzport1] at tail1
    obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
    obtain ⟨heq2,_hzport2,_hlow2⟩ := nongrowing_inverse_unique 11 a2 1 1 z2
      (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
    have h2 : a2 = 15 := by simpa using heq2
    cases tail2
    right
    rw [hs0,hs1,hs2,h0,h1,h2]

/-- The emitted-nine terminal case has three alternatives, including source nine. -/
theorem nine_one_reverse_sources
    (a b p : Nat) (ha : a < 19) (hb : b < 2) (hp : p < 2)
    (hy : SevenColumn.carry a p = 1-b)
    (hv : 9 = lowDigit a 1 + lowDigit a p) :
    (b = 0 ∧ a = 14 ∧ p = 0 ∧ SevenColumn.carry a 1 = 1) ∨
    (b = 1 ∧ a = 4 ∧ p = 0 ∧ SevenColumn.carry a 1 = 0) ∨
    (b = 1 ∧ a = 9 ∧ p = 0 ∧ SevenColumn.carry a 1 = 1) := by
  have hb' : b = 0 ∨ b = 1 := by omega
  have hp' : p = 0 ∨ p = 1 := by omega
  have hm0 := Nat.mod_add_div a 10
  have hm1 := Nat.mod_add_div (a+1) 10
  rcases hb' with rfl | rfl <;> rcases hp' with rfl | rfl <;>
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at * <;> omega

/-- The eight/seventeen terminal case fixes the same reverse port without dropping either input bit. -/
theorem eight_seventeen_one_reverse_source
    (a b z p : Nat) (ha : a < 19) (hb : b < 2) (hz : z < 2) (hp : p < 2)
    (hy : SevenColumn.carry a p = 1-b)
    (hv : 8+9*z = lowDigit a 1 + lowDigit a p) :
    a = 13-10*b+5*z ∧ p = 1-z ∧ SevenColumn.carry a 1 = 1-b := by
  have hb' : b = 0 ∨ b = 1 := by omega
  have hz' : z = 0 ∨ z = 1 := by omega
  have hp' : p = 0 ∨ p = 1 := by omega
  have hm0 := Nat.mod_add_div a 10
  have hm1 := Nat.mod_add_div (a+1) 10
  rcases hb' with rfl | rfl <;> rcases hz' with rfl | rfl <;>
    rcases hp' with rfl | rfl <;>
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at * <;>
    refine ⟨?_,?_,?_⟩ <;> omega

/-- Every port belongs to the same actual nongrowing source. -/
def NineNineElevenNongrowingPorts (q : Nat → Nat) (K b p : Nat) : Prop :=
  b < 2 ∧ p < 2 ∧
    b = DecimalDigits.carry q 2 ∧ p = DecimalDigits.carry q (K-4) ∧
    DecimalDigits.carry q 1 = 0 ∧ DecimalDigits.carry q 3 = 1 ∧
    DecimalDigits.carry q (K-1) = 1 ∧
    DecimalDigits.carry q (K-2) = 1 ∧
    DecimalDigits.carry q (K-3) = 1-b ∧
    SevenColumn.carry (q 3) p = 1-b

/-- Both original terminal arms survive; the r=0,b=1 source-nine ambiguity remains explicit. -/
def NineNineElevenNongrowingSources
    (r z : Nat) (q : Nat → Nat) (b p : Nat) : Prop :=
  (r = 0 ∧ p = 0 ∧
    ((b = 0 ∧ wordPrefix q 4 = [4,9,15,14] ∧ DecimalDigits.carry q 4 = 1) ∨
      (b = 1 ∧
        ((wordPrefix q 4 = [4,14,15,4] ∧ DecimalDigits.carry q 4 = 0) ∨
          (wordPrefix q 4 = [4,14,15,9] ∧ DecimalDigits.carry q 4 = 1))))) ∨
  (r = 1 ∧ p = 1-z ∧
    wordPrefix q 4 = [4,9+5*b,15,13-10*b+5*z] ∧
    DecimalDigits.carry q 4 = 1-b)

/-- The prefix and all terminal ports are taken from the same actual nongrowing source. -/
theorem nine_nine_eleven_forward_nongrowing_prefix_ports
    (q : Nat → Nat) (K u : Nat)
    (ha : Admissible K q) (hK : 4 ≤ K)
    (ho : DecimalDigits.carry q K = 0)
    (hp : wordPrefix (nextColumns q K) 4 = [9,9,11,u]) :
    ∃ b p, NineNineElevenNongrowingPorts q K b p ∧
      wordPrefix q 3 = [4,9+5*b,15] ∧ q 3 < 19 ∧
      u = lowDigit (q 3) 1 + lowDigit (q 3) p := by
  have hp3 := congrArg (List.take 3) hp
  change wordPrefix (nextColumns q K) 3 = [9,9,11] at hp3
  have hno := nongrowing_prefix q K 3 [9,9,11] ha (by omega) ho hp3
  have hchoice : ∃ b, b < 2 ∧ wordPrefix q 3 = [4,9+5*b,15] := by
    rcases nine_nine_eleven_nongrowing_prefix _ hno with hs | hs
    · exact ⟨0,by decide,by simpa using hs⟩
    · exact ⟨1,by decide,by simpa using hs⟩
  obtain ⟨b,hb,hprefix⟩ := hchoice
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hprefix
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hprefix
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) hprefix
  change q 0 = 4 at h0
  change q 1 = 9+5*b at h1
  change q 2 = 15 at h2
  have he0 := congrArg (fun s : List Nat => s.getD 0 0) hp
  have he1 := congrArg (fun s : List Nat => s.getD 1 0) hp
  have he2 := congrArg (fun s : List Nat => s.getD 2 0) hp
  have he3 := congrArg (fun s : List Nat => s.getD 3 0) hp
  change nextColumns q K 0 = 9 at he0
  change nextColumns q K 1 = 9 at he1
  change nextColumns q K 2 = 11 at he2
  change nextColumns q K 3 = u at he3
  have hb' : b = 0 ∨ b = 1 := by omega
  have hc1 : DecimalDigits.carry q 1 = 0 := by
    change (q 0+0)/10 = 0
    rw [h0]
  have hc2 : DecimalDigits.carry q 2 = b := by
    change (q 1+DecimalDigits.carry q 1)/10 = b
    rw [h1,hc1]
    rcases hb' with rfl | rfl <;> decide
  have hc3 : DecimalDigits.carry q 3 = 1 := by
    change (q 2+DecimalDigits.carry q 2)/10 = 1
    rw [h2,hc2]
    rcases hb' with rfl | rfl <;> decide
  have hr1bound := DecimalDigits.carry_bounded q K ha.2.2.1 (K-1) (by omega)
  have hr2bound := DecimalDigits.carry_bounded q K ha.2.2.1 (K-2) (by omega)
  have hr3bound := DecimalDigits.carry_bounded q K ha.2.2.1 (K-3) (by omega)
  have em0 := folded_emission_no_overflow q K 0 (by omega) ha.2.2.2.1 ho
  change nextColumns q K 0 =
    (q 0+0)%10 + (q 0+DecimalDigits.carry q (K-1))%10 at em0
  rw [he0,h0] at em0
  have hr1 : DecimalDigits.carry q (K-1) = 1 := by
    have hbit : DecimalDigits.carry q (K-1) = 0 ∨
        DecimalDigits.carry q (K-1) = 1 := by omega
    rcases hbit with hz | hone
    · rw [hz] at em0
      omega
    · exact hone
  have hi1 : K-1-1 = K-2 := by omega
  have hi2 : K-1-2 = K-3 := by omega
  have hi3 : K-1-3 = K-4 := by omega
  have em1 := folded_emission_no_overflow q K 1 (by omega) ha.2.2.2.1 ho
  rw [hi1,he1,h1,hc1] at em1
  have hr2 : DecimalDigits.carry q (K-2) = 1 := by
    have hbit : DecimalDigits.carry q (K-2) = 0 ∨
        DecimalDigits.carry q (K-2) = 1 := by omega
    rcases hbit with hz | hone
    · rcases hb' with hbzero | hbone
      · simp only [hz,hbzero] at em1
        omega
      · simp only [hz,hbone] at em1
        omega
    · exact hone
  have em2 := folded_emission_no_overflow q K 2 (by omega) ha.2.2.2.1 ho
  rw [hi2,he2,h2,hc2] at em2
  have hr3 : DecimalDigits.carry q (K-3) = 1-b := by
    have hbit : DecimalDigits.carry q (K-3) = 0 ∨
        DecimalDigits.carry q (K-3) = 1 := by omega
    rcases hb' with hbzero | hbone <;> rcases hbit with hz | hone
    · simp only [hbzero,hz] at em2 ⊢
      omega
    · simp only [hbzero,hone] at em2 ⊢
      omega
    · simp only [hbone,hz] at em2 ⊢
      omega
    · simp only [hbone,hone] at em2 ⊢
      omega
  let p := DecimalDigits.carry q (K-4)
  have hpbit : p < 2 := by
    have hbound := DecimalDigits.carry_bounded q K ha.2.2.1 (K-4) (by omega)
    change DecimalDigits.carry q (K-4) < 2
    omega
  have ht := (folded_carry_transition q K 3 (by omega) ha.2.2.2.1).2
  rw [hi3,hr3] at ht
  have hy : SevenColumn.carry (q 3) p = 1-b := by
    change (q 3+DecimalDigits.carry q (K-4))/10 = 1-b
    exact ht.symm
  have em3 := folded_emission_no_overflow q K 3 (by omega) ha.2.2.2.1 ho
  have hu : u = lowDigit (q 3) 1 + lowDigit (q 3) p := by
    change u = (q 3+1)%10 + (q 3+DecimalDigits.carry q (K-4))%10
    simpa only [hi3,he3,hc3] using em3
  have hq3 : q 3 < 19 := by
    have hbound := ha.2.2.1 3 (by omega)
    omega
  exact ⟨b,p,⟨hb,hpbit,hc2.symm,rfl,hc1,hc3,hr1,hr2,hr3,hy⟩,
    hprefix,hq3,hu⟩

/-- Extend the supplied terminal source without choosing new ports for its older columns. -/
theorem actual_nine_nine_eleven_terminal_predecessor
    (t L r z s : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hL : 4 ≤ L) (hz : z < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hsource : TenNineOneGrowingSources r (columnSum d L) z s) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      ∃ b p, NineNineElevenNongrowingPorts (columnSum e K) K b p ∧
        NineNineElevenNongrowingSources r z (columnSum e K) b p := by
  have hp3 : wordPrefix (columnSum d L) 3 = [9,9,11] := by
    rcases hsource with hs | hs
    · obtain ⟨_hr,_hz,_hs,hpref,_hc⟩ := hs
      have hh := congrArg (List.take 3) hpref
      exact hh
    · obtain ⟨_hr,hpref,_hc⟩ := hs
      have hh := congrArg (List.take 3) hpref
      exact hh
  obtain ⟨e,K,he,hKeq,hwidth,hcols,ho⟩ :=
    actual_nine_nine_large_nongrowing_predecessor t L 11 d ht hL (by decide) hd hp3
  let q := columnSum e K
  let u := columnSum d L 3
  have hp4 : wordPrefix (columnSum d L) 4 = [9,9,11,u] := by
    have h0 := congrArg (fun s : List Nat => s.getD 0 0) hp3
    have h1 := congrArg (fun s : List Nat => s.getD 1 0) hp3
    have h2 := congrArg (fun s : List Nat => s.getD 2 0) hp3
    change columnSum d L 0 = 9 at h0
    change columnSum d L 1 = 9 at h1
    change columnSum d L 2 = 11 at h2
    rw [prefix_four,h0,h1,h2]
  have hip := (image_four q K L d hL hcols).trans hp4
  obtain ⟨b,p,hports,hprefix,ha3,hemitted⟩ :=
    nine_nine_eleven_forward_nongrowing_prefix_ports q K u
      (canonical_admissible _ _ _ he) (by omega) ho hip
  have hkeep := hports
  obtain ⟨hb,hp,_hbactual,_hpactual,_hc1,hc3,_hr1,_hr2,_hr3,hy⟩ := hports
  have h0 := congrArg (fun xs : List Nat => xs.getD 0 0) hprefix
  have h1 := congrArg (fun xs : List Nat => xs.getD 1 0) hprefix
  have h2 := congrArg (fun xs : List Nat => xs.getD 2 0) hprefix
  change q 0 = 4 at h0
  change q 1 = 9+5*b at h1
  change q 2 = 15 at h2
  have hl4 : DecimalDigits.carry q 4 = SevenColumn.carry (q 3) 1 := by
    change (q 3+DecimalDigits.carry q 3)/10 = (q 3+1)/10
    rw [hc3]
  have hnew : NineNineElevenNongrowingSources r z q b p := by
    rcases hsource with hs | hs
    · obtain ⟨hrzero,_hz,_hs,hpref,_hc⟩ := hs
      have hu9 := congrArg (fun xs : List Nat => xs.getD 3 0) hpref
      change u = 9 at hu9
      have h9 : 9 = lowDigit (q 3) 1 + lowDigit (q 3) p := by
        simpa only [hu9] using hemitted
      rcases nine_one_reverse_sources (q 3) b p ha3 hb hp hy h9 with hsmall | hfour | hnine
      · obtain ⟨hbzero,haeq,hpzero,hlow⟩ := hsmall
        have hnewprefix : wordPrefix q 4 = [4,9,15,14] := by
          rw [prefix_four,h0,h1,h2,haeq,hbzero]
        exact Or.inl ⟨hrzero,hpzero,Or.inl ⟨hbzero,hnewprefix,hl4.trans hlow⟩⟩
      · obtain ⟨hbone,haeq,hpzero,hlow⟩ := hfour
        have hnewprefix : wordPrefix q 4 = [4,14,15,4] := by
          rw [prefix_four,h0,h1,h2,haeq,hbone]
        exact Or.inl ⟨hrzero,hpzero,Or.inr ⟨hbone,Or.inl ⟨hnewprefix,hl4.trans hlow⟩⟩⟩
      · obtain ⟨hbone,haeq,hpzero,hlow⟩ := hnine
        have hnewprefix : wordPrefix q 4 = [4,14,15,9] := by
          rw [prefix_four,h0,h1,h2,haeq,hbone]
        exact Or.inl ⟨hrzero,hpzero,Or.inr ⟨hbone,Or.inr ⟨hnewprefix,hl4.trans hlow⟩⟩⟩
    · obtain ⟨hrone,hpref,_hc⟩ := hs
      have hu8 := congrArg (fun xs : List Nat => xs.getD 3 0) hpref
      change u = 8+9*z at hu8
      have h8 : 8+9*z = lowDigit (q 3) 1 + lowDigit (q 3) p := by
        simpa only [hu8] using hemitted
      obtain ⟨haeq,hpeq,hlow⟩ :=
        eight_seventeen_one_reverse_source (q 3) b z p ha3 hb hz hp hy h8
      have hnewprefix : wordPrefix q 4 = [4,9+5*b,15,13-10*b+5*z] := by
        rw [prefix_four,h0,h1,h2,haeq]
      exact Or.inr ⟨hrone,hpeq,hnewprefix,hl4.trans hlow⟩
  exact ⟨e,K,he,hKeq,hwidth,hcols,ho,b,p,hkeep,hnew⟩

def HighTerminalNongrowingHistory (t L : Nat) (d : Nat → Nat) : Prop :=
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
                      NineNineElevenNongrowingSources r z (columnSum a P) b p

/-- Append one genuine nongrowing row to the identical retained v,N source. -/
theorem refine_high_terminal_nongrowing_history
    (t L : Nat) (d : Nat → Nat) (ht : 10 ≤ t)
    (history : HighTerminalIncomingHistory t L d) :
    HighTerminalNongrowingHistory t L d := by
  obtain ⟨hp,e,K,he,hK,hew,hec,heo,hep,
    f,H,hf,hH,hfw,hfc,hfo,hfp,
    g,J,hg,hJ,hgw,hgc,hgo,hgp,
    h,M,hh,hM,hMsix,hhw,hhc,hho,r,s,hports,hsource,
    v,N,hv,hN,hNfive,hvw,hvc,hvo,z,w,hvports,hvsource⟩ := history
  obtain ⟨a,P,ha,hP,haw,hac,hao,b,p,hanewports,hanewsource⟩ :=
    actual_nine_nine_eleven_terminal_predecessor (t-5) N r z w v
      (by omega) (by omega) hvports.1 hv hvsource
  have htime : t-5-1 = t-6 := by omega
  have ha' : Canonical (orbit 196 (t-6)) a P := by
    simpa only [htime] using ha
  exact ⟨hp,e,K,he,hK,hew,hec,heo,hep,
    f,H,hf,hH,hfw,hfc,hfo,hfp,
    g,J,hg,hJ,hgw,hgc,hgo,hgp,
    h,M,hh,hM,hMsix,hhw,hhc,hho,r,s,hports,hsource,
    v,N,hv,hN,hNfive,hvw,hvc,hvo,z,w,hvports,hvsource,
    a,P,ha',hP,by omega,haw,hac,hao,b,p,hanewports,hanewsource⟩

theorem high_terminal_nongrowing_preserves_incoming
    (t L : Nat) (d : Nat → Nat)
    (history : HighTerminalNongrowingHistory t L d) :
    HighTerminalIncomingHistory t L d := by
  obtain ⟨hp,e,K,he,hK,hew,hec,heo,hep,
    f,H,hf,hH,hfw,hfc,hfo,hfp,
    g,J,hg,hJ,hgw,hgc,hgo,hgp,
    h,M,hh,hM,hMsix,hhw,hhc,hho,r,s,hports,hsource,
    v,N,hv,hN,hNfive,hvw,hvc,hvo,z,w,hvports,hvsource,_hnext⟩ := history
  exact ⟨hp,e,K,he,hK,hew,hec,heo,hep,
    f,H,hf,hH,hfw,hfc,hfo,hfp,
    g,J,hg,hJ,hgw,hgc,hgo,hgp,
    h,M,hh,hM,hMsix,hhw,hhc,hho,r,s,hports,hsource,
    v,N,hv,hN,hNfive,hvw,hvc,hvo,z,w,hvports,hvsource⟩

theorem actual_eight_four_nine_four_nongrowing_history
    (t L : Nat) (d : Nat → Nat)
    (ht : 10 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [8,4,9,4]) :
    HighTerminalNongrowingHistory t L d := by
  apply refine_high_terminal_nongrowing_history t L d ht
  exact actual_eight_four_nine_four_incoming_history t L d ht hL hd hp

def SevenFamilyHighTerminalNongrowingGrowingTwoStepHistory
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
          (b = 1 → HighTerminalNongrowingHistory (t-2) H f)

def HighTerminalNongrowingGrowingFirstSixEightEightHistory (u t L : Nat) (d : Nat → Nat) : Prop :=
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
          SevenFamilyHighTerminalNongrowingGrowingTwoStepHistory u a b c (t-2) H f

def HighTerminalNongrowingGrowingFirstTerminalEightStepHistory (w t L : Nat) (d : Nat → Nat) : Prop :=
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
              HighTerminalNongrowingGrowingFirstSixEightEightHistory u (t-4) N h

def HighTerminalNongrowingGrowingFirstTerminalBranchHistory
    (v w c t L : Nat) (d : Nat → Nat) : Prop :=
  c = 1 ∧ v = 0 ∧
    ∃ r, wordPrefix (columnSum d L) 4 = [14,3,3,12+w] ∧
      BranchGrowingFourth 0 w 1 0 (12+w) 1 r ∧ HighTerminalNongrowingGrowingFirstTerminalEightStepHistory w t L d

def HighTerminalNongrowingGrowingFirstTerminalNongrowingHistory (a b c v w t L : Nat) (d : Nat → Nat) : Prop :=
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
      a = 1 ∧ b = 1 ∧ HighTerminalNongrowingGrowingFirstTerminalBranchHistory v w c (t-1) K e))

def HighTerminalNongrowingGrowingFirstTerminalNextHistory (a b c v w t L : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
    nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    ((DecimalDigits.carry (columnSum e K) K = 0 ∧ K = L ∧
      wordPrefix (columnSum e K) 4 =
        [5,3+5*a,10*(1-a)+(3+v+9*b)/2,
          10*((3+v+9*b)%2)+(3+a+2*v+w+9*c)/2] ∧
      HighTerminalNongrowingGrowingFirstTerminalNongrowingHistory a b c v w (t-1) K e) ∨
     (DecimalDigits.carry (columnSum e K) K = 1 ∧ K+1 = L ∧
      a = 0 ∧ b = 1 ∧ NextGrowingSources v w c (wordPrefix (columnSum e K) 4)))

def HighTerminalNongrowingGrowingFirstTerminalOriginalBranchHistory (t L : Nat) (d : Nat → Nat) (r z : Nat) : Prop :=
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
                      HighTerminalNongrowingGrowingFirstTerminalNextHistory a b c v w (t-7) R l) ∨
         (DecimalDigits.carry (columnSum g J) J = 0 ∧ J = H ∧
          wordPrefix (columnSum g J) 5 = [1,5,7,5+r,10+(5+5*r+3*z)/2] ∧
          r = 0 ∧ z = 0))

/-- Retain the same f,H and all earlier fields, refining only its existing b=1 history. -/
theorem refine_seven_family_high_terminal_nongrowing_history
    (t L u a b c : Nat) (d : Nat → Nat)
    (ht : 12 ≤ t) (_hL : 4 ≤ L) (_hu : u = 9 ∨ u = 14)
    (_ha : a < 2) (_hb : b < 2) (_hc : c < 2)
    (_hd : Canonical (orbit 196 t) d L)
    (_hp : wordPrefix (columnSum d L) 4 =
      [7,11+4*a,10*a+2+5*b,10*(1-b)+(u-6+9*c-a)/2])
    (history : SevenFamilyHighTerminalIncomingGrowingTwoStepHistory u a b c t L d) :
    SevenFamilyHighTerminalNongrowingGrowingTwoStepHistory u a b c t L d := by
  obtain ⟨hrestr,e,K,he,hwidth,hcols,ho,hK,x,y,z,r,hports,hzero,hsecond,hshape,
    hbit,hmiddle,hhigh,hterminal,haone,f,H,hf,hH,hfwidth,hfcols,hfo,hchain,hprevious⟩ := history
  have hnext : b = 1 → HighTerminalNongrowingHistory (t-2) H f := by
    intro hbone
    exact refine_high_terminal_nongrowing_history (t-2) H f (by omega) (hprevious hbone)
  exact ⟨hrestr,e,K,he,hwidth,hcols,ho,hK,x,y,z,r,hports,hzero,hsecond,hshape,
    hbit,hmiddle,hhigh,hterminal,haone,f,H,hf,hH,hfwidth,hfcols,hfo,hchain,hnext⟩

theorem high_terminal_nongrowing_family_history_preserves_incoming
    (u a b c t L : Nat) (d : Nat → Nat)
    (history : SevenFamilyHighTerminalNongrowingGrowingTwoStepHistory u a b c t L d) :
    SevenFamilyHighTerminalIncomingGrowingTwoStepHistory u a b c t L d := by
  obtain ⟨hrestr,e,K,he,hwidth,hcols,ho,hK,x,y,z,r,hports,hzero,hsecond,hshape,
    hbit,hmiddle,hhigh,hterminal,haone,f,H,hf,hH,hfwidth,hfcols,hfo,hchain,hnext⟩ := history
  have hprevious : b = 1 → HighTerminalIncomingHistory (t-2) H f := by
    intro hbone
    exact high_terminal_nongrowing_preserves_incoming (t-2) H f (hnext hbone)
  exact ⟨hrestr,e,K,he,hwidth,hcols,ho,hK,x,y,z,r,hports,hzero,hsecond,hshape,
    hbit,hmiddle,hhigh,hterminal,haone,f,H,hf,hH,hfwidth,hfcols,hfo,hchain,hprevious⟩

theorem high_terminal_nongrowing_family_bone_width
    (u a b c t L : Nat) (d : Nat → Nat)
    (hb : b = 1)
    (history : SevenFamilyHighTerminalNongrowingGrowingTwoStepHistory u a b c t L d) :
    8 ≤ L := by
  exact high_terminal_incoming_family_bone_width u a b c t L d hb
    (high_terminal_nongrowing_family_history_preserves_incoming u a b c t L d history)

theorem actual_seven_family_high_terminal_nongrowing_history
    (t L u a b c : Nat) (d : Nat → Nat)
    (ht : 12 ≤ t) (hL : 4 ≤ L)
    (hu : u = 9 ∨ u = 14) (ha : a < 2) (hb : b < 2) (hc : c < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 =
      [7,11+4*a,10*a+2+5*b,10*(1-b)+(u-6+9*c-a)/2]) :
    SevenFamilyHighTerminalNongrowingGrowingTwoStepHistory u a b c t L d := by
  apply refine_seven_family_high_terminal_nongrowing_history t L u a b c d ht hL hu ha hb hc hd hp
  exact actual_seven_family_high_terminal_incoming_history t L u a b c d
    (by omega) hL hu ha hb hc hd hp

theorem refine_six_eight_eight_high_terminal_nongrowing_history
    (t L u : Nat) (d : Nat → Nat)
    (ht : 14 ≤ t) (hL : 5 ≤ L)
    (history : HighTerminalIncomingGrowingFirstSixEightEightHistory u t L d) :
    HighTerminalNongrowingGrowingFirstSixEightEightHistory u t L d := by
  obtain ⟨hu,e,K,he,hwidth,hcols,ho,hK,a,b,c,r,hports,hE,
    f,H,hf,hH,hfwidth,hfcols,hfo,hF,hprevious⟩ := history
  have hnext := refine_seven_family_high_terminal_nongrowing_history (t-2) H u a b c f
    (by omega) (by omega) hu hports.1 hports.2.1 hports.2.2.1 hf hF hprevious
  exact ⟨hu,e,K,he,hwidth,hcols,ho,hK,a,b,c,r,hports,hE,
    f,H,hf,hH,hfwidth,hfcols,hfo,hF,hnext⟩

theorem high_terminal_nongrowing_six_eight_eight_history_preserves_incoming
    (u t L : Nat) (d : Nat → Nat)
    (history : HighTerminalNongrowingGrowingFirstSixEightEightHistory u t L d) :
    HighTerminalIncomingGrowingFirstSixEightEightHistory u t L d := by
  obtain ⟨hu,e,K,he,hwidth,hcols,ho,hK,a,b,c,r,hports,hE,
    f,H,hf,hH,hfwidth,hfcols,hfo,hF,hprevious⟩ := history
  have hprior := high_terminal_nongrowing_family_history_preserves_incoming
    u a b c (t-2) H f hprevious
  exact ⟨hu,e,K,he,hwidth,hcols,ho,hK,a,b,c,r,hports,hE,
    f,H,hf,hH,hfwidth,hfcols,hfo,hF,hprior⟩

theorem actual_six_eight_eight_high_terminal_nongrowing_history
    (t L u : Nat) (d : Nat → Nat)
    (ht : 14 ≤ t) (hL : 4 ≤ L) (hu : u = 9 ∨ u = 14)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [6,8,8,u]) :
    HighTerminalNongrowingGrowingFirstSixEightEightHistory u t L d := by
  have hLfive := six_eight_eight_width u L (columnSum d L)
    hu hL (canonical_admissible _ _ _ hd) hp
  apply refine_six_eight_eight_high_terminal_nongrowing_history t L u d ht hLfive
  exact actual_six_eight_eight_high_terminal_incoming_history t L u d (by omega) hL hu hd hp

theorem refine_terminal_high_terminal_nongrowing_history
    (w t L : Nat) (d : Nat → Nat)
    (ht : 18 ≤ t) (hL : 5 ≤ L)
    (history : HighTerminalIncomingGrowingFirstTerminalEightStepHistory w t L d) :
    HighTerminalNongrowingGrowingFirstTerminalEightStepHistory w t L d := by
  obtain ⟨e,K,he,hKeq,hewidth,hecols,heo,hE,
    f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
    g,J,hg,hJeq,hgwidth,hgcols,hgo,p,hpbit,hG,hl3,hl4,hr3,hr4,hpone,
    h,N,hh,hNeq,hhwidth,hhcols,hho,u,hu,hU,hh3,hhrev3,hhrev4,hcases,hprevious⟩ := history
  have hNfive := six_eight_eight_width u N (columnSum h N)
    hu (by omega) (canonical_admissible _ _ _ hh) hU
  have hearlier := refine_six_eight_eight_high_terminal_nongrowing_history (t-4) N u h
    (by omega) hNfive hprevious
  exact ⟨e,K,he,hKeq,hewidth,hecols,heo,hE,
    f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
    g,J,hg,hJeq,hgwidth,hgcols,hgo,p,hpbit,hG,hl3,hl4,hr3,hr4,hpone,
    h,N,hh,hNeq,hhwidth,hhcols,hho,u,hu,hU,hh3,hhrev3,hhrev4,hcases,hearlier⟩

theorem actual_terminal_high_terminal_nongrowing_history
    (t L w : Nat) (d : Nat → Nat)
    (ht : 18 ≤ t) (hL : 4 ≤ L) (hw : w ≤ 1)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [14,3,3,12+w]) :
    HighTerminalNongrowingGrowingFirstTerminalEightStepHistory w t L d := by
  have hLfive := fourteen_terminal_width w L (columnSum d L)
    hw hL (canonical_admissible _ _ _ hd) hp
  apply refine_terminal_high_terminal_nongrowing_history w t L d ht hLfive
  exact actual_terminal_high_terminal_incoming_history t L w d (by omega) hL hw hd hp

theorem refine_terminal_branch_high_terminal_nongrowing_history
    (v w c t L : Nat) (d : Nat → Nat)
    (hw : w ≤ 1) (ht : 18 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (history : HighTerminalIncomingGrowingFirstTerminalBranchHistory v w c t L d) :
    HighTerminalNongrowingGrowingFirstTerminalBranchHistory v w c t L d := by
  obtain ⟨hc,hv,r,hp,hterminal,hprevious⟩ := history
  have hLfive := fourteen_terminal_width w L (columnSum d L)
    hw hL (canonical_admissible _ _ _ hd) hp
  have hnew := refine_terminal_high_terminal_nongrowing_history w t L d ht hLfive hprevious
  exact ⟨hc,hv,r,hp,hterminal,hnew⟩

theorem actual_both_ports_high_terminal_nongrowing_terminal_history
    (v w c t L : Nat) (d : Nat → Nat)
    (hw : w ≤ 1) (ht : 18 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hs : BothPortsBranchGrowingSources v w c (wordPrefix (columnSum d L) 4)) :
    HighTerminalNongrowingGrowingFirstTerminalBranchHistory v w c t L d := by
  apply refine_terminal_branch_high_terminal_nongrowing_history v w c t L d hw ht hL hd
  exact actual_both_ports_high_terminal_incoming_terminal_history v w c t L d
    hw (by omega) hL hd hs

theorem refine_nongrowing_branch_high_terminal_nongrowing_history
    (a b c v w t L : Nat) (d : Nat → Nat)
    (hw : w ≤ 1) (ht : 19 ≤ t) (hL : 5 ≤ L)
    (history : HighTerminalIncomingGrowingFirstTerminalNongrowingHistory a b c v w t L d) :
    HighTerminalNongrowingGrowingFirstTerminalNongrowingHistory a b c v w t L d := by
  obtain ⟨e,K,he,hwidth,hcols,hchoice⟩ := history
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  rcases hchoice with hN | hG
  · exact Or.inl hN
  · obtain ⟨ho,hK,ha,hb,hprevious⟩ := hG
    have hnew := refine_terminal_branch_high_terminal_nongrowing_history v w c (t-1) K e
      hw (by omega) (by omega) he hprevious
    exact Or.inr ⟨ho,hK,ha,hb,hnew⟩

theorem actual_five_three_plus_high_terminal_nongrowing_history
    (a b c v w t L : Nat) (d : Nat → Nat)
    (ha : a < 2) (hb : b < 2) (hc : c < 2)
    (hv : v ≤ 1) (hw : w ≤ 1) (ht : 19 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 =
      [5,3+5*a,10*(1-a)+(3+v+9*b)/2,
        10*((3+v+9*b)%2)+(3+a+2*v+w+9*c)/2]) :
    HighTerminalNongrowingGrowingFirstTerminalNongrowingHistory a b c v w t L d := by
  have hLfive := five_three_plus_width a b c v w L (columnSum d L)
    ha hb hc hv hw hL (canonical_admissible _ _ _ hd) hp
  apply refine_nongrowing_branch_high_terminal_nongrowing_history a b c v w t L d hw ht hLfive
  exact actual_five_three_plus_high_terminal_incoming_history a b c v w t L d
    ha hb hc hv hw (by omega) hL hd hp

theorem refine_next_high_terminal_nongrowing_history
    (a b c v w t L : Nat) (d : Nat → Nat)
    (ha : a < 2) (hb : b < 2) (hc : c < 2)
    (hv : v ≤ 1) (hw : w ≤ 1) (ht : 20 ≤ t) (hL : 4 ≤ L)
    (history : HighTerminalIncomingGrowingFirstTerminalNextHistory a b c v w t L d) :
    HighTerminalNongrowingGrowingFirstTerminalNextHistory a b c v w t L d := by
  obtain ⟨e,K,he,hwidth,hcols,hchoice⟩ := history
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  rcases hchoice with hN | hG
  · obtain ⟨ho,hK,hsource,hprevious⟩ := hN
    have hKfive := five_three_plus_width a b c v w K (columnSum e K)
      ha hb hc hv hw (by omega) (canonical_admissible _ _ _ he) hsource
    have hnext := refine_nongrowing_branch_high_terminal_nongrowing_history a b c v w (t-1) K e
      hw (by omega) hKfive hprevious
    exact Or.inl ⟨ho,hK,hsource,hnext⟩
  · exact Or.inr hG

theorem refine_third_high_terminal_nongrowing_history
    (t L : Nat) (d : Nat → Nat) (r z : Nat)
    (ht : 27 ≤ t) (hL : 6 ≤ L)
    (history : HighTerminalIncomingGrowingFirstTerminalOriginalBranchHistory t L d r z) :
    HighTerminalNongrowingGrowingFirstTerminalOriginalBranchHistory t L d r z := by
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
    have hnext := refine_next_high_terminal_nongrowing_history a b c v w (t-7) R l
      ha hb hc (by omega) (by omega) (by omega) hR hprevious
    exact Or.inl ⟨hgo,hJeq,v,w,k,hv,hw,hk,hGprefix,
      h,N,hh,hNeq,hhwidth,hhcols,hho,hHprefix,hbound,
      i,P,hi,hPeq,hiwidth,hicols,hio,hI,
      j,Q,hj,hQeq,hjwidth,hjcols,hjo,hT,
      l,R,hl,hReq,hlwidth,hlcols,hlo,a,b,c,ha,hb,hc,hU,hnext⟩
  · exact Or.inr hN

theorem actual_zero_ports_third_high_terminal_nongrowing_history
    (t L : Nat) (d : Nat → Nat) (r z : Nat)
    (ht : 27 ≤ t) (hL : 6 ≤ L) (hr : r ≤ 1) (hz : z ≤ 1)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [10,3,0,8+9*r,5+9*z]) :
    HighTerminalNongrowingGrowingFirstTerminalOriginalBranchHistory t L d r z := by
  apply refine_third_high_terminal_nongrowing_history t L d r z ht hL
  exact actual_zero_ports_third_high_terminal_incoming_history t L d r z
    (by omega) hL hr hz hd hp

theorem actual_nine_thirteen_bzero_third_high_terminal_nongrowing_history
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
                HighTerminalNongrowingGrowingFirstTerminalOriginalBranchHistory (t-4) N h r z))) := by
  obtain ⟨e,K,he,hwidth,hcols,hchoice⟩ :=
    actual_nine_thirteen_bzero_third_high_terminal_incoming_history t L d
      (by omega) hL hd hp
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  rcases hchoice with hG | hN
  · exact Or.inl hG
  · obtain ⟨heo,hKeq,hE,f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
      g,J,hg,hJeq,hgwidth,hgcols,hgo,hGprefix,
      h,N,hh,hNeq,hhwidth,hhcols,hho,r,z,hr,hz,hV,htail⟩ := hN
    have hrefined := refine_third_high_terminal_nongrowing_history (t-4) N h r z
      (by omega) (by omega) htail
    exact Or.inr ⟨heo,hKeq,hE,f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
      g,J,hg,hJeq,hgwidth,hgcols,hgo,hGprefix,
      h,N,hh,hNeq,hhwidth,hhcols,hho,r,z,hr,hz,hV,hrefined⟩

#print axioms nine_nine_large_growing_impossible
#print axioms forward_nine_nine_large_nongrowing
#print axioms actual_nine_nine_large_nongrowing_predecessor
#print axioms nine_nine_eleven_nongrowing_prefix
#print axioms nine_one_reverse_sources
#print axioms eight_seventeen_one_reverse_source
#print axioms nine_nine_eleven_forward_nongrowing_prefix_ports
#print axioms actual_nine_nine_eleven_terminal_predecessor
#print axioms refine_high_terminal_nongrowing_history
#print axioms high_terminal_nongrowing_preserves_incoming
#print axioms actual_eight_four_nine_four_nongrowing_history
#print axioms refine_seven_family_high_terminal_nongrowing_history
#print axioms high_terminal_nongrowing_family_history_preserves_incoming
#print axioms high_terminal_nongrowing_family_bone_width
#print axioms actual_seven_family_high_terminal_nongrowing_history
#print axioms refine_six_eight_eight_high_terminal_nongrowing_history
#print axioms high_terminal_nongrowing_six_eight_eight_history_preserves_incoming
#print axioms actual_six_eight_eight_high_terminal_nongrowing_history
#print axioms refine_terminal_high_terminal_nongrowing_history
#print axioms actual_terminal_high_terminal_nongrowing_history
#print axioms refine_terminal_branch_high_terminal_nongrowing_history
#print axioms actual_both_ports_high_terminal_nongrowing_terminal_history
#print axioms refine_nongrowing_branch_high_terminal_nongrowing_history
#print axioms actual_five_three_plus_high_terminal_nongrowing_history
#print axioms refine_next_high_terminal_nongrowing_history
#print axioms refine_third_high_terminal_nongrowing_history
#print axioms actual_zero_ports_third_high_terminal_nongrowing_history
#print axioms actual_nine_thirteen_bzero_third_high_terminal_nongrowing_history

end Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalNongrowingHistory
