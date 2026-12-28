import P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortContinuation

/-!
The next genuine predecessor of the terminal growing source forces its remaining bit.
The emitted-nine nongrowing alternatives remain separate, with their actual carries.
Six local structural utilities are exact attributed private copies from
TerminalPortContinuation source2552ade8 (the six bodies are unchanged from 0543eca0)
and retain the complete earlier attribution.
No inverse query, finite ancestry census, proof invocation, or branch-wide exclusion
is asserted by this source.
-/
namespace Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortBitRestriction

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

/-- A source starting15 cannot emit the next coefficient3. -/
theorem six_three_growing_impossible
    (s : List Nat) (h : OverflowTail [3] s 15 1 1) : False := by
  obtain ⟨a,z,_r,_hs,_ha,hz,hy,hv,_tail⟩ := overflow_uncons h
  have hb := growing_output_bounds 6 1 3 a z (by decide) hz hy hv
  omega

/-- The two initial nongrowing ports make the following coefficient18 impossible. -/
theorem six_three_eighteen_nongrowing_impossible
    (s : List Nat) (h : NoOverflow [6,3,18] s 0 0) : False := by
  obtain ⟨a0,z0,_s1,_hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨_heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 6 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have hport0' : z0 = 0 := by simpa using hport0
  rw [hlow0,hport0'] at tail0
  obtain ⟨a1,z1,_s2,_hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨_heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 3 a1 0 0 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have hport1' : z1 = 1 := by simpa using hport1
  rw [hlow1,hport1'] at tail1
  obtain ⟨a2,z2,_s3,_hs2,ha2,hz2,hy2,hv2,_tail2⟩ := nongrowing_uncons tail1
  have hmoda := Nat.mod_add_div a2 10
  have hmodz := Nat.mod_add_div (a2+z2) 10
  simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy2 hv2
  rw [hy2] at hmodz
  omega

/-- The excluded p-zero row has one exact nongrowing three-column source. -/
theorem twelve_seven_seventeen_nongrowing_source
    (s : List Nat) (h : NoOverflow [12,7,17] s 0 0) :
    s = [6,3,18] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 12 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have heq0' : a0 = 6 := by simpa using heq0
  have hport0' : z0 = 0 := by simpa using hport0
  rw [hlow0,hport0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 7 a1 0 0 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have heq1' : a1 = 3 := by simpa using heq1
  have hport1' : z1 = 1 := by simpa using hport1
  rw [hlow1,hport1'] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,_hport2,_hlow2⟩ := nongrowing_inverse_unique 17 a2 0 1 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have heq2' : a2 = 18 := by simpa using heq2
  cases tail2
  rw [hs0,hs1,hs2,heq0',heq1',heq2']

/-- Emitted nine at ports zero and one keeps both source-nine and source-fourteen cases. -/
theorem nine_zero_one_cases
    (a z : Nat) (ha : a < 19) (hz : z < 2)
    (hy : SevenColumn.carry a z = 1)
    (hv : 9 = lowDigit a 0 + lowDigit a z) :
    z = 1 ∧ (a = 9 ∨ a = 14) := by
  have hmoda := Nat.mod_add_div a 10
  have hmodz := Nat.mod_add_div (a+z) 10
  simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy hv
  rw [hy] at hmodz
  by_cases ha9 : a = 9
  · exact ⟨by omega,Or.inl ha9⟩
  · have ha14 : a = 14 := by omega
    exact ⟨by omega,Or.inr ha14⟩

/-- The next predecessor retains the two emitted-nine alternatives. -/
theorem twelve_sixteen_seventeen_nine_nongrowing_source
    (s : List Nat) (h : NoOverflow [12,16,17,9] s 0 0) :
    ∃ u, (u = 9 ∨ u = 14) ∧ s = [6,8,8,u] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 12 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have heq0' : a0 = 6 := by simpa using heq0
  have hport0' : z0 = 0 := by simpa using hport0
  rw [hlow0,hport0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 16 a1 0 0 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have heq1' : a1 = 8 := by simpa using heq1
  have hport1' : z1 = 0 := by simpa using hport1
  rw [hlow1,hport1'] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 17 a2 0 0 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have heq2' : a2 = 8 := by simpa using heq2
  have hport2' : z2 = 1 := by simpa using hport2
  rw [hlow2,hport2'] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨_hz3,hcases⟩ := nine_zero_one_cases a3 z3 ha3 hz3 hy3 hv3
  cases tail3
  refine ⟨a3,hcases,?_⟩
  rw [hs0,hs1,hs2,hs3,heq0',heq1',heq2']

/-- The reverse ports and both outgoing low-carry cases belong to the same actual source. -/
theorem twelve_sixteen_seventeen_nine_actual_ports
    (q : Nat → Nat) (K u : Nat)
    (ha : Admissible K q) (hK : 4 ≤ K)
    (ho : DecimalDigits.carry q K = 0)
    (hp : wordPrefix (nextColumns q K) 4 = [12,16,17,9])
    (hs : wordPrefix q 4 = [6,8,8,u])
    (hu : u = 9 ∨ u = 14) :
    DecimalDigits.carry q 3 = 0 ∧
      DecimalDigits.carry q (K-3) = 1 ∧
      DecimalDigits.carry q (K-4) = 1 ∧
      ((u = 9 ∧ DecimalDigits.carry q 4 = 0) ∨
       (u = 14 ∧ DecimalDigits.carry q 4 = 1)) := by
  have h0 := congrArg (fun s : List Nat => s.headD 0) hs
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hs
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) hs
  have h3 := congrArg (fun s : List Nat => s.getD 3 0) hs
  change q 0 = 6 at h0
  change q 1 = 8 at h1
  change q 2 = 8 at h2
  change q 3 = u at h3
  have hlow2 : DecimalDigits.carry q 2 = 0 := by
    simp only [DecimalDigits.carry,h0,h1] <;> decide
  have hlow3 : DecimalDigits.carry q 3 = 0 := by
    change (q 2 + DecimalDigits.carry q 2) / 10 = 0
    rw [h2,hlow2]
  have houtput2 := congrArg (fun s : List Nat => s.getD 2 0) hp
  have houtput3 := congrArg (fun s : List Nat => s.getD 3 0) hp
  change nextColumns q K 2 = 17 at houtput2
  change nextColumns q K 3 = 9 at houtput3
  have hemit2 := folded_emission_no_overflow q K 2 (by omega) ha.2.2.2.1 ho
  have hidx3 : K-1-2 = K-3 := by omega
  rw [houtput2,h2,hlow2,hidx3] at hemit2
  have hb3 := DecimalDigits.carry_bounded q K ha.2.2.1 (K-3) (by omega)
  have hhigh3 : DecimalDigits.carry q (K-3) = 1 := by omega
  have hemit3 := folded_emission_no_overflow q K 3 (by omega) ha.2.2.2.1 ho
  have hidx4 : K-1-3 = K-4 := by omega
  rw [houtput3,h3,hlow3,hidx4] at hemit3
  have hb4 := DecimalDigits.carry_bounded q K ha.2.2.1 (K-4) (by omega)
  have hhigh4 : DecimalDigits.carry q (K-4) = 1 := by
    rcases hu with hu9 | hu14
    · rw [hu9] at hemit3
      omega
    · rw [hu14] at hemit3
      omega
  have hchoice : (u = 9 ∧ DecimalDigits.carry q 4 = 0) ∨
      (u = 14 ∧ DecimalDigits.carry q 4 = 1) := by
    rcases hu with hu9 | hu14
    · refine Or.inl ⟨hu9,?_⟩
      change (q 3 + DecimalDigits.carry q 3) / 10 = 0
      rw [h3,hu9,hlow3]
    · refine Or.inr ⟨hu14,?_⟩
      change (q 3 + DecimalDigits.carry q 3) / 10 = 1
      rw [h3,hu14,hlow3]
  exact ⟨hlow3,hhigh3,hhigh4,hchoice⟩


/-- Both incoming modes of this actual three-column row are impossible. -/
theorem actual_six_three_eighteen_impossible
    (t L : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hL : 3 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [6,3,18]) : False := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hKtwo : 2 ≤ K := by omega
  have hip := (image_three q K L d hL hcols).trans hp
  have hip2 := congrArg (List.take 2) hip
  change wordPrefix (nextColumns q K) 2 = [6,3] at hip2
  have ho := short_forward_nongrowing 6 [3] (by decide) (by decide)
    six_three_growing_impossible q K ha hKtwo hip2
  have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_prefix q K 3 [6,3,18] ha (by omega) ho hip
  exact six_three_eighteen_nongrowing_impossible _ hno

/-- An arbitrary suffix cannot rescue this p-zero actual prefix after two steps. -/
theorem actual_twelve_seven_seventeen_impossible
    (t L : Nat) (d : Nat → Nat)
    (ht : 2 ≤ t) (hL : 3 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [12,7,17]) : False := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hip := (image_three q K L d hL hcols).trans hp
  have hhead := congrArg (fun s : List Nat => s.headD 0) hip
  change nextColumns q K 0 = 12 at hhead
  have ho := forward_head_gt_ten_nongrowing q K ha (by omega)
  have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_prefix q K 3 [12,7,17] ha (by omega) ho hip
  have hsource := twelve_seven_seventeen_nongrowing_source _ hno
  exact actual_six_three_eighteen_impossible (t-1) K e
    (by omega) (by omega) he hsource

/-- The surviving bit is one, while both emitted-nine source alternatives remain. -/
theorem actual_terminal_growing_bit_predecessor
    (t L p : Nat) (d : Nat → Nat)
    (ht : 2 ≤ t) (hL : 4 ≤ L) (hpbit : p < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [12,7+9*p,17,9]) :
    p = 1 ∧
      ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
        nextWidth (columnSum e K) K = L ∧
        (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
        DecimalDigits.carry (columnSum e K) K = 0 ∧
        ∃ u, (u = 9 ∨ u = 14) ∧
          wordPrefix (columnSum e K) 4 = [6,8,8,u] ∧
          DecimalDigits.carry (columnSum e K) 3 = 0 ∧
          DecimalDigits.carry (columnSum e K) (K-3) = 1 ∧
          DecimalDigits.carry (columnSum e K) (K-4) = 1 ∧
          ((u = 9 ∧ DecimalDigits.carry (columnSum e K) 4 = 0) ∨
           (u = 14 ∧ DecimalDigits.carry (columnSum e K) 4 = 1)) := by
  have hpone : p = 1 := by
    by_cases hpzero : p = 0
    · have hshort := congrArg (List.take 3) hp
      simp only [hpzero,Nat.mul_zero,Nat.add_zero] at hshort
      change wordPrefix (columnSum d L) 3 = [12,7,17] at hshort
      exact False.elim (actual_twelve_seven_seventeen_impossible
        t L d ht (by omega) hd hshort)
    · omega
  have hp' : wordPrefix (columnSum d L) 4 = [12,16,17,9] := by
    simpa only [hpone] using hp
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hip := (image_four q K L d hL hcols).trans hp'
  have hhead := congrArg (fun s : List Nat => s.headD 0) hip
  change nextColumns q K 0 = 12 at hhead
  have ho := forward_head_gt_ten_nongrowing q K ha (by omega)
  have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_prefix q K 4 [12,16,17,9] ha (by omega) ho hip
  obtain ⟨u,hu,hsource⟩ := twelve_sixteen_seventeen_nine_nongrowing_source _ hno
  obtain ⟨hl3,hr3,hr4,hchoice⟩ :=
    twelve_sixteen_seventeen_nine_actual_ports q K u ha (by omega) ho hip hsource hu
  exact ⟨hpone,e,K,he,hKeq,hwidth,hcols,ho,u,hu,hsource,hl3,hr3,hr4,hchoice⟩

def TerminalFourStepBitHistory (w t L : Nat) (d : Nat → Nat) : Prop :=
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
               (u = 14 ∧ DecimalDigits.carry (columnSum h N) 4 = 1))


/-- Append the SAME genuine nongrowing predecessor to the supplied three-row history. -/
theorem refine_terminal_three_step_bit_history
    (w t L : Nat) (d : Nat → Nat)
    (ht : 5 ≤ t) (hL : 5 ≤ L)
    (history : TerminalThreeStepHistory w t L d) :
    TerminalFourStepBitHistory w t L d := by
  obtain ⟨e,K,he,hKeq,hewidth,hecols,heo,hE,
    f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
    g,J,hg,hJeq,hgwidth,hgcols,hgo,p,hpbit,hG,hl3,hl4,hr3,hr4⟩ := history
  obtain ⟨hpone,h,N,hh,hNeq,hhwidth,hhcols,hho,u,hu,hU,hh3,hhrev3,hhrev4,hcases⟩ :=
    actual_terminal_growing_bit_predecessor (t-3) J p g
      (by omega) (by omega) hpbit hg hG
  have htime4 : t-3-1 = t-4 := by omega
  rw [htime4] at hh
  exact ⟨e,K,he,hKeq,hewidth,hecols,heo,hE,
    f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
    g,J,hg,hJeq,hgwidth,hgcols,hgo,p,hpbit,hG,hl3,hl4,hr3,hr4,hpone,
    h,N,hh,hNeq,hhwidth,hhcols,hho,u,hu,hU,hh3,hhrev3,hhrev4,hcases⟩

theorem actual_terminal_four_step_bit_history
    (t L w : Nat) (d : Nat → Nat)
    (ht : 5 ≤ t) (hL : 4 ≤ L) (hw : w ≤ 1)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [14,3,3,12+w]) :
    TerminalFourStepBitHistory w t L d := by
  have hLfive := fourteen_terminal_width w L (columnSum d L)
    hw hL (canonical_admissible _ _ _ hd) hp
  apply refine_terminal_three_step_bit_history w t L d ht hLfive
  exact actual_terminal_three_step_history t L w d (by omega) hL hw hd hp

def BitRestrictedTerminalBranchGrowingHistory
    (v w c t L : Nat) (d : Nat → Nat) : Prop :=
  c = 1 ∧ v = 0 ∧
    ∃ r, wordPrefix (columnSum d L) 4 = [14,3,3,12+w] ∧
      BranchGrowingFourth 0 w 1 0 (12+w) 1 r ∧ TerminalFourStepBitHistory w t L d

theorem refine_terminal_branch_growing_bit_history
    (v w c t L : Nat) (d : Nat → Nat)
    (hw : w ≤ 1) (ht : 5 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (history : ContinuedTerminalBranchGrowingHistory v w c t L d) :
    BitRestrictedTerminalBranchGrowingHistory v w c t L d := by
  obtain ⟨hc,hv,r,hp,hterminal,hprevious⟩ := history
  have hLfive := fourteen_terminal_width w L (columnSum d L)
    hw hL (canonical_admissible _ _ _ hd) hp
  have hnew := refine_terminal_three_step_bit_history w t L d ht hLfive hprevious
  exact ⟨hc,hv,r,hp,hterminal,hnew⟩

theorem actual_both_ports_bit_restricted_terminal_history
    (v w c t L : Nat) (d : Nat → Nat)
    (hw : w ≤ 1) (ht : 5 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hs : BothPortsBranchGrowingSources v w c (wordPrefix (columnSum d L) 4)) :
    BitRestrictedTerminalBranchGrowingHistory v w c t L d := by
  apply refine_terminal_branch_growing_bit_history v w c t L d hw ht hL hd
  exact actual_both_ports_continued_terminal_history v w c t L d
    hw (by omega) hL hd hs

def BitRestrictedTerminalNongrowingBranchHistory (a b c v w t L : Nat) (d : Nat → Nat) : Prop :=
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
      a = 1 ∧ b = 1 ∧ BitRestrictedTerminalBranchGrowingHistory v w c (t-1) K e))

theorem refine_nongrowing_branch_terminal_bit_history
    (a b c v w t L : Nat) (d : Nat → Nat)
    (hw : w ≤ 1) (ht : 6 ≤ t) (hL : 5 ≤ L)
    (history : ContinuedTerminalNongrowingBranchHistory a b c v w t L d) :
    BitRestrictedTerminalNongrowingBranchHistory a b c v w t L d := by
  obtain ⟨e,K,he,hwidth,hcols,hchoice⟩ := history
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  rcases hchoice with hN | hG
  · exact Or.inl hN
  · obtain ⟨ho,hK,ha,hb,hprevious⟩ := hG
    have hnew := refine_terminal_branch_growing_bit_history v w c (t-1) K e
      hw (by omega) (by omega) he hprevious
    exact Or.inr ⟨ho,hK,ha,hb,hnew⟩

theorem actual_five_three_plus_terminal_bit_history
    (a b c v w t L : Nat) (d : Nat → Nat)
    (ha : a < 2) (hb : b < 2) (hc : c < 2)
    (hv : v ≤ 1) (hw : w ≤ 1) (ht : 6 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 =
      [5,3+5*a,10*(1-a)+(3+v+9*b)/2,
        10*((3+v+9*b)%2)+(3+a+2*v+w+9*c)/2]) :
    BitRestrictedTerminalNongrowingBranchHistory a b c v w t L d := by
  have hLfive := five_three_plus_width a b c v w L (columnSum d L)
    ha hb hc hv hw hL (canonical_admissible _ _ _ hd) hp
  apply refine_nongrowing_branch_terminal_bit_history a b c v w t L d hw ht hLfive
  exact actual_five_three_plus_terminal_history a b c v w t L d
    ha hb hc hv hw (by omega) hL hd hp

def BitRestrictedTerminalRefinedNextPredecessorHistory (a b c v w t L : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
    nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    ((DecimalDigits.carry (columnSum e K) K = 0 ∧ K = L ∧
      wordPrefix (columnSum e K) 4 =
        [5,3+5*a,10*(1-a)+(3+v+9*b)/2,
          10*((3+v+9*b)%2)+(3+a+2*v+w+9*c)/2] ∧
      BitRestrictedTerminalNongrowingBranchHistory a b c v w (t-1) K e) ∨
     (DecimalDigits.carry (columnSum e K) K = 1 ∧ K+1 = L ∧
      a = 0 ∧ b = 1 ∧ NextGrowingSources v w c (wordPrefix (columnSum e K) 4)))

theorem refine_next_terminal_bit_history
    (a b c v w t L : Nat) (d : Nat → Nat)
    (ha : a < 2) (hb : b < 2) (hc : c < 2)
    (hv : v ≤ 1) (hw : w ≤ 1) (ht : 7 ≤ t) (hL : 4 ≤ L)
    (history : ContinuedTerminalRefinedNextPredecessorHistory a b c v w t L d) :
    BitRestrictedTerminalRefinedNextPredecessorHistory a b c v w t L d := by
  obtain ⟨e,K,he,hwidth,hcols,hchoice⟩ := history
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  rcases hchoice with hN | hG
  · obtain ⟨ho,hK,hsource,hprevious⟩ := hN
    have hKfive := five_three_plus_width a b c v w K (columnSum e K)
      ha hb hc hv hw (by omega) (canonical_admissible _ _ _ he) hsource
    have hnext := refine_nongrowing_branch_terminal_bit_history a b c v w (t-1) K e
      hw (by omega) hKfive hprevious
    exact Or.inl ⟨ho,hK,hsource,hnext⟩
  · exact Or.inr hG

def BitRestrictedTerminalZeroPortThirdGrowingNongrowingHistory (t L : Nat) (d : Nat → Nat) (r z : Nat) : Prop :=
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
                      BitRestrictedTerminalRefinedNextPredecessorHistory a b c v w (t-7) R l) ∨
         (DecimalDigits.carry (columnSum g J) J = 0 ∧ J = H ∧
          wordPrefix (columnSum g J) 5 = [1,5,7,5+r,10+(5+5*r+3*z)/2] ∧
          r = 0 ∧ z = 0))


theorem refine_third_growing_terminal_bit_history
    (t L : Nat) (d : Nat → Nat) (r z : Nat)
    (ht : 14 ≤ t) (hL : 6 ≤ L)
    (history : ContinuedTerminalZeroPortThirdGrowingNongrowingHistory t L d r z) :
    BitRestrictedTerminalZeroPortThirdGrowingNongrowingHistory t L d r z := by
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
    have hnext := refine_next_terminal_bit_history a b c v w (t-7) R l
      ha hb hc (by omega) (by omega) (by omega) hR hprevious
    exact Or.inl ⟨hgo,hJeq,v,w,k,hv,hw,hk,hGprefix,
      h,N,hh,hNeq,hhwidth,hhcols,hho,hHprefix,hbound,
      i,P,hi,hPeq,hiwidth,hicols,hio,hI,
      j,Q,hj,hQeq,hjwidth,hjcols,hjo,hT,
      l,R,hl,hReq,hlwidth,hlcols,hlo,a,b,c,ha,hb,hc,hU,hnext⟩
  · exact Or.inr hN

theorem actual_zero_ports_third_growing_terminal_bit_history
    (t L : Nat) (d : Nat → Nat) (r z : Nat)
    (ht : 14 ≤ t) (hL : 6 ≤ L) (hr : r ≤ 1) (hz : z ≤ 1)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [10,3,0,8+9*r,5+9*z]) :
    BitRestrictedTerminalZeroPortThirdGrowingNongrowingHistory t L d r z := by
  apply refine_third_growing_terminal_bit_history t L d r z ht hL
  exact actual_zero_ports_third_growing_terminal_history t L d r z
    (by omega) hL hr hz hd hp

theorem actual_nine_thirteen_bzero_third_growing_terminal_bit_history
    (t L : Nat) (d : Nat → Nat)
    (ht : 18 ≤ t) (hL : 7 ≤ L)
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
                BitRestrictedTerminalZeroPortThirdGrowingNongrowingHistory (t-4) N h r z))) := by
  obtain ⟨e,K,he,hwidth,hcols,hchoice⟩ :=
    actual_nine_thirteen_bzero_third_growing_terminal_history t L d
      (by omega) hL hd hp
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  rcases hchoice with hG | hN
  · exact Or.inl hG
  · obtain ⟨heo,hKeq,hE,f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
      g,J,hg,hJeq,hgwidth,hgcols,hgo,hGprefix,
      h,N,hh,hNeq,hhwidth,hhcols,hho,r,z,hr,hz,hV,htail⟩ := hN
    have hrefined := refine_third_growing_terminal_bit_history (t-4) N h r z
      (by omega) (by omega) htail
    exact Or.inr ⟨heo,hKeq,hE,f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
      g,J,hg,hJeq,hgwidth,hgcols,hgo,hGprefix,
      h,N,hh,hNeq,hhwidth,hhcols,hho,r,z,hr,hz,hV,hrefined⟩

#print axioms six_three_growing_impossible
#print axioms six_three_eighteen_nongrowing_impossible
#print axioms twelve_seven_seventeen_nongrowing_source
#print axioms nine_zero_one_cases
#print axioms twelve_sixteen_seventeen_nine_nongrowing_source
#print axioms twelve_sixteen_seventeen_nine_actual_ports
#print axioms actual_six_three_eighteen_impossible
#print axioms actual_twelve_seven_seventeen_impossible
#print axioms actual_terminal_growing_bit_predecessor
#print axioms refine_terminal_three_step_bit_history
#print axioms actual_terminal_four_step_bit_history
#print axioms refine_terminal_branch_growing_bit_history
#print axioms actual_both_ports_bit_restricted_terminal_history
#print axioms refine_nongrowing_branch_terminal_bit_history
#print axioms actual_five_three_plus_terminal_bit_history
#print axioms refine_next_terminal_bit_history
#print axioms refine_third_growing_terminal_bit_history
#print axioms actual_zero_ports_third_growing_terminal_bit_history
#print axioms actual_nine_thirteen_bzero_third_growing_terminal_bit_history

end Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortBitRestriction
