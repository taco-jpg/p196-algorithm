import P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingTail

/-!
Extend the surviving actual rows [5,6,16,0,9] and [5,6,16,0,14].
The next three genuine predecessors have modes 0,0,1.
All three correlated fifth-column alternatives and four later carry bits remain.
The original first-growing and third-growing alternatives are preserved.
The nine private utilities below are attributed byte-identical declaration
copies from LowNineThirteenBZeroNongrowingTail; no inverse enumeration is used.
This is a source candidate: peer review and strict compilation are separate.
-/
namespace Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingContinuation

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowFourStepMode
open Actual196BSecondNongrowingRootOneLowNineThirteenTransport
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroTailModes
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingTail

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

private theorem five_forward_nongrowing
    (v a b c d : Nat) (hv1 : 1 ≤ v) (hv9 : v ≤ 9)
    (hdead : ∀ s, OverflowTail [a,b,c,d] s (v+9) 1 1 → False)
    (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 5 ≤ K)
    (hp : wordPrefix (nextColumns q K) 5 = [v,a,b,c,d]) :
    DecimalDigits.carry q K = 0 := by
  by_cases ho : DecimalDigits.carry q K = 0
  · exact ho
  · have hc := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K = 1 := by omega
    obtain ⟨_hzero,htail⟩ :=
      growing_five_frame v a b c d hv1 hv9 q K ha hK ho1 hp
    exact False.elim (hdead _ htail)

private theorem two_thirteen_growing_impossible
    (a b c : Nat) (s : List Nat)
    (h : OverflowTail [13,a,b,c] s 11 1 1) : False := by
  obtain ⟨a1,z1,_s1,_hs1,_ha1,hz1,hy1,hv1,_tail1⟩ := overflow_uncons h
  have hbound := growing_output_bounds 2 1 13 a1 z1 (by decide) hz1 hy1 hv1
  omega

private theorem nine_one_one_source
    (a z : Nat) (ha : a < 19) (hz : z < 2)
    (hy : SevenColumn.carry a z = 1)
    (hv : 9 = lowDigit a 1 + lowDigit a z) : a = 14 := by
  have hsum := Nat.mod_add_div a 10
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at *
  omega

/-- Reflection and the even middle column force width at least nine. -/
theorem actual_five_six_sixteen_zero_width
    (c t L : Nat) (d : Nat → Nat)
    (hc : c = 9 ∨ c = 14)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [5,6,16,0,c]) :
    9 ≤ L := by
  let q := columnSum d L
  have ha : Admissible L q := canonical_admissible _ _ _ hd
  have h0 := congrArg (fun w : List Nat => w.headD 0) hp
  have h1 := congrArg (fun w : List Nat => w.getD 1 0) hp
  have h2 := congrArg (fun w : List Nat => w.getD 2 0) hp
  have h3 := congrArg (fun w : List Nat => w.getD 3 0) hp
  have h4 := congrArg (fun w : List Nat => w.getD 4 0) hp
  change q 0 = 5 at h0
  change q 1 = 6 at h1
  change q 2 = 16 at h2
  change q 3 = 0 at h3
  change q 4 = c at h4
  by_cases hlarge : 9 ≤ L
  · exact hlarge
  · have hpositive := ha.1
    have hcases : L = 1 ∨ L = 2 ∨ L = 3 ∨ L = 4 ∨
        L = 5 ∨ L = 6 ∨ L = 7 ∨ L = 8 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have heven := ha.2.2.2.2 0 (by decide) (by decide)
      change q 0 % 2 = 0 at heven
      omega
    · have hs := ha.2.2.2.1 0 (by decide)
      change q 0 = q 1 at hs
      omega
    · have hs := ha.2.2.2.1 0 (by decide)
      change q 0 = q 2 at hs
      omega
    · have hs := ha.2.2.2.1 0 (by decide)
      change q 0 = q 3 at hs
      omega
    · have hs := ha.2.2.2.1 0 (by decide)
      change q 0 = q 4 at hs
      omega
    · have hs := ha.2.2.2.1 1 (by decide)
      change q 1 = q 4 at hs
      omega
    · have hs := ha.2.2.2.1 2 (by decide)
      change q 2 = q 4 at hs
      omega
    · have hs := ha.2.2.2.1 3 (by decide)
      change q 3 = q 4 at hs
      omega

/-- The odd fifth column also excludes width nine in the c=9 alternative. -/
theorem actual_five_six_sixteen_zero_nine_width
    (t L : Nat) (d : Nat → Nat)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [5,6,16,0,9]) :
    10 ≤ L := by
  have hL := actual_five_six_sixteen_zero_width 9 t L d (Or.inl rfl) hd hp
  by_cases hlarge : 10 ≤ L
  · exact hlarge
  · have hLeq : L = 9 := by omega
    subst L
    have ha := canonical_admissible _ _ _ hd
    have h4 := congrArg (fun w : List Nat => w.getD 4 0) hp
    change columnSum d 9 4 = 9 at h4
    have heven := ha.2.2.2.2 4 (by decide) (by decide)
    change columnSum d 9 4 % 2 = 0 at heven
    omega

private theorem five_six_sixteen_growing_impossible
    (c : Nat) (s : List Nat)
    (h : OverflowTail [6,16,0,c] s 14 1 1) : False := by
  obtain ⟨a1,z1,_s1,_hs1,ha1,hz1,hy1,hv1,tail1⟩ := overflow_uncons h
  obtain ⟨r1,hr1,hrev1⟩ := tail1.outer_carry
  obtain ⟨heq1,hlow1⟩ := growing_source_balance 5 1 1 a1 z1 r1
    (by decide) (by decide) (by decide) ha1 hz1 hr1 hy1 hv1 hrev1
  rw [hlow1,heq1] at tail1
  obtain ⟨a2,z2,_s2,_hs2,_ha2,hz2,hy2,hv2,_tail2⟩ := overflow_uncons tail1
  have hbound := growing_output_bounds 1 z1 16 a2 z2 hz1 hz2 hy2 hv2
  omega

/-- The growing alternative is impossible independently of the fifth column. -/
theorem five_six_sixteen_forward_nongrowing
    (c : Nat) (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 5 ≤ K)
    (hp : wordPrefix (nextColumns q K) 5 = [5,6,16,0,c]) :
    DecimalDigits.carry q K = 0 := by
  exact five_forward_nongrowing 5 6 16 0 c (by decide) (by decide)
    (five_six_sixteen_growing_impossible c) q K ha hK hp

private theorem zero_zero_one_ports
    (a z : Nat) (ha : a < 19) (hz : z < 2)
    (hy : SevenColumn.carry a z = 1)
    (hv : 0 = lowDigit a 0 + lowDigit a z) :
    a = 10 ∧ z = 0 ∧ SevenColumn.carry a 0 = 1 := by
  have hsum := Nat.mod_add_div a 10
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at *
  refine ⟨?_,?_,?_⟩ <;> omega

private theorem nine_one_zero_sources
    (a z : Nat) (ha : a < 19) (hz : z < 2)
    (hy : SevenColumn.carry a z = 0)
    (hv : 9 = lowDigit a 1 + lowDigit a z) :
    a = 4 ∨ a = 9 := by
  have hsum := Nat.mod_add_div a 10
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at *
  omega

/-- The exceptional emitted nine retains both exact nongrowing sources. -/
theorem five_six_sixteen_nongrowing_source
    (c : Nat) (hc : c = 9 ∨ c = 14) (s : List Nat)
    (h : NoOverflow [5,6,16,0,c] s 0 0) :
    ∃ y, ((c = 9 ∧ (y = 4 ∨ y = 9)) ∨ (c = 14 ∧ y = 6)) ∧
      s = [2,13,7,10,y] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 5 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have heq0' : a0 = 2 := by simpa using heq0
  have hport0' : z0 = 1 := by simpa using hport0
  rw [hlow0,hport0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 6 a1 0 1 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have heq1' : a1 = 13 := by simpa using heq1
  have hport1' : z1 = 0 := by simpa using hport1
  rw [hlow1,hport1'] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 16 a2 1 0 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have heq2' : a2 = 7 := by simpa using heq2
  have hport2' : z2 = 1 := by simpa using hport2
  rw [hlow2,hport2'] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨heq3,hport3,hlow3⟩ := zero_zero_one_ports a3 z3 ha3 hz3 hy3 hv3
  rw [hlow3,hport3] at tail3
  obtain ⟨a4,z4,_s5,hs4,ha4,hz4,hy4,hv4,tail4⟩ := nongrowing_uncons tail3
  cases tail4
  rcases hc with rfl | rfl
  · have hlast := nine_one_zero_sources a4 z4 ha4 hz4 hy4 hv4
    refine ⟨a4,Or.inl ⟨rfl,hlast⟩,?_⟩
    rw [hs0,hs1,hs2,hs3,hs4,heq0',heq1',heq2',heq3]
  · obtain ⟨heq4,_hport4,_hlow4⟩ := nongrowing_inverse_unique 14 a4 1 0 z4
      (by decide) (by decide) (by decide) ha4 (by decide) hz4 hy4 hv4
    have heq4' : a4 = 6 := by simpa using heq4
    refine ⟨6,Or.inr ⟨rfl,rfl⟩,?_⟩
    rw [hs0,hs1,hs2,hs3,hs4,heq0',heq1',heq2',heq3,heq4']

/-- The next nongrowing source keeps the exact fifth-column correspondence. -/
theorem two_thirteen_seven_nongrowing_source
    (y : Nat) (hy : y = 4 ∨ y = 9 ∨ y = 6) (s : List Nat)
    (h : NoOverflow [2,13,7,10,y] s 0 0) :
    ∃ j, ((y = 4 ∧ j = 11) ∨ (y = 9 ∧ j = 14) ∨ (y = 6 ∧ j = 12)) ∧
      s = [1,6,13,14,j] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 2 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have heq0' : a0 = 1 := by simpa using heq0
  have hport0' : z0 = 0 := by simpa using hport0
  rw [hlow0,hport0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 13 a1 0 0 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have heq1' : a1 = 6 := by simpa using heq1
  have hport1' : z1 = 1 := by simpa using hport1
  rw [hlow1,hport1'] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 7 a2 0 1 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have heq2' : a2 = 13 := by simpa using heq2
  have hport2' : z2 = 1 := by simpa using hport2
  rw [hlow2,hport2'] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨heq3,hport3,hlow3⟩ := nongrowing_inverse_unique 10 a3 1 1 z3
    (by decide) (by decide) (by decide) ha3 (by decide) hz3 hy3 hv3
  have heq3' : a3 = 14 := by simpa using heq3
  have hport3' : z3 = 1 := by simpa using hport3
  rw [hlow3,hport3'] at tail3
  obtain ⟨a4,z4,_s5,hs4,ha4,hz4,hy4,hv4,tail4⟩ := nongrowing_uncons tail3
  cases tail4
  rcases hy with rfl | rfl | rfl
  · obtain ⟨heq4,_hport4,_hlow4⟩ := nongrowing_inverse_unique 4 a4 1 1 z4
      (by decide) (by decide) (by decide) ha4 (by decide) hz4 hy4 hv4
    have heq4' : a4 = 11 := by simpa using heq4
    refine ⟨11,Or.inl ⟨rfl,rfl⟩,?_⟩
    rw [hs0,hs1,hs2,hs3,hs4,heq0',heq1',heq2',heq3',heq4']
  · have heq4 := nine_one_one_source a4 z4 ha4 hz4 hy4 hv4
    refine ⟨14,Or.inr (Or.inl ⟨rfl,rfl⟩),?_⟩
    rw [hs0,hs1,hs2,hs3,hs4,heq0',heq1',heq2',heq3',heq4]
  · obtain ⟨heq4,_hport4,_hlow4⟩ := nongrowing_inverse_unique 6 a4 1 1 z4
      (by decide) (by decide) (by decide) ha4 (by decide) hz4 hy4 hv4
    have heq4' : a4 = 12 := by simpa using heq4
    refine ⟨12,Or.inr (Or.inr ⟨rfl,rfl⟩),?_⟩
    rw [hs0,hs1,hs2,hs3,hs4,heq0',heq1',heq2',heq3',heq4']

/-- The first new predecessor is the same canonical row, with equal width. -/
theorem actual_five_six_sixteen_zero_previous
    (c t L : Nat) (d : Nat → Nat)
    (hc : c = 9 ∨ c = 14) (ht : 0 < t)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [5,6,16,0,c]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      ∃ y, ((c = 9 ∧ (y = 4 ∨ y = 9)) ∨ (c = 14 ∧ y = 6)) ∧
        wordPrefix (columnSum e K) 5 = [2,13,7,10,y] := by
  have hL := actual_five_six_sixteen_zero_width c t L d hc hd hp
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
  have ho := five_six_sixteen_forward_nongrowing c q K ha hK hip
  have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
  obtain ⟨y,hcy,hsource⟩ := five_six_sixteen_nongrowing_source c hc _
    (nongrowing_five q K _ ha hK ho hip)
  exact ⟨e,K,he,hKeq,hwidth,hcols,ho,y,hcy,hsource⟩

/-- The head2/second13 inequality forces the next actual mode to be nongrowing. -/
theorem actual_two_thirteen_seven_previous
    (y t L : Nat) (d : Nat → Nat)
    (hy : y = 4 ∨ y = 9 ∨ y = 6)
    (ht : 0 < t) (hL : 6 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [2,13,7,10,y]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      ∃ j, ((y = 4 ∧ j = 11) ∨ (y = 9 ∧ j = 14) ∨ (y = 6 ∧ j = 12)) ∧
        wordPrefix (columnSum e K) 5 = [1,6,13,14,j] := by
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
  have ho := five_forward_nongrowing 2 13 7 10 y (by decide) (by decide)
    (two_thirteen_growing_impossible 7 10 y) q K ha hK hip
  have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
  obtain ⟨j,hyj,hsource⟩ := two_thirteen_seven_nongrowing_source y hy _
    (nongrowing_five q K _ ha hK ho hip)
  exact ⟨e,K,he,hKeq,hwidth,hcols,ho,j,hyj,hsource⟩

/-- Every later binary reverse port, including the terminal one, is retained. -/
theorem one_six_thirteen_fourteen_growing_source
    (j : Nat) (hj11 : 11 ≤ j) (hj14 : j ≤ 14) (s : List Nat)
    (h : OverflowTail [6,13,14,j] s 10 1 1) :
    ∃ u v w k, u ≤ 1 ∧ v ≤ 1 ∧ w ≤ 1 ∧ k ≤ 1 ∧
      s = [5+9*u,8+9*v,6+9*w,(j-6)+9*k] := by
  obtain ⟨a1,z1,_s1,hs1,ha1,hz1,hy1,hv1,tail1⟩ := overflow_uncons h
  obtain ⟨r1,hr1,hrev1⟩ := tail1.outer_carry
  obtain ⟨heq1,hlow1⟩ := growing_source_balance 1 5 1 a1 z1 r1
    (by decide) (by decide) (by decide) ha1 hz1 hr1 hy1 hv1 hrev1
  rw [hlow1,heq1] at tail1
  obtain ⟨a2,z2,_s2,hs2,ha2,hz2,hy2,hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨r2,hr2,hrev2⟩ := tail2.outer_carry
  obtain ⟨heq2,hlow2⟩ := growing_source_balance 5 8 z1 a2 z2 r2
    (by decide) (by decide) hz1 ha2 hz2 hr2 hy2 hv2 hrev2
  rw [hlow2,heq2] at tail2
  obtain ⟨a3,z3,_s3,hs3,ha3,hz3,hy3,hv3,tail3⟩ := overflow_uncons tail2
  obtain ⟨r3,hr3,hrev3⟩ := tail3.outer_carry
  obtain ⟨heq3,hlow3⟩ := growing_source_balance 8 6 z2 a3 z3 r3
    (by decide) (by decide) hz2 ha3 hz3 hr3 hy3 hv3 hrev3
  rw [hlow3,heq3] at tail3
  obtain ⟨a4,z4,_s4,hs4,ha4,hz4,hy4,hv4,tail4⟩ := overflow_uncons tail3
  obtain ⟨r4,hr4,hrev4⟩ := tail4.outer_carry
  have hjback : 6+(j-6) = j := by omega
  have hv4' : 6+(j-6) = lowDigit a4 z3 + lowDigit (6+9*z3) z4 := by
    rw [hjback]
    exact hv4
  obtain ⟨heq4,_hlow4⟩ := growing_source_balance 6 (j-6) z3 a4 z4 r4
    (by omega) (by omega) hz3 ha4 hz4 hr4 hy4 hv4' hrev4
  cases tail4
  refine ⟨z1,z2,z3,z4,by omega,by omega,by omega,by omega,?_⟩
  rw [hs1,hs2,hs3,hs4,heq1,heq2,heq3,heq4]

/-- The next actual row grows, with its complete five-column necessary shape. -/
theorem actual_one_six_thirteen_fourteen_previous
    (j t L : Nat) (d : Nat → Nat)
    (hj11 : 11 ≤ j) (hj14 : j ≤ 14) (ht : 0 < t) (hL : 6 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [1,6,13,14,j]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K+1 = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 1 ∧
      ∃ u v w k, u ≤ 1 ∧ v ≤ 1 ∧ w ≤ 1 ∧ k ≤ 1 ∧
        wordPrefix (columnSum e K) 5 = [10,5+9*u,8+9*v,6+9*w,(j-6)+9*k] := by
  have hhead := congrArg (fun w : List Nat => w.headD 0) hp
  change columnSum d L 0 = 1 at hhead
  obtain ⟨e,K,he,hwidth,hcols,ho⟩ :=
    actual_head_one_growing_predecessor t L d ht (by omega) hd hhead
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  change DecimalDigits.carry q K = 1 at ho
  have hKeq : K+1 = L := by simpa [nextWidth,ho] using hwidth
  have hip := (image_five q K L d (by omega) hcols).trans hp
  obtain ⟨hzero,htail⟩ :=
    growing_five_frame 1 6 13 14 j (by decide) (by decide)
      q K ha (by omega) ho hip
  obtain ⟨u,v,w,k,hu,hv,hw,hk,hsource⟩ :=
    one_six_thirteen_fourteen_growing_source j hj11 hj14 _ htail
  refine ⟨e,K,he,hKeq,hwidth,hcols,ho,u,v,w,k,hu,hv,hw,hk,?_⟩
  change q 0 :: segment q 1 4 = [10,5+9*u,8+9*v,6+9*w,(j-6)+9*k]
  rw [hzero,hsource]

def NongrowingContinuation (t L : Nat) (d : Nat → Nat) (c : Nat) : Prop :=
  9 ≤ L ∧ (c = 9 → 10 ≤ L) ∧
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
    nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K = 0 ∧
    ∃ y, wordPrefix (columnSum e K) 5 = [2,13,7,10,y] ∧
      ∃ f H, Canonical (orbit 196 (t-2)) f H ∧ H = K ∧
        nextWidth (columnSum f H) H = K ∧
        (∀ i, i < K → nextColumns (columnSum f H) H i = columnSum e K i) ∧
        DecimalDigits.carry (columnSum f H) H = 0 ∧
        ∃ j, wordPrefix (columnSum f H) 5 = [1,6,13,14,j] ∧
          ((c = 9 ∧ y = 4 ∧ j = 11) ∨
           (c = 9 ∧ y = 9 ∧ j = 14) ∨
           (c = 14 ∧ y = 6 ∧ j = 12)) ∧
          ∃ g J, Canonical (orbit 196 (t-3)) g J ∧ J+1 = H ∧
            nextWidth (columnSum g J) J = H ∧
            (∀ i, i < H → nextColumns (columnSum g J) J i = columnSum f H i) ∧
            DecimalDigits.carry (columnSum g J) J = 1 ∧
            ∃ u v w k, u ≤ 1 ∧ v ≤ 1 ∧ w ≤ 1 ∧ k ≤ 1 ∧
              wordPrefix (columnSum g J) 5 =
                [10,5+9*u,8+9*v,6+9*w,(j-6)+9*k]

/-- Three genuine ancestors are added, without any assumption on later coefficients. -/
theorem actual_five_six_sixteen_zero_history
    (c t L : Nat) (d : Nat → Nat)
    (hc : c = 9 ∨ c = 14) (ht : 3 ≤ t)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [5,6,16,0,c]) :
    NongrowingContinuation t L d c := by
  have hL := actual_five_six_sixteen_zero_width c t L d hc hd hp
  have hL9 : c = 9 → 10 ≤ L := by
    intro hc9
    have hp9 : wordPrefix (columnSum d L) 5 = [5,6,16,0,9] := by
      simpa only [hc9] using hp
    exact actual_five_six_sixteen_zero_nine_width t L d hd hp9
  obtain ⟨e,K,he,hKeq,hewidth,hecols,heo,y,hcy,hE⟩ :=
    actual_five_six_sixteen_zero_previous c t L d hc (by omega) hd hp
  have hy : y = 4 ∨ y = 9 ∨ y = 6 := by omega
  obtain ⟨f,H,hf,hHeq,hfwidth,hfcols,hfo,j,hyj,hF⟩ :=
    actual_two_thirteen_seven_previous y (t-1) K e hy
      (by omega) (by omega) he hE
  have hftime : (t-1)-1 = t-2 := by omega
  rw [hftime] at hf
  have htriple : (c = 9 ∧ y = 4 ∧ j = 11) ∨
      (c = 9 ∧ y = 9 ∧ j = 14) ∨
      (c = 14 ∧ y = 6 ∧ j = 12) := by omega
  have hj11 : 11 ≤ j := by omega
  have hj14 : j ≤ 14 := by omega
  obtain ⟨g,J,hg,hJeq,hgwidth,hgcols,hgo,hshape⟩ :=
    actual_one_six_thirteen_fourteen_previous j (t-2) H f hj11 hj14
      (by omega) (by omega) hf hF
  have hgtime : (t-2)-1 = t-3 := by omega
  rw [hgtime] at hg
  exact ⟨hL,hL9,e,K,he,hKeq,hewidth,hecols,heo,y,hE,
    f,H,hf,hHeq,hfwidth,hfcols,hfo,j,hF,htriple,
    g,J,hg,hJeq,hgwidth,hgcols,hgo,hshape⟩

def ExtendedTerminalHistory (t L : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K+1 = L ∧
    nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K = 1 ∧
    wordPrefix (columnSum e K) 5 = [10,13,12,2,9] ∧
    ∃ f H, Canonical (orbit 196 (t-2)) f H ∧ H = K ∧
      nextWidth (columnSum f H) H = K ∧
      (∀ i, i < K → nextColumns (columnSum f H) H i = columnSum e K i) ∧
      DecimalDigits.carry (columnSum f H) H = 0 ∧
      ∃ c, (c = 9 ∨ c = 14) ∧
        wordPrefix (columnSum f H) 5 = [5,6,16,0,c] ∧
        NongrowingContinuation (t-2) H f c

/-- Add the new ancestors to the supplied terminal-history witnesses themselves. -/
theorem refine_terminal_history
    (t L : Nat) (d : Nat → Nat) (ht : 5 ≤ t)
    (history : NongrowingTerminalHistory t L d) :
    ExtendedTerminalHistory t L d := by
  obtain ⟨e,K,he,hKeq,hewidth,hecols,heo,hE,
    f,H,hf,hHeq,hfwidth,hfcols,hfo,hchoice⟩ := history
  refine ⟨e,K,he,hKeq,hewidth,hecols,heo,hE,
    f,H,hf,hHeq,hfwidth,hfcols,hfo,?_⟩
  rcases hchoice with h9 | h14
  · exact ⟨9,Or.inl rfl,h9,
      actual_five_six_sixteen_zero_history 9 (t-2) H f
        (Or.inl rfl) (by omega) hf h9⟩
  · exact ⟨14,Or.inr rfl,h14,
      actual_five_six_sixteen_zero_history 14 (t-2) H f
        (Or.inr rfl) (by omega) hf h14⟩

/-- The original terminal word acquires three more ancestors at the same time threshold. -/
theorem actual_one_five_seven_five_twelve_extended_history
    (t L : Nat) (d : Nat → Nat) (ht : 5 ≤ t)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [1,5,7,5,12]) :
    ExtendedTerminalHistory t L d := by
  exact refine_terminal_history t L d ht
    (actual_one_five_seven_five_twelve_history t L d ht hd hp)

/-- The supplied extended history itself forces the original terminal width. -/
theorem extended_terminal_history_width
    (t L : Nat) (d : Nat → Nat)
    (history : ExtendedTerminalHistory t L d) :
    10 ≤ L := by
  obtain ⟨_e,K,_he,hKeq,_hewidth,_hecols,_heo,_hE,
    _f,H,_hf,hHeq,_hfwidth,_hfcols,_hfo,
    _c,_hc,_hF,hcontinuation⟩ := history
  have hH := hcontinuation.1
  omega

/-- Genuine earlier rows improve the terminal word's width bound from seven to ten. -/
theorem actual_one_five_seven_five_twelve_extended_width
    (t L : Nat) (d : Nat → Nat) (ht : 5 ≤ t)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [1,5,7,5,12]) :
    10 ≤ L := by
  exact extended_terminal_history_width t L d
    (actual_one_five_seven_five_twelve_extended_history t L d ht hd hp)

def ExtendedZeroPortTailHistory (t L : Nat) (d : Nat → Nat) (r z : Nat) : Prop :=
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
          r = 0 ∧ z = 0 ∧ ExtendedTerminalHistory (t-3) J g))

/-- Preserve the same original tail, including its untouched growing alternative. -/
theorem refine_refined_zero_port_tail_history
    (t L : Nat) (d : Nat → Nat) (r z : Nat)
    (ht : 8 ≤ t) (history : RefinedZeroPortTailHistory t L d r z) :
    ExtendedZeroPortTailHistory t L d r z := by
  obtain ⟨e,K,he,hKeq,hewidth,hecols,heo,hE,
    f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
    g,J,hg,hgwidth,hgcols,hchoice⟩ := history
  refine ⟨e,K,he,hKeq,hewidth,hecols,heo,hE,
    f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,g,J,hg,hgwidth,hgcols,?_⟩
  rcases hchoice with hG | hN
  · exact Or.inl hG
  · obtain ⟨hgo,hJeq,hGprefix,hrzero,hzzero,hterminal⟩ := hN
    have hextension := refine_terminal_history (t-3) J g (by omega) hterminal
    exact Or.inr ⟨hgo,hJeq,hGprefix,hrzero,hzzero,hextension⟩

/-- The nongrowing third alternative extends at the unchanged generic threshold. -/
theorem actual_zero_ports_extended_history
    (t L : Nat) (d : Nat → Nat) (r z : Nat)
    (ht : 8 ≤ t) (hL : 6 ≤ L) (hr : r ≤ 1) (hz : z ≤ 1)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [10,3,0,8+9*r,5+9*z]) :
    ExtendedZeroPortTailHistory t L d r z := by
  exact refine_refined_zero_port_tail_history t L d r z ht
    (actual_zero_ports_refined_history t L d r z ht hL hr hz hd hp)

/-- Retain the original first-growing branch and all existing same-row links. -/
theorem actual_nine_thirteen_bzero_extended_nongrowing_tail
    (t L : Nat) (d : Nat → Nat)
    (ht : 12 ≤ t) (hL : 7 ≤ L)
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
                ExtendedZeroPortTailHistory (t-4) N h r z))) := by
  obtain ⟨e,K,he,hwidth,hcols,hchoice⟩ :=
    actual_nine_thirteen_bzero_refined_nongrowing_tail t L d ht hL hd hp
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  rcases hchoice with hG | hN
  · exact Or.inl hG
  · obtain ⟨heo,hKeq,hE,f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
      g,J,hg,hJeq,hgwidth,hgcols,hgo,hGprefix,
      h,N,hh,hNeq,hhwidth,hhcols,hho,r,z,hr,hz,hV,htail⟩ := hN
    have hrefined := refine_refined_zero_port_tail_history (t-4) N h r z (by omega) htail
    exact Or.inr ⟨heo,hKeq,hE,f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
      g,J,hg,hJeq,hgwidth,hgcols,hgo,hGprefix,
      h,N,hh,hNeq,hhwidth,hhcols,hho,r,z,hr,hz,hV,hrefined⟩

#print axioms actual_five_six_sixteen_zero_width
#print axioms actual_five_six_sixteen_zero_nine_width
#print axioms five_six_sixteen_forward_nongrowing
#print axioms five_six_sixteen_nongrowing_source
#print axioms two_thirteen_seven_nongrowing_source
#print axioms actual_five_six_sixteen_zero_previous
#print axioms actual_two_thirteen_seven_previous
#print axioms one_six_thirteen_fourteen_growing_source
#print axioms actual_one_six_thirteen_fourteen_previous
#print axioms actual_five_six_sixteen_zero_history
#print axioms refine_terminal_history
#print axioms actual_one_five_seven_five_twelve_extended_history
#print axioms extended_terminal_history_width
#print axioms actual_one_five_seven_five_twelve_extended_width
#print axioms refine_refined_zero_port_tail_history
#print axioms actual_zero_ports_extended_history
#print axioms actual_nine_thirteen_bzero_extended_nongrowing_tail

end Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingContinuation
