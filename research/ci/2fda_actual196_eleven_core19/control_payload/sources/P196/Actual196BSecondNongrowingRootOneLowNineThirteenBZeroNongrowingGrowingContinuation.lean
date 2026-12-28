import P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingNext

/-!
Continue the same growing-source row supplied by NongrowingNext.
The regular terminal family and the exceptional terminal-nine family are
kept separate. Both next modes retain the genuine canonical predecessor,
all pointwise column equations and every earlier witness. The predecessor
of each resulting row is nongrowing; the accepted four-seventeen theorem
is reused for the nongrowing branch. The five private structural utilities
below are exact attributed copies from NongrowingNext.
No inverse query, enumeration, proof invocation or admission is performed.
-/
namespace Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingGrowingContinuation

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowReturnObstruction
open Actual196BSecondNongrowingRootOneThreeStepMode
open Actual196BSecondNongrowingRootOneLowFourStepMode
open Actual196BSecondNongrowingRootOneLowNineThirteenTransport
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroTailModes
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingTail
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingContinuation
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingNext

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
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


def RegularNongrowingSource (j a b c : Nat) : List Nat :=
  [4,17,10+5*a,10*(1-a)+1+5*b,
   10*(1-b)+(j-11+a+9*c)/2]

def ExceptionalNongrowingSource (a : Nat) (s : List Nat) : Prop :=
  s = [4,17,10+5*a,10*(1-a)+1,14] ∨
    (a = 1 ∧ s = [4,17,15,1,9])

private theorem nine_fifteen_nongrowing_ports
    (a b D : Nat) (s : List Nat) (ha : a < 2) (hb : b < 2)
    (h : NoOverflow [9,15,2+9*a,4+9*b,D] s 0 0) :
    ∃ v z, v < 19 ∧ z < 2 ∧ SevenColumn.carry v z = 1-b ∧
      D = lowDigit v (1-a) + lowDigit v z ∧
      s = [4,17,10+5*a,10*(1-a)+1+5*b,v] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nine_zero_ports a0 z0 ha0 hz0 hy0 hv0
  rw [hlow0,hport0] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 15 a1 0 1 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have heq1' : a1 = 17 := by simpa using heq1
  have hport1' : z1 = 1 := by simpa using hport1
  rw [hlow1,hport1'] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique (2+9*a) a2 1 1 z2
    (by omega) (by omega) (by omega) ha2 (by decide) hz2 hy2 hv2
  have heq2' : a2 = 10+5*a := by omega
  have hport2' : z2 = 1-a := by omega
  rw [hlow2,hport2'] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨heq3,hport3,hlow3⟩ := nongrowing_inverse_unique (4+9*b) a3 1 (1-a) z3
    (by omega) (by omega) (by omega) ha3 (by decide) hz3 hy3 hv3
  have heq3' : a3 = 10*(1-a)+1+5*b := by omega
  have hport3' : z3 = 1-b := by omega
  rw [hlow3,hport3'] at tail3
  obtain ⟨a4,z4,_s5,hs4,ha4,hz4,hy4,hv4,tail4⟩ := nongrowing_uncons tail3
  cases tail4
  refine ⟨a4,z4,ha4,hz4,hy4,hv4,?_⟩
  rw [hs0,hs1,hs2,hs3,hs4,heq0,heq1',heq2',heq3']

/-- The regular nongrowing source is exact in all five columns. -/
theorem nine_fifteen_regular_nongrowing_source
    (j a b c : Nat) (s : List Nat)
    (hj11 : 11 ≤ j) (hj14 : j ≤ 14)
    (ha : a < 2) (hb : b < 2) (hc : c < 2)
    (h : NoOverflow [9,15,2+9*a,4+9*b,(j-10)+9*c] s 0 0) :
    s = RegularNongrowingSource j a b c := by
  obtain ⟨v,z,hv,hz,hy,he,hs⟩ := nine_fifteen_nongrowing_ports a b _ s ha hb h
  obtain ⟨heq,_hport,_hlow⟩ := nongrowing_inverse_unique ((j-10)+9*c)
    v (1-a) (1-b) z (by omega) (by omega) (by omega)
    hv (by omega) hz hy he
  have hsub : ((j-10)+9*c)-(1-a) = j-11+a+9*c := by omega
  rw [hsub] at heq
  unfold RegularNongrowingSource
  rw [hs,heq]

private theorem nongrowing_terminal_nine
    (a v z : Nat) (ha : a < 2) (hv : v < 19) (hz : z < 2)
    (hy : SevenColumn.carry v z = 1)
    (he : 9 = lowDigit v (1-a) + lowDigit v z) :
    v = 14 ∨ (a = 1 ∧ v = 9) := by
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy he
  omega

/-- The terminal-nine degeneracy remains an explicit second source. -/
theorem nine_fifteen_exceptional_nongrowing_source
    (a : Nat) (s : List Nat) (ha : a < 2)
    (h : NoOverflow [9,15,2+9*a,4,9] s 0 0) :
    ExceptionalNongrowingSource a s := by
  have h' : NoOverflow [9,15,2+9*a,4+9*0,9] s 0 0 := h
  obtain ⟨v,z,hv,hz,hy,he,hs⟩ :=
    nine_fifteen_nongrowing_ports a 0 9 s ha (by decide) h'
  have hcases := nongrowing_terminal_nine a v z ha hv hz hy he
  rcases hcases with hv14 | hterminal
  · exact Or.inl (by simpa only [hv14,Nat.mul_zero,Nat.add_zero] using hs)
  · obtain ⟨ha1,hv9⟩ := hterminal
    refine Or.inr ⟨ha1,?_⟩
    simpa only [ha1,hv9,Nat.sub_self,Nat.mul_zero,Nat.zero_add,
      Nat.mul_one,Nat.add_zero] using hs

def RegularGrowingSource (j b : Nat) (s : List Nat) : Prop :=
  (b = 0 ∧ ∃ p r, p < 2 ∧ r < 2 ∧
    s = [18,6+9*p,14,9,j-11] ∧ SevenColumn.carry (j-11) r = 0) ∨
  (b = 1 ∧ ∃ p q r z h, p < 2 ∧ q < 2 ∧ r < 2 ∧ z < 2 ∧ h < 2 ∧
    s = [18,6+9*p,5+9*q,8+9*r,(j-9)+9*z] ∧
    SevenColumn.carry ((j-9)+9*z) h = z)

def ExceptionalGrowingSource (s : List Nat) : Prop :=
  ∃ p r, p < 2 ∧ r < 2 ∧ r = 0 ∧
    s = [18,6+9*p,14,9,9] ∧ SevenColumn.carry 9 r = 0

private theorem nine_fifteen_growing_ports
    (a b D : Nat) (s : List Nat) (ha : a < 2)
    (h : OverflowTail [15,2+9*a,4+9*b,D] s 18 1 1) :
    a = 1 ∧ ∃ p q rest, p < 2 ∧ q < 2 ∧
      s = (6+9*p) :: (5+9*q) :: rest ∧
      OverflowTail [4+9*b,D] rest (5+9*q) q q := by
  obtain ⟨a1,z1,_s1,hs1,ha1,hz1,hy1,hv1,tail1⟩ := overflow_uncons h
  obtain ⟨r1,hr1,hrev1⟩ := tail1.outer_carry
  obtain ⟨heq1,hlow1⟩ := growing_source_balance 9 6 1 a1 z1 r1
    (by decide) (by decide) (by decide) ha1 hz1 hr1 hy1 hv1 hrev1
  rw [hlow1,heq1] at tail1
  obtain ⟨a2,z2,rest,hs2,ha2,hz2,hy2,hv2,tail2⟩ := overflow_uncons tail1
  have hbound := growing_output_bounds 6 z1 (2+9*a) a2 z2 hz1 hz2 hy2 hv2
  have haone : a = 1 := by omega
  rw [haone] at hv2
  change 6+5 = lowDigit a2 z1 + lowDigit (6+9*z1) z2 at hv2
  obtain ⟨r2,hr2,hrev2⟩ := tail2.outer_carry
  obtain ⟨heq2,hlow2⟩ := growing_source_balance 6 5 z1 a2 z2 r2
    (by decide) (by decide) hz1 ha2 hz2 hr2 hy2 hv2 hrev2
  rw [hlow2,heq2] at tail2
  refine ⟨haone,z1,z2,rest,hz1,hz2,?_,tail2⟩
  rw [hs1,hs2,heq1,heq2]

private theorem terminal_after_nine
    (D v r : Nat) (_hv : v < 19) (_hr : r < 2)
    (hc : SevenColumn.carry v r = 0)
    (he : D = lowDigit v 1 + 9) :
    (D = 9 ∧ v = 9 ∧ r = 0) ∨ (v < 9 ∧ D = v+10) := by
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at hc he
  omega

private theorem growing_four_boundary
    (q D : Nat) (s : List Nat) (hq : q < 2)
    (h : OverflowTail [4,D] s (5+9*q) q q) :
    q = 1 ∧ ∃ v r, v < 19 ∧ r < 2 ∧
      SevenColumn.carry v r = 0 ∧ s = [9,v] ∧
      ((D = 9 ∧ v = 9 ∧ r = 0) ∨ (v < 9 ∧ D = v+10)) := by
  obtain ⟨a3,z3,_s3,hs3,ha3,hz3,hy3,hv3,tail3⟩ := overflow_uncons h
  obtain ⟨hq1,hz0,ha9,hlow⟩ :=
    growing_minus_one_balance 5 q a3 z3 (by decide) hq ha3 hz3 hy3 hv3
  rw [hlow,ha9,hz0] at tail3
  obtain ⟨a4,z4,_s4,hs4,ha4,hz4,hy4,hv4,tail4⟩ := overflow_uncons tail3
  have hz40 : z4 = 0 := by
    simp only [SevenColumn.carry] at hy4
    omega
  obtain ⟨r4,hr4,hrev4⟩ := tail4.outer_carry
  rw [hz40] at hrev4 hv4
  change D = lowDigit a4 1 + 9 at hv4
  have hlast := terminal_after_nine D a4 r4 ha4 hr4 hrev4 hv4
  cases tail4
  refine ⟨hq1,a4,r4,ha4,hr4,hrev4,?_,hlast⟩
  rw [hs3,hs4,ha9]

/-- Growing forces a=c=1 while keeping the b=0 boundary separate. -/
theorem nine_fifteen_regular_growing_source
    (j a b c : Nat) (s : List Nat)
    (hj11 : 11 ≤ j) (hj14 : j ≤ 14)
    (ha : a < 2) (hb : b < 2) (hc : c < 2)
    (h : OverflowTail [15,2+9*a,4+9*b,(j-10)+9*c] s 18 1 1) :
    a = 1 ∧ c = 1 ∧ RegularGrowingSource j b (18 :: s) := by
  obtain ⟨haone,p,q,rest,hp,hq,hs,tail⟩ := nine_fifteen_growing_ports a b _ s ha h
  by_cases hb0 : b = 0
  · rw [hb0] at tail
    change OverflowTail [4,(j-10)+9*c] rest (5+9*q) q q at tail
    obtain ⟨hq1,v,r,hv,hr,hrev,hrest,hlast⟩ :=
      growing_four_boundary q ((j-10)+9*c) rest hq tail
    have hDne : (j-10)+9*c ≠ 9 := by omega
    have hsmall : v < 9 ∧ (j-10)+9*c = v+10 := by
      rcases hlast with hterminal | hregular
      · exact False.elim (hDne hterminal.1)
      · exact hregular
    have hcone : c = 1 := by omega
    have heqv : v = j-11 := by omega
    refine ⟨haone,hcone,Or.inl ⟨hb0,p,r,hp,hr,?_,?_⟩⟩
    · rw [hs,hrest,hq1,heqv]
    · rw [heqv] at hrev
      exact hrev
  · have hb1 : b = 1 := by omega
    rw [hb1] at tail
    change OverflowTail [13,(j-10)+9*c] rest (5+9*q) q q at tail
    obtain ⟨a3,z3,_s3,hs3,ha3,hz3,hy3,hv3,tail3⟩ := overflow_uncons tail
    obtain ⟨r3,hr3,hrev3⟩ := tail3.outer_carry
    obtain ⟨heq3,hlow3⟩ := growing_source_balance 5 8 q a3 z3 r3
      (by decide) (by decide) hq ha3 hz3 hr3 hy3 hv3 hrev3
    rw [hlow3,heq3] at tail3
    obtain ⟨a4,z4,_s4,hs4,ha4,hz4,hy4,hv4,tail4⟩ := overflow_uncons tail3
    have hbounds := growing_output_bounds 8 z3 ((j-10)+9*c) a4 z4 hz3 hz4 hy4 hv4
    have hcone : c = 1 := by omega
    have hdelta : 8+(j-9) = (j-10)+9*c := by omega
    have hv4' : 8+(j-9) = lowDigit a4 z3 + lowDigit (8+9*z3) z4 := by
      rw [hdelta]
      exact hv4
    obtain ⟨r4,hr4,hrev4⟩ := tail4.outer_carry
    obtain ⟨heq4,_hlow4⟩ := growing_source_balance 8 (j-9) z3 a4 z4 r4
      (by omega) (by omega) hz3 ha4 hz4 hr4 hy4 hv4' hrev4
    cases tail4
    refine ⟨haone,hcone,Or.inr ⟨hb1,p,q,z3,z4,r4,hp,hq,hz3,hz4,hr4,?_,?_⟩⟩
    · rw [hs,hs3,hs4,heq3,heq4]
    · rw [heq4] at hrev4
      exact hrev4

/-- The exceptional terminal-nine growing source remains distinct and exact. -/
theorem nine_fifteen_exceptional_growing_source
    (a : Nat) (s : List Nat) (ha : a < 2)
    (h : OverflowTail [15,2+9*a,4,9] s 18 1 1) :
    a = 1 ∧ ExceptionalGrowingSource (18 :: s) := by
  have h' : OverflowTail [15,2+9*a,4+9*0,9] s 18 1 1 := h
  obtain ⟨haone,p,q,rest,hp,hq,hs,tail⟩ := nine_fifteen_growing_ports a 0 9 s ha h'
  obtain ⟨hq1,v,r,_hv,hr,hrev,hrest,hlast⟩ := growing_four_boundary q 9 rest hq tail
  have hterminal : v = 9 ∧ r = 0 := by
    rcases hlast with hterminal | hsmall
    · exact hterminal.2
    · omega
  obtain ⟨hv9,hr0⟩ := hterminal
  refine ⟨haone,p,r,hp,hr,hr0,?_,?_⟩
  · rw [hs,hrest,hq1,hv9]
  · rw [hv9] at hrev
    exact hrev

def OlderNongrowing (t L : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
    nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K = 0

private theorem older_four_seventeen
    (t L : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hL : 3 ≤ L) (hd : Canonical (orbit 196 t) d L)
    (h0 : columnSum d L 0 = 4) (h1 : columnSum d L 1 = 17) :
    OlderNongrowing t L d := by
  obtain ⟨e,K,he,hwidth,hcols,ho⟩ :=
    actual_four_seventeen_nongrowing_predecessor t L d ht hL hd h0 h1
  have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
  exact ⟨e,K,he,hKeq,hwidth,hcols,ho⟩

private theorem older_large_head
    (t L : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hL : 1 ≤ L) (hd : Canonical (orbit 196 t) d L)
    (hhead : 10 < columnSum d L 0) :
    OlderNongrowing t L d := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have ho : DecimalDigits.carry q K = 0 := by
    by_cases hzero : DecimalDigits.carry q K = 0
    · exact hzero
    · have hc := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
      have hone : DecimalDigits.carry q K = 1 := by omega
      have hemit := folded_emission_overflow q K 0 ha.1 hone
      have houter : nextColumns q K 0 = 1 + SevenColumn.lowDigit (q 0) 0 := by
        simpa only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false,hone,
          DecimalDigits.carry,SevenColumn.lowDigit,Nat.add_comm] using hemit
      have hcol : nextColumns q K 0 = columnSum d L 0 := hcols 0 (by omega)
      have hlow : SevenColumn.lowDigit (q 0) 0 < 10 := by
        change (q 0 + 0) % 10 < 10
        exact Nat.mod_lt _ (by decide)
      omega
  have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
  exact ⟨e,K,he,hKeq,hwidth,hcols,ho⟩

private theorem actual_nine_fifteen_modes
    (a b D t L : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hL : 6 ≤ L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [9,15,2+9*a,4+9*b,D]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      ((DecimalDigits.carry (columnSum e K) K = 0 ∧ K = L ∧
        NoOverflow [9,15,2+9*a,4+9*b,D] (wordPrefix (columnSum e K) 5) 0 0) ∨
       (DecimalDigits.carry (columnSum e K) K = 1 ∧ K+1 = L ∧
        columnSum e K 0 = 18 ∧
        OverflowTail [15,2+9*a,4+9*b,D] (segment (columnSum e K) 1 4) 18 1 1)) := by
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
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  by_cases ho : DecimalDigits.carry q K = 0
  · have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
    exact Or.inl ⟨ho,hKeq,nongrowing_five q K _ ha hK ho hip⟩
  · have hc := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K = 1 := by omega
    have hKeq : K+1 = L := by simpa [nextWidth,ho1] using hwidth
    have htail := actual_overflowTail q K 1 4 ha (by decide) (by omega) ho1
    have hidx : K-1+1 = K := by omega
    rw [Nat.sub_self,hidx,ho1] at htail
    change OverflowTail (segment (nextColumns q K) 1 4) (segment q 1 4)
      (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
    have hhead := congrArg (fun xs : List Nat => xs.headD 0) hip
    change nextColumns q K 0 = 9 at hhead
    have hemit := folded_emission_overflow q K 0 ha.1 ho1
    have houter : nextColumns q K 0 = 1 + SevenColumn.lowDigit (q 0) 0 := by
      simpa only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false,ho1,
        DecimalDigits.carry,SevenColumn.lowDigit,Nat.add_comm] using hemit
    have houter9 : 9 = 1 + SevenColumn.lowDigit (q 0) 0 := by
      simpa only [hhead] using houter
    have hq0 : q 0 < 19 := by
      have hh := ha.2.2.1 0 ha.1
      omega
    obtain ⟨z,hz,hy⟩ := htail.outer_carry
    obtain ⟨_hv,heq⟩ := overflowFirst_eq hq0 hz hy houter9
    have hzero : q 0 = 18 := by
      change 18 = q 0 at heq
      exact heq.symm
    have hrest := congrArg List.tail hip
    change segment (nextColumns q K) 1 4 = [15,2+9*a,4+9*b,D] at hrest
    have hlow : SevenColumn.carry 18 0 = 1 := by decide
    rw [hrest,hzero,hlow] at htail
    exact Or.inr ⟨ho1,hKeq,hzero,htail⟩

def RegularTwoStep (j a b c t L : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
    nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    ((DecimalDigits.carry (columnSum e K) K = 0 ∧ K = L ∧
      wordPrefix (columnSum e K) 5 = RegularNongrowingSource j a b c ∧
      OlderNongrowing (t-1) K e) ∨
     (DecimalDigits.carry (columnSum e K) K = 1 ∧ K+1 = L ∧
      a = 1 ∧ c = 1 ∧ RegularGrowingSource j b (wordPrefix (columnSum e K) 5) ∧
      OlderNongrowing (t-1) K e))

def ExceptionalTwoStep (a t L : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
    nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    ((DecimalDigits.carry (columnSum e K) K = 0 ∧ K = L ∧
      ExceptionalNongrowingSource a (wordPrefix (columnSum e K) 5) ∧
      OlderNongrowing (t-1) K e) ∨
     (DecimalDigits.carry (columnSum e K) K = 1 ∧ K+1 = L ∧ a = 1 ∧
      ExceptionalGrowingSource (wordPrefix (columnSum e K) 5) ∧
      OlderNongrowing (t-1) K e))

/-- Both regular modes use the same predecessor, whose earlier mode is nongrowing. -/
theorem actual_nine_fifteen_regular_two_step
    (j a b c t L : Nat) (d : Nat → Nat)
    (hj11 : 11 ≤ j) (hj14 : j ≤ 14)
    (ha : a < 2) (hb : b < 2) (hc : c < 2)
    (ht : 2 ≤ t) (hL : 6 ≤ L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [9,15,2+9*a,4+9*b,(j-10)+9*c]) :
    RegularTwoStep j a b c t L d := by
  obtain ⟨e,K,he,hwidth,hcols,hchoice⟩ :=
    actual_nine_fifteen_modes a b ((j-10)+9*c) t L d (by omega) hL hd hp
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  rcases hchoice with hN | hG
  · obtain ⟨ho,hKeq,hlocal⟩ := hN
    have hsource := nine_fifteen_regular_nongrowing_source j a b c _
      hj11 hj14 ha hb hc hlocal
    have h0 := congrArg (fun xs : List Nat => xs.headD 0) hsource
    have h1 := congrArg (fun xs : List Nat => xs.tail.headD 0) hsource
    change columnSum e K 0 = 4 at h0
    change columnSum e K 1 = 17 at h1
    have holder := older_four_seventeen (t-1) K e (by omega) (by omega) he h0 h1
    exact Or.inl ⟨ho,hKeq,hsource,holder⟩
  · obtain ⟨ho,hKeq,hzero,hlocal⟩ := hG
    obtain ⟨haone,hcone,hsource⟩ := nine_fifteen_regular_growing_source j a b c _
      hj11 hj14 ha hb hc hlocal
    have hprefix : RegularGrowingSource j b (wordPrefix (columnSum e K) 5) := by
      change RegularGrowingSource j b (columnSum e K 0 :: segment (columnSum e K) 1 4)
      rw [hzero]
      exact hsource
    have holder := older_large_head (t-1) K e (by omega) (by omega) he (by omega)
    exact Or.inr ⟨ho,hKeq,haone,hcone,hprefix,holder⟩

/-- The terminal-nine alternatives retain their own exact same-row history. -/
theorem actual_nine_fifteen_exceptional_two_step
    (a t L : Nat) (d : Nat → Nat) (ha : a < 2)
    (ht : 2 ≤ t) (hL : 6 ≤ L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [9,15,2+9*a,4,9]) :
    ExceptionalTwoStep a t L d := by
  have hp' : wordPrefix (columnSum d L) 5 = [9,15,2+9*a,4+9*0,9] := hp
  obtain ⟨e,K,he,hwidth,hcols,hchoice⟩ :=
    actual_nine_fifteen_modes a 0 9 t L d (by omega) hL hd hp'
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  rcases hchoice with hN | hG
  · obtain ⟨ho,hKeq,hlocal⟩ := hN
    have hsource := nine_fifteen_exceptional_nongrowing_source a _ ha hlocal
    have hheads : columnSum e K 0 = 4 ∧ columnSum e K 1 = 17 := by
      rcases hsource with hs | ⟨_haone,hs⟩
      all_goals
        have h0 := congrArg (fun xs : List Nat => xs.headD 0) hs
        have h1 := congrArg (fun xs : List Nat => xs.tail.headD 0) hs
        exact ⟨h0,h1⟩
    have holder := older_four_seventeen (t-1) K e (by omega) (by omega) he hheads.1 hheads.2
    exact Or.inl ⟨ho,hKeq,hsource,holder⟩
  · obtain ⟨ho,hKeq,hzero,hlocal⟩ := hG
    obtain ⟨haone,hsource⟩ := nine_fifteen_exceptional_growing_source a _ ha hlocal
    have hprefix : ExceptionalGrowingSource (wordPrefix (columnSum e K) 5) := by
      change ExceptionalGrowingSource (columnSum e K 0 :: segment (columnSum e K) 1 4)
      rw [hzero]
      exact hsource
    have holder := older_large_head (t-1) K e (by omega) (by omega) he (by omega)
    exact Or.inr ⟨ho,hKeq,haone,hprefix,holder⟩

def ContinuedGrowingSource (j k t L : Nat) (d : Nat → Nat) : Prop :=
  ∃ a b c r, a < 2 ∧ b < 2 ∧ c < 2 ∧ r < 2 ∧
    ((k = 0 ∧ wordPrefix (columnSum d L) 5 =
        [9,15,2+9*a,4+9*b,(j-10)+9*c] ∧
      SevenColumn.carry ((j-10)+9*c) r = c ∧ RegularTwoStep j a b c t L d) ∨
     (k = 1 ∧ j = 11 ∧ b = 0 ∧ c = 1 ∧ r = 1 ∧
      wordPrefix (columnSum d L) 5 = [9,15,2+9*a,4,9] ∧
      ExceptionalTwoStep a t L d))

/-- Refine the supplied growing source without changing any original bit or port. -/
theorem refine_growing_source_history
    (j k t L : Nat) (d : Nat → Nat)
    (hj11 : 11 ≤ j) (hj14 : j ≤ 14)
    (ht : 2 ≤ t) (hL : 6 ≤ L) (hd : Canonical (orbit 196 t) d L)
    (history : GrowingSource j k (wordPrefix (columnSum d L) 5)) :
    ContinuedGrowingSource j k t L d := by
  obtain ⟨a,b,c,r,ha,hb,hc,hr,hchoice⟩ := history
  refine ⟨a,b,c,r,ha,hb,hc,hr,?_⟩
  rcases hchoice with hregular | hexception
  · obtain ⟨hk0,hp,hterminal⟩ := hregular
    have hnext := actual_nine_fifteen_regular_two_step j a b c t L d
      hj11 hj14 ha hb hc ht hL hd hp
    exact Or.inl ⟨hk0,hp,hterminal,hnext⟩
  · obtain ⟨hk1,hj,hb0,hc1,hr1,hp⟩ := hexception
    have hnext := actual_nine_fifteen_exceptional_two_step a t L d ha ht hL hd hp
    exact Or.inr ⟨hk1,hj,hb0,hc1,hr1,hp,hnext⟩

def ContinuedNextModes (j u v w k t L : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
    nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    ((DecimalDigits.carry (columnSum e K) K = 0 ∧ K = L ∧
      wordPrefix (columnSum e K) 5 = NongrowingSource j u v w k) ∨
     (DecimalDigits.carry (columnSum e K) K = 1 ∧ K+1 = L ∧
      u = 0 ∧ v = 0 ∧ w = 0 ∧ ContinuedGrowingSource j k (t-1) K e))

/-- Only the growing alternative gains new history; its existing predecessor is retained. -/
theorem refine_next_modes
    (j u v w k t L : Nat) (d : Nat → Nat)
    (hj11 : 11 ≤ j) (hj14 : j ≤ 14) (ht : 3 ≤ t) (hL : 7 ≤ L)
    (history : NextModes j u v w k t L d) :
    ContinuedNextModes j u v w k t L d := by
  obtain ⟨e,K,he,hwidth,hcols,hchoice⟩ := history
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  rcases hchoice with hN | hG
  · exact Or.inl hN
  · obtain ⟨ho,hKeq,hu,hv,hw,hsource⟩ := hG
    have hnext := refine_growing_source_history j k (t-1) K e
      hj11 hj14 (by omega) (by omega) he hsource
    exact Or.inr ⟨ho,hKeq,hu,hv,hw,hnext⟩

def ContinuedNongrowingContinuation (t L : Nat) (d : Nat → Nat) (c : Nat) : Prop :=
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
                [10,5+9*u,8+9*v,6+9*w,(j-6)+9*k] ∧
              ContinuedNextModes j u v w k (t-3) J g

/-- Keep all supplied continuation witnesses and extend only its growing-source branch. -/
theorem refine_next_nongrowing_continuation
    (c t L : Nat) (d : Nat → Nat) (ht : 6 ≤ t)
    (history : NextNongrowingContinuation t L d c) :
    ContinuedNongrowingContinuation t L d c := by
  obtain ⟨hL,hL9,e,K,he,hKeq,hewidth,hecols,heo,y,hE,
    f,H,hf,hHeq,hfwidth,hfcols,hfo,j,hF,htriple,
    g,J,hg,hJeq,hgwidth,hgcols,hgo,u,v,w,k,hu,hv,hw,hk,hG,hprevious⟩ := history
  have hj11 : 11 ≤ j := by omega
  have hj14 : j ≤ 14 := by omega
  have hnext := refine_next_modes j u v w k (t-3) J g
    hj11 hj14 (by omega) (by omega) hprevious
  exact ⟨hL,hL9,e,K,he,hKeq,hewidth,hecols,heo,y,hE,
    f,H,hf,hHeq,hfwidth,hfcols,hfo,j,hF,htriple,
    g,J,hg,hJeq,hgwidth,hgcols,hgo,u,v,w,k,hu,hv,hw,hk,hG,hnext⟩

/-- The actual five-six-sixteen row keeps both values of its fifth column. -/
theorem actual_five_six_sixteen_zero_continued_history
    (c t L : Nat) (d : Nat → Nat)
    (hc : c = 9 ∨ c = 14) (ht : 6 ≤ t)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [5,6,16,0,c]) :
    ContinuedNongrowingContinuation t L d c := by
  exact refine_next_nongrowing_continuation c t L d ht
    (actual_five_six_sixteen_zero_next_history c t L d hc (by omega) hd hp)

def ContinuedTerminalHistory (t L : Nat) (d : Nat → Nat) : Prop :=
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
        ContinuedNongrowingContinuation (t-2) H f c

/-- The supplied terminal history keeps all its canonical rows and column maps. -/
theorem refine_next_terminal_history
    (t L : Nat) (d : Nat → Nat) (ht : 8 ≤ t)
    (history : NextTerminalHistory t L d) :
    ContinuedTerminalHistory t L d := by
  obtain ⟨e,K,he,hKeq,hewidth,hecols,heo,hE,
    f,H,hf,hHeq,hfwidth,hfcols,hfo,c,hc,hF,hcontinuation⟩ := history
  have hnext := refine_next_nongrowing_continuation c (t-2) H f (by omega) hcontinuation
  exact ⟨e,K,he,hKeq,hewidth,hecols,heo,hE,
    f,H,hf,hHeq,hfwidth,hfcols,hfo,c,hc,hF,hnext⟩

/-- The actual terminal word inherits the new two-step restriction at age eight. -/
theorem actual_one_five_seven_five_twelve_continued_history
    (t L : Nat) (d : Nat → Nat) (ht : 8 ≤ t)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [1,5,7,5,12]) :
    ContinuedTerminalHistory t L d := by
  exact refine_next_terminal_history t L d ht
    (actual_one_five_seven_five_twelve_next_history t L d (by omega) hd hp)

def ContinuedZeroPortTailHistory (t L : Nat) (d : Nat → Nat) (r z : Nat) : Prop :=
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
          r = 0 ∧ z = 0 ∧ ContinuedTerminalHistory (t-3) J g))

/-- The third-growing alternative is retained verbatim on the same existing row. -/
theorem refine_next_zero_port_tail_history
    (t L : Nat) (d : Nat → Nat) (r z : Nat)
    (ht : 11 ≤ t) (history : NextZeroPortTailHistory t L d r z) :
    ContinuedZeroPortTailHistory t L d r z := by
  obtain ⟨e,K,he,hKeq,hewidth,hecols,heo,hE,
    f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
    g,J,hg,hgwidth,hgcols,hchoice⟩ := history
  refine ⟨e,K,he,hKeq,hewidth,hecols,heo,hE,
    f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,g,J,hg,hgwidth,hgcols,?_⟩
  rcases hchoice with hG | hN
  · exact Or.inl hG
  · obtain ⟨hgo,hJeq,hGprefix,hrzero,hzzero,hterminal⟩ := hN
    have hnext := refine_next_terminal_history (t-3) J g (by omega) hterminal
    exact Or.inr ⟨hgo,hJeq,hGprefix,hrzero,hzzero,hnext⟩

/-- The actual zero-port family retains all r,z choices and both incoming modes. -/
theorem actual_zero_ports_continued_history
    (t L : Nat) (d : Nat → Nat) (r z : Nat)
    (ht : 11 ≤ t) (hL : 6 ≤ L) (hr : r ≤ 1) (hz : z ≤ 1)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [10,3,0,8+9*r,5+9*z]) :
    ContinuedZeroPortTailHistory t L d r z := by
  exact refine_next_zero_port_tail_history t L d r z ht
    (actual_zero_ports_next_history t L d r z (by omega) hL hr hz hd hp)

/-- The original family retains its initial-growing alternative and every existing row. -/
theorem actual_nine_thirteen_bzero_continued_nongrowing_tail
    (t L : Nat) (d : Nat → Nat)
    (ht : 15 ≤ t) (hL : 7 ≤ L)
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
                ContinuedZeroPortTailHistory (t-4) N h r z))) := by
  obtain ⟨e,K,he,hwidth,hcols,hchoice⟩ :=
    actual_nine_thirteen_bzero_next_nongrowing_tail t L d (by omega) hL hd hp
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  rcases hchoice with hG | hN
  · exact Or.inl hG
  · obtain ⟨heo,hKeq,hE,f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
      g,J,hg,hJeq,hgwidth,hgcols,hgo,hGprefix,
      h,N,hh,hNeq,hhwidth,hhcols,hho,r,z,hr,hz,hV,htail⟩ := hN
    have hrefined := refine_next_zero_port_tail_history (t-4) N h r z (by omega) htail
    exact Or.inr ⟨heo,hKeq,hE,f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
      g,J,hg,hJeq,hgwidth,hgcols,hgo,hGprefix,
      h,N,hh,hNeq,hhwidth,hhcols,hho,r,z,hr,hz,hV,hrefined⟩

#print axioms nine_fifteen_regular_nongrowing_source
#print axioms nine_fifteen_exceptional_nongrowing_source
#print axioms nine_fifteen_regular_growing_source
#print axioms nine_fifteen_exceptional_growing_source
#print axioms actual_nine_fifteen_regular_two_step
#print axioms actual_nine_fifteen_exceptional_two_step
#print axioms refine_growing_source_history
#print axioms refine_next_modes
#print axioms refine_next_nongrowing_continuation
#print axioms actual_five_six_sixteen_zero_continued_history
#print axioms refine_next_terminal_history
#print axioms actual_one_five_seven_five_twelve_continued_history
#print axioms refine_next_zero_port_tail_history
#print axioms actual_zero_ports_continued_history
#print axioms actual_nine_thirteen_bzero_continued_nongrowing_tail

end Actual196BSecondNongrowingRootOneLowNineThirteenBZeroNongrowingGrowingContinuation
