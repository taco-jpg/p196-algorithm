import P196.Actual196BSecondNongrowingRootOneLowZeroFifthRow

/-!
Exact predecessor alternatives for [9,13,8+9*b,10,9].
Growing forces b=0 and retains four reverse-carry bits. Nongrowing
retains three exact five-column possibilities. Actual wrappers retain
the same canonical rows, complete width links and all forward columns.
The local uncons and prefix helpers are exact utility copies from
LowZeroFifthRow. The local growing_pair_bounds is an attributed exact
utility copy from LowFifthZeroBranch; no parent-private name is imported.
Independent review and strict execution remain pending.
-/
namespace Actual196BSecondNongrowingRootOneLowNineThirteenTransport

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness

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
  | cons ha hz hy hv tail =>
      exact ⟨_,_,_,rfl,ha,hz,hy,hv,tail⟩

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

private theorem growing_pair_bounds
    (q : Nat → Nat) (K v w : Nat)
    (ha : Admissible K q) (hK : 2 ≤ K)
    (hv1 : 1 ≤ v) (hv9 : v ≤ 9)
    (ho : DecimalDigits.carry q K = 1)
    (h0 : nextColumns q K 0 = v) (h1 : nextColumns q K 1 = w) :
    v ≤ w+1 ∧ w ≤ v+10 := by
  have htail := actual_overflowTail q K 1 1 ha (by decide) (by omega) ho
  have hidx : K-1+1 = K := by omega
  rw [Nat.sub_self,hidx,ho] at htail
  change OverflowTail [nextColumns q K 1] [q 1]
    (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
  have hemit := folded_emission_overflow q K 0 ha.1 ho
  have houter : v = 1 + SevenColumn.lowDigit (q 0) 0 := by
    rw [← h0]
    simpa only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false,ho,
      DecimalDigits.carry,SevenColumn.lowDigit,Nat.add_comm] using hemit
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
  rw [h1,hzero,hlow] at htail
  obtain ⟨a,z1,_r,_hs,_ha,hz1,hy1,hv,_tail⟩ := overflow_uncons htail
  exact growing_output_bounds v 1 w a z1 (by decide) hz1 hy1 hv

/-- Nongrowing alternatives retain the original bit. -/
def NongrowingSources (b : Nat) (s : List Nat) : Prop :=
  (b = 0 ∧ s = [4,16,13,14,14]) ∨
  (b = 1 ∧ (s = [4,16,18,4,9] ∨ s = [4,16,18,4,14]))

/-- Every surviving growing source retains its four bounded ports. -/
def GrowingSources (b : Nat) (s : List Nat) : Prop :=
  b = 0 ∧ ∃ p q r z,
    p ≤ 1 ∧ q ≤ 1 ∧ r ≤ 1 ∧ z ≤ 1 ∧
    s = [18,4+9*p,4+9*q,6+9*r,3+9*z]

/-- Both modes refer to the same supplied source row. -/
def SourceShape (b : Nat) (q : Nat → Nat) (K : Nat) : Prop :=
  (DecimalDigits.carry q K = 0 ∧ NongrowingSources b (wordPrefix q 5)) ∨
  (DecimalDigits.carry q K = 1 ∧ GrowingSources b (wordPrefix q 5))

theorem nine_thirteen_nongrowing_source
    (b : Nat) (hb : b ≤ 1) (s : List Nat)
    (h : NoOverflow [9,13,8+9*b,10,9] s 0 0) :
    NongrowingSources b s := by
  obtain ⟨a0,z0,s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  have hfirst : a0 = 4 ∧ z0 = 1 ∧ SevenColumn.carry a0 0 = 0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy0 hv0
    refine ⟨?_,?_,?_⟩ <;> simp only [SevenColumn.carry] <;> omega
  rw [hfirst.2.2,hfirst.2.1] at tail0
  obtain ⟨a1,z1,s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 13 a1 0 1 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have heq1' : a1 = 16 := by simpa using heq1
  have hport1' : z1 = 1 := by simpa using hport1
  rw [hlow1,hport1'] at tail1
  obtain ⟨a2,z2,s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique (8+9*b) a2 1 1 z2
    (by omega) (by omega) (by omega) ha2 (by decide) hz2 hy2 hv2
  have heq2' : a2 = 13+5*b := by omega
  have hport2' : z2 = 1-b := by omega
  rw [hlow2,hport2'] at tail2
  obtain ⟨a3,z3,s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨heq3,hport3,hlow3⟩ := nongrowing_inverse_unique 10 a3 1 (1-b) z3
    (by decide) (by decide) (by decide) ha3 (by decide) hz3 hy3 hv3
  have heq3' : a3 = 14-10*b := by omega
  have hport3' : z3 = 1 := by simpa using hport3
  rw [hlow3,hport3'] at tail3
  obtain ⟨a4,z4,s5,hs4,ha4,hz4,hy4,hv4,tail4⟩ := nongrowing_uncons tail3
  have hb' : b = 0 ∨ b = 1 := by omega
  rcases hb' with rfl | rfl
  · have heq4 : a4 = 14 := by
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy4 hv4
      omega
    apply Or.inl
    refine ⟨rfl,?_⟩
    cases tail4
    rw [hs0,hs1,hs2,hs3,hs4,hfirst.1,heq1',heq2',heq3',heq4]
  · have hlast : a4 = 9 ∨ a4 = 14 := by
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy4 hv4
      omega
    apply Or.inr
    refine ⟨rfl,?_⟩
    rcases hlast with heq4 | heq4
    · apply Or.inl
      cases tail4
      rw [hs0,hs1,hs2,hs3,hs4,hfirst.1,heq1',heq2',heq3',heq4]
    · apply Or.inr
      cases tail4
      rw [hs0,hs1,hs2,hs3,hs4,hfirst.1,heq1',heq2',heq3',heq4]

theorem nine_thirteen_growing_source
    (b : Nat) (s : List Nat)
    (h : OverflowTail [13,8+9*b,10,9] s 18 1 1) :
    b = 0 ∧ ∃ p q r z,
      p ≤ 1 ∧ q ≤ 1 ∧ r ≤ 1 ∧ z ≤ 1 ∧
      s = [4+9*p,4+9*q,6+9*r,3+9*z] := by
  obtain ⟨a1,z1,s1,hs1,ha1,hz1,hy1,hv1,tail1⟩ := overflow_uncons h
  obtain ⟨r1,hr1,hreverse1⟩ := tail1.outer_carry
  obtain ⟨heq1,hlow1⟩ := growing_source_balance 9 4 1 a1 z1 r1
    (by decide) (by decide) (by decide) ha1 hz1 hr1 hy1 hv1 hreverse1
  rw [hlow1,heq1] at tail1
  obtain ⟨a2,z2,s2,hs2,ha2,hz2,hy2,hv2,tail2⟩ := overflow_uncons tail1
  have hb0 : b = 0 := by
    have hbnd := growing_output_bounds 4 z1 (8+9*b) a2 z2 hz1 hz2 hy2 hv2
    omega
  have hv2' : 4+4 = lowDigit a2 z1 + lowDigit (4+9*z1) z2 := by
    simpa only [hb0,Nat.mul_zero,Nat.add_zero] using hv2
  obtain ⟨r2,hr2,hreverse2⟩ := tail2.outer_carry
  obtain ⟨heq2,hlow2⟩ := growing_source_balance 4 4 z1 a2 z2 r2
    (by decide) (by decide) hz1 ha2 hz2 hr2 hy2 hv2' hreverse2
  rw [hlow2,heq2] at tail2
  obtain ⟨a3,z3,s3,hs3,ha3,hz3,hy3,hv3,tail3⟩ := overflow_uncons tail2
  obtain ⟨r3,hr3,hreverse3⟩ := tail3.outer_carry
  obtain ⟨heq3,hlow3⟩ := growing_source_balance 4 6 z2 a3 z3 r3
    (by decide) (by decide) hz2 ha3 hz3 hr3 hy3 hv3 hreverse3
  rw [hlow3,heq3] at tail3
  obtain ⟨a4,z4,s4,hs4,ha4,hz4,hy4,hv4,tail4⟩ := overflow_uncons tail3
  obtain ⟨r4,hr4,hreverse4⟩ := tail4.outer_carry
  obtain ⟨heq4,_hlow4⟩ := growing_source_balance 6 3 z3 a4 z4 r4
    (by decide) (by decide) hz3 ha4 hz4 hr4 hy4 hv4 hreverse4
  refine ⟨hb0,z1,z2,z3,z4,by omega,by omega,by omega,by omega,?_⟩
  cases tail4
  rw [hs1,hs2,hs3,hs4,heq1,heq2,heq3,heq4]

private theorem nine_growing_tail
    (q : Nat → Nat) (K v w x y : Nat)
    (ha : Admissible K q) (hK : 5 ≤ K)
    (ho : DecimalDigits.carry q K = 1)
    (hp : wordPrefix (nextColumns q K) 5 = [9,v,w,x,y]) :
    q 0 = 18 ∧ OverflowTail [v,w,x,y] (segment q 1 4) 18 1 1 := by
  have htail := actual_overflowTail q K 1 4 ha (by decide) (by omega) ho
  have hidx : K-1+1 = K := by omega
  rw [Nat.sub_self,hidx,ho] at htail
  change OverflowTail (segment (nextColumns q K) 1 4) (segment q 1 4)
    (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
  have hhead := congrArg (fun w : List Nat => w.headD 0) hp
  change nextColumns q K 0 = 9 at hhead
  have hemit := folded_emission_overflow q K 0 ha.1 ho
  have houter : 9 = 1 + SevenColumn.lowDigit (q 0) 0 := by
    rw [← hhead]
    simpa only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false,ho,
      DecimalDigits.carry,SevenColumn.lowDigit,Nat.add_comm] using hemit
  have hq0 : q 0 < 19 := by
    have hh := ha.2.2.1 0 ha.1
    omega
  obtain ⟨z,hz,hy⟩ := htail.outer_carry
  obtain ⟨_hv,heq⟩ := overflowFirst_eq hq0 hz hy houter
  have hzero : q 0 = 18 := by
    simpa [overflowFirst] using heq.symm
  have hrest := congrArg List.tail hp
  change segment (nextColumns q K) 1 4 = [v,w,x,y] at hrest
  rw [hrest,hzero] at htail
  refine ⟨hzero,?_⟩
  change OverflowTail [v,w,x,y] (segment q 1 4) 18 1 1 at htail
  exact htail

theorem nine_thirteen_forward_source_shape
    (b : Nat) (q : Nat → Nat) (K : Nat)
    (hb : b ≤ 1) (ha : Admissible K q) (hK : 5 ≤ K)
    (hp : wordPrefix (nextColumns q K) 5 = [9,13,8+9*b,10,9]) :
    SourceShape b q K := by
  by_cases ho : DecimalDigits.carry q K = 0
  · have hno := actual_noOverflow q K 0 5 ha (by omega) ho
    simp only [Nat.sub_zero,DecimalDigits.carry,ho] at hno
    change NoOverflow (wordPrefix (nextColumns q K) 5) (wordPrefix q 5) 0 0 at hno
    rw [hp] at hno
    exact Or.inl ⟨ho,nine_thirteen_nongrowing_source b hb _ hno⟩
  · have hbound := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K = 1 := by omega
    obtain ⟨hzero,htail⟩ := nine_growing_tail q K 13 (8+9*b) 10 9 ha hK ho1 hp
    obtain ⟨hb0,p,c,r,z,hp1,hc1,hr1,hz1,hsource⟩ :=
      nine_thirteen_growing_source b _ htail
    refine Or.inr ⟨ho1,hb0,p,c,r,z,hp1,hc1,hr1,hz1,?_⟩
    change q 0 :: segment q 1 4 = [18,4+9*p,4+9*c,6+9*r,3+9*z]
    rw [hzero,hsource]

private theorem image_five
    (q r : Nat → Nat) (K L : Nat) (hL : 5 ≤ L)
    (hcols : ∀ i, i < L → nextColumns q K i = r i) :
    wordPrefix (nextColumns q K) 5 = wordPrefix r 5 := by
  rw [prefix_five,prefix_five,hcols 0 (by omega),hcols 1 (by omega),
    hcols 2 (by omega),hcols 3 (by omega),hcols 4 (by omega)]

theorem actual_nine_thirteen_fifth_predecessor
    (t L b : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hL : 6 ≤ L) (hb : b ≤ 1)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [9,13,8+9*b,10,9]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      SourceShape b (columnSum e K) K := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  have hmax : nextWidth (columnSum e K) K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 5 ≤ K := by omega
  have himage := image_five (columnSum e K) (columnSum d L) K L (by omega) hcols
  exact ⟨e,K,he,hwidth,hcols,nine_thirteen_forward_source_shape
    b (columnSum e K) K hb (canonical_admissible _ _ _ he) hK (himage.trans hp)⟩

/-- The pair [4,16] excludes growth for every later suffix. -/
theorem four_sixteen_forward_nongrowing
    (v w u : Nat) (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 5 ≤ K)
    (hp : wordPrefix (nextColumns q K) 5 = [4,16,v,w,u]) :
    DecimalDigits.carry q K = 0 := by
  by_cases ho : DecimalDigits.carry q K = 0
  · exact ho
  · have hbound := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K = 1 := by omega
    have h0 := congrArg (fun l : List Nat => l.headD 0) hp
    have h1 := congrArg (fun l : List Nat => l.tail.headD 0) hp
    change nextColumns q K 0 = 4 at h0
    change nextColumns q K 1 = 16 at h1
    have hbnd := growing_pair_bounds q K 4 16 ha (by omega)
      (by decide) (by decide) ho1 h0 h1
    omega

private theorem four_sixteen_thirteen_source
    (s : List Nat) (h : NoOverflow [4,16,13,14,14] s 0 0) :
    s = [2,8,6,17,6] := by
  obtain ⟨a0,z0,s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ :=
    nongrowing_uncons h
  have hrow0 : a0 = 2 ∧ z0 = 0 ∧
      SevenColumn.carry a0 0 = 0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy0 hv0
    refine ⟨?_,?_,?_⟩ <;> simp only [SevenColumn.carry] <;> omega
  rw [hrow0.2.2,hrow0.2.1] at tail0
  obtain ⟨a1,z1,s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ :=
    nongrowing_uncons tail0
  have hrow1 : a1 = 8 ∧ z1 = 0 ∧
      SevenColumn.carry a1 0 = 0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 hv1
    refine ⟨?_,?_,?_⟩ <;> simp only [SevenColumn.carry] <;> omega
  rw [hrow1.2.2,hrow1.2.1] at tail1
  obtain ⟨a2,z2,s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ :=
    nongrowing_uncons tail1
  have hrow2 : a2 = 6 ∧ z2 = 1 ∧
      SevenColumn.carry a2 0 = 0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2
    refine ⟨?_,?_,?_⟩ <;> simp only [SevenColumn.carry] <;> omega
  rw [hrow2.2.2,hrow2.2.1] at tail2
  obtain ⟨a3,z3,s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ :=
    nongrowing_uncons tail2
  have hrow3 : a3 = 17 ∧ z3 = 0 ∧
      SevenColumn.carry a3 0 = 1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3
    refine ⟨?_,?_,?_⟩ <;> simp only [SevenColumn.carry] <;> omega
  rw [hrow3.2.2,hrow3.2.1] at tail3
  obtain ⟨a4,z4,s5,hs4,ha4,hz4,hy4,hv4,tail4⟩ :=
    nongrowing_uncons tail3
  have hrow4 : a4 = 6 ∧ z4 = 1 ∧
      SevenColumn.carry a4 1 = 0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy4 hv4
    refine ⟨?_,?_,?_⟩ <;> simp only [SevenColumn.carry] <;> omega
  cases tail4
  rw [hs0,hs1,hs2,hs3,hs4,hrow0.1,hrow1.1,hrow2.1,hrow3.1,hrow4.1]

private theorem four_sixteen_eighteen_nine_source
    (s : List Nat) (h : NoOverflow [4,16,18,4,9] s 0 0) :
    s = [2,8,9,2,4] := by
  obtain ⟨a0,z0,s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ :=
    nongrowing_uncons h
  have hrow0 : a0 = 2 ∧ z0 = 0 ∧
      SevenColumn.carry a0 0 = 0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy0 hv0
    refine ⟨?_,?_,?_⟩ <;> simp only [SevenColumn.carry] <;> omega
  rw [hrow0.2.2,hrow0.2.1] at tail0
  obtain ⟨a1,z1,s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ :=
    nongrowing_uncons tail0
  have hrow1 : a1 = 8 ∧ z1 = 0 ∧
      SevenColumn.carry a1 0 = 0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 hv1
    refine ⟨?_,?_,?_⟩ <;> simp only [SevenColumn.carry] <;> omega
  rw [hrow1.2.2,hrow1.2.1] at tail1
  obtain ⟨a2,z2,s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ :=
    nongrowing_uncons tail1
  have hrow2 : a2 = 9 ∧ z2 = 0 ∧
      SevenColumn.carry a2 0 = 0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2
    refine ⟨?_,?_,?_⟩ <;> simp only [SevenColumn.carry] <;> omega
  rw [hrow2.2.2,hrow2.2.1] at tail2
  obtain ⟨a3,z3,s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ :=
    nongrowing_uncons tail2
  have hrow3 : a3 = 2 ∧ z3 = 0 ∧
      SevenColumn.carry a3 0 = 0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3
    refine ⟨?_,?_,?_⟩ <;> simp only [SevenColumn.carry] <;> omega
  rw [hrow3.2.2,hrow3.2.1] at tail3
  obtain ⟨a4,z4,s5,hs4,ha4,hz4,hy4,hv4,tail4⟩ :=
    nongrowing_uncons tail3
  have hrow4 : a4 = 4 ∧ z4 = 1 ∧
      SevenColumn.carry a4 0 = 0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy4 hv4
    refine ⟨?_,?_,?_⟩ <;> simp only [SevenColumn.carry] <;> omega
  cases tail4
  rw [hs0,hs1,hs2,hs3,hs4,hrow0.1,hrow1.1,hrow2.1,hrow3.1,hrow4.1]

private theorem four_sixteen_eighteen_fourteen_source
    (s : List Nat) (h : NoOverflow [4,16,18,4,14] s 0 0) :
    s = [2,8,9,2,7] := by
  obtain ⟨a0,z0,s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ :=
    nongrowing_uncons h
  have hrow0 : a0 = 2 ∧ z0 = 0 ∧
      SevenColumn.carry a0 0 = 0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy0 hv0
    refine ⟨?_,?_,?_⟩ <;> simp only [SevenColumn.carry] <;> omega
  rw [hrow0.2.2,hrow0.2.1] at tail0
  obtain ⟨a1,z1,s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ :=
    nongrowing_uncons tail0
  have hrow1 : a1 = 8 ∧ z1 = 0 ∧
      SevenColumn.carry a1 0 = 0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 hv1
    refine ⟨?_,?_,?_⟩ <;> simp only [SevenColumn.carry] <;> omega
  rw [hrow1.2.2,hrow1.2.1] at tail1
  obtain ⟨a2,z2,s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ :=
    nongrowing_uncons tail1
  have hrow2 : a2 = 9 ∧ z2 = 0 ∧
      SevenColumn.carry a2 0 = 0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2
    refine ⟨?_,?_,?_⟩ <;> simp only [SevenColumn.carry] <;> omega
  rw [hrow2.2.2,hrow2.2.1] at tail2
  obtain ⟨a3,z3,s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ :=
    nongrowing_uncons tail2
  have hrow3 : a3 = 2 ∧ z3 = 0 ∧
      SevenColumn.carry a3 0 = 0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3
    refine ⟨?_,?_,?_⟩ <;> simp only [SevenColumn.carry] <;> omega
  rw [hrow3.2.2,hrow3.2.1] at tail3
  obtain ⟨a4,z4,s5,hs4,ha4,hz4,hy4,hv4,tail4⟩ :=
    nongrowing_uncons tail3
  have hrow4 : a4 = 7 ∧ z4 = 0 ∧
      SevenColumn.carry a4 0 = 0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy4 hv4
    refine ⟨?_,?_,?_⟩ <;> simp only [SevenColumn.carry] <;> omega
  cases tail4
  rw [hs0,hs1,hs2,hs3,hs4,hrow0.1,hrow1.1,hrow2.1,hrow3.1,hrow4.1]

/-- The second nongrowing row retains the same original bit. -/
def SecondNongrowingSources (b : Nat) (s : List Nat) : Prop :=
  (b = 0 ∧ s = [2,8,6,17,6]) ∨
  (b = 1 ∧ (s = [2,8,9,2,4] ∨ s = [2,8,9,2,7]))

theorem four_sixteen_nongrowing_cases
    (b : Nat) (p s : List Nat)
    (hp : NongrowingSources b p) (h : NoOverflow p s 0 0) :
    SecondNongrowingSources b s := by
  rcases hp with ⟨hb,hp⟩ | ⟨hb,hp⟩
  · rw [hp] at h
    exact Or.inl ⟨hb,four_sixteen_thirteen_source s h⟩
  · apply Or.inr
    refine ⟨hb,?_⟩
    rcases hp with hp | hp
    · rw [hp] at h
      exact Or.inl (four_sixteen_eighteen_nine_source s h)
    · rw [hp] at h
      exact Or.inr (four_sixteen_eighteen_fourteen_source s h)

theorem actual_four_sixteen_source_predecessor
    (t L b : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hL : 6 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : NongrowingSources b (wordPrefix (columnSum d L) 5)) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      SecondNongrowingSources b (wordPrefix (columnSum e K) 5) := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  have hmax : nextWidth (columnSum e K) K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 5 ≤ K := by omega
  have himage := image_five (columnSum e K) (columnSum d L) K L (by omega) hcols
  have hprefix : ∃ v w u, wordPrefix (columnSum d L) 5 = [4,16,v,w,u] := by
    rcases hp with ⟨_hb,hp⟩ | ⟨_hb,hp⟩
    · exact ⟨13,14,14,hp⟩
    · rcases hp with hp | hp
      · exact ⟨18,4,9,hp⟩
      · exact ⟨18,4,14,hp⟩
  obtain ⟨v,w,u,hprefix⟩ := hprefix
  have ha := canonical_admissible _ _ _ he
  have ho := four_sixteen_forward_nongrowing v w u (columnSum e K) K
    ha hK (himage.trans hprefix)
  have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := actual_noOverflow (columnSum e K) K 0 5 ha (by omega) ho
  simp only [Nat.sub_zero,DecimalDigits.carry,ho] at hno
  change NoOverflow (wordPrefix (nextColumns (columnSum e K) K) 5)
    (wordPrefix (columnSum e K) 5) 0 0 at hno
  rw [himage] at hno
  exact ⟨e,K,he,hKeq,hwidth,hcols,ho,four_sixteen_nongrowing_cases b _ _ hp hno⟩

/-- Preserve the growing alternative, or retain two actual nongrowing rows. -/
theorem actual_nine_thirteen_fifth_history
    (t L b : Nat) (d : Nat → Nat)
    (ht : 2 ≤ t) (hL : 6 ≤ L) (hb : b ≤ 1)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [9,13,8+9*b,10,9]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      ((DecimalDigits.carry (columnSum e K) K = 1 ∧
        GrowingSources b (wordPrefix (columnSum e K) 5)) ∨
       (DecimalDigits.carry (columnSum e K) K = 0 ∧ K = L ∧
        NongrowingSources b (wordPrefix (columnSum e K) 5) ∧
        ∃ f H, Canonical (orbit 196 (t-2)) f H ∧ H = K ∧
          nextWidth (columnSum f H) H = K ∧
          (∀ i, i < K → nextColumns (columnSum f H) H i = columnSum e K i) ∧
          DecimalDigits.carry (columnSum f H) H = 0 ∧
          SecondNongrowingSources b (wordPrefix (columnSum f H) 5))) := by
  obtain ⟨e,K,he,hwidth,hcols,hshape⟩ :=
    actual_nine_thirteen_fifth_predecessor t L b d (by omega) hL hb hd hp
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  rcases hshape with ⟨ho,hN⟩ | ⟨ho,hG⟩
  · have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
    obtain ⟨f,H,hf,hHeq,hfwidth,hfcols,hfo,hF⟩ :=
      actual_four_sixteen_source_predecessor (t-1) K b e
        (by omega) (by omega) he hN
    have htime : (t-1)-1 = t-2 := by omega
    exact Or.inr ⟨ho,hKeq,hN,f,H,by simpa only [htime] using hf,
      hHeq,hfwidth,hfcols,hfo,hF⟩
  · exact Or.inl ⟨ho,hG⟩

#print axioms nine_thirteen_nongrowing_source
#print axioms nine_thirteen_growing_source
#print axioms nine_thirteen_forward_source_shape
#print axioms actual_nine_thirteen_fifth_predecessor
#print axioms four_sixteen_forward_nongrowing
#print axioms four_sixteen_nongrowing_cases
#print axioms actual_four_sixteen_source_predecessor
#print axioms actual_nine_thirteen_fifth_history

end Actual196BSecondNongrowingRootOneLowNineThirteenTransport
