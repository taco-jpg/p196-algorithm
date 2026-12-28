import P196.Actual196BSecondNongrowingRootOneLowNineThirteenTransport

/-!
Continue the b=0 nongrowing history of actual [9,13,8,10,9].
The already retained second row [2,8,6,17,6] cannot have a growing
predecessor. Its exact nongrowing source has head one, so the next
genuine predecessor is growing with an explicit relation between bits.
The separate initial growing alternative remains unrestricted here.
-/
namespace Actual196BSecondNongrowingRootOneLowNineThirteenBZeroContinuation

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowFourStepMode
open Actual196BSecondNongrowingRootOneLowNineThirteenTransport

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/- The six structural utilities below are exact attributed code copies
   from LowFiveSixSixTransport c118fdcc, used as a copy donor only. -/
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

/-- Equal consecutive growing outputs force a zero-or-nine source sum. -/
theorem growing_equal_balance (A p a z r : Nat)
    (hp : p < 2) (ha : a < 19) (hz : z < 2) (hr : r < 2)
    (hy : SevenColumn.carry (A+9*p) z = p)
    (hv : A = lowDigit a p + lowDigit (A+9*p) z)
    (hreverse : carry a r = z) :
    a = 9*z ∧ carry a p = z ∧ z ≤ p := by
  have hprev := Nat.mod_add_div (A+9*p+z) 10
  have hsource := Nat.mod_add_div (a+p) 10
  have hreverse_sum := Nat.mod_add_div (a+r) 10
  simp only [SevenColumn.carry] at hy hreverse
  simp only [SevenColumn.lowDigit] at hv
  rw [hy] at hprev
  rw [hreverse] at hreverse_sum
  have hbit : z ≤ p := by omega
  have heq : a = 9*z := by omega
  have hcarry : carry a p = z := by
    simp only [SevenColumn.carry]
    omega
  exact ⟨heq,hcarry,hbit⟩

/-- The output17 cannot follow the forced zero-or-nine source coefficient. -/
theorem two_eight_six_seventeen_growing_impossible
    (s : List Nat) (h : OverflowTail [8,6,17,6] s 11 1 1) : False := by
  obtain ⟨a1,z1,_s1,_hs1,ha1,hz1,hy1,hv1,tail1⟩ := overflow_uncons h
  obtain ⟨r1,hr1,hrev1⟩ := tail1.outer_carry
  obtain ⟨heq1,hlow1⟩ := growing_source_balance 2 6 1 a1 z1 r1
    (by decide) (by decide) (by decide) ha1 hz1 hr1 hy1 hv1 hrev1
  rw [hlow1,heq1] at tail1
  obtain ⟨a2,z2,_s2,_hs2,ha2,hz2,hy2,hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨r2,hr2,hrev2⟩ := tail2.outer_carry
  obtain ⟨heq2,hlow2,_hbit⟩ := growing_equal_balance 6 z1 a2 z2 r2
    hz1 ha2 hz2 hr2 hy2 hv2 hrev2
  rw [hlow2,heq2] at tail2
  obtain ⟨a3,z3,_s3,_hs3,_ha3,hz3,hy3,hv3,_tail3⟩ :=
    overflow_uncons tail2
  have hb := growing_output_bounds 0 z2 17 a3 z3 hz2 hz3
    (by simpa only [Nat.zero_add] using hy3)
    (by simpa only [Nat.zero_add] using hv3)
  omega

theorem two_eight_six_seventeen_nongrowing_source
    (s : List Nat) (h : NoOverflow [2,8,6,17,6] s 0 0) :
    s = [1,4,3,8,13] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ :=
    nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ :=
    nongrowing_inverse_unique 2 a0 0 0 z0
      (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have heq0' : a0 = 1 := by simpa using heq0
  have hport0' : z0 = 0 := by simpa using hport0
  rw [hlow0,hport0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ :=
    nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ :=
    nongrowing_inverse_unique 8 a1 0 0 z1
      (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have heq1' : a1 = 4 := by simpa using heq1
  have hport1' : z1 = 0 := by simpa using hport1
  rw [hlow1,hport1'] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ :=
    nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ :=
    nongrowing_inverse_unique 6 a2 0 0 z2
      (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have heq2' : a2 = 3 := by simpa using heq2
  have hport2' : z2 = 0 := by simpa using hport2
  rw [hlow2,hport2'] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ :=
    nongrowing_uncons tail2
  obtain ⟨heq3,hport3,hlow3⟩ :=
    nongrowing_inverse_unique 17 a3 0 0 z3
      (by decide) (by decide) (by decide) ha3 (by decide) hz3 hy3 hv3
  have heq3' : a3 = 8 := by simpa using heq3
  have hport3' : z3 = 1 := by simpa using hport3
  rw [hlow3,hport3'] at tail3
  obtain ⟨a4,z4,_s5,hs4,ha4,hz4,hy4,hv4,tail4⟩ :=
    nongrowing_uncons tail3
  obtain ⟨heq4,_hport4,_hlow4⟩ :=
    nongrowing_inverse_unique 6 a4 0 1 z4
      (by decide) (by decide) (by decide) ha4 (by decide) hz4 hy4 hv4
  have heq4' : a4 = 13 := by simpa using heq4
  cases tail4
  rw [hs0,hs1,hs2,hs3,hs4,heq0',heq1',heq2',heq3',heq4']

/-- The next growing row keeps four bounded bits and their order relation. -/
def NextGrowingSources (s : List Nat) : Prop :=
  ∃ p q r z, p ≤ 1 ∧ q ≤ 1 ∧ r ≤ 1 ∧ z ≤ 1 ∧ q ≤ p ∧
    s = [10,3+9*p,9*q,8+9*r,5+9*z]

theorem one_four_three_growing_source
    (s : List Nat) (h : OverflowTail [4,3,8,13] s 10 1 1) :
    NextGrowingSources (10 :: s) := by
  obtain ⟨a1,z1,_s1,hs1,ha1,hz1,hy1,hv1,tail1⟩ := overflow_uncons h
  obtain ⟨r1,hr1,hrev1⟩ := tail1.outer_carry
  obtain ⟨heq1,hlow1⟩ := growing_source_balance 1 3 1 a1 z1 r1
    (by decide) (by decide) (by decide) ha1 hz1 hr1 hy1 hv1 hrev1
  rw [hlow1,heq1] at tail1
  obtain ⟨a2,z2,_s2,hs2,ha2,hz2,hy2,hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨r2,hr2,hrev2⟩ := tail2.outer_carry
  obtain ⟨heq2,hlow2,hbit⟩ := growing_equal_balance 3 z1 a2 z2 r2
    hz1 ha2 hz2 hr2 hy2 hv2 hrev2
  rw [hlow2,heq2] at tail2
  obtain ⟨a3,z3,_s3,hs3,ha3,hz3,hy3,hv3,tail3⟩ := overflow_uncons tail2
  obtain ⟨r3,hr3,hrev3⟩ := tail3.outer_carry
  obtain ⟨heq3,hlow3⟩ := growing_source_balance 0 8 z2 a3 z3 r3
    (by decide) (by decide) hz2 ha3 hz3 hr3
    (by simpa only [Nat.zero_add] using hy3)
    (by simpa only [Nat.zero_add] using hv3) hrev3
  rw [hlow3,heq3] at tail3
  obtain ⟨a4,z4,_s4,hs4,ha4,hz4,hy4,hv4,tail4⟩ := overflow_uncons tail3
  obtain ⟨r4,hr4,hrev4⟩ := tail4.outer_carry
  obtain ⟨heq4,_hlow4⟩ := growing_source_balance 8 5 z3 a4 z4 r4
    (by decide) (by decide) hz3 ha4 hz4 hr4 hy4 hv4 hrev4
  refine ⟨z1,z2,z3,z4,by omega,by omega,by omega,by omega,hbit,?_⟩
  cases tail4
  rw [hs1,hs2,hs3,hs4,heq1,heq2,heq3,heq4]

/-- The SAME predecessor of this actual second row is nongrowing. -/
theorem actual_two_eight_six_seventeen_previous
    (t L : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hL : 6 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [2,8,6,17,6]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      K = L ∧ nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      wordPrefix (columnSum e K) 5 = [1,4,3,8,13] := by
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
  have ho : DecimalDigits.carry q K = 0 := by
    by_cases hz : DecimalDigits.carry q K = 0
    · exact hz
    · have hbound := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
      have ho1 : DecimalDigits.carry q K = 1 := by omega
      obtain ⟨_hhead,htail⟩ := growing_five_frame 2 8 6 17 6
        (by decide) (by decide) q K ha hK ho1 hip
      exact False.elim (two_eight_six_seventeen_growing_impossible _ htail)
  have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_five q K [2,8,6,17,6] ha hK ho hip
  exact ⟨e,K,he,hKeq,hwidth,hcols,ho,
    two_eight_six_seventeen_nongrowing_source _ hno⟩

/-- Head one forces the next SAME actual row to be growing. -/
theorem actual_one_four_three_previous
    (t L : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hL : 6 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [1,4,3,8,13]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      K+1 = L ∧ nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 1 ∧
      NextGrowingSources (wordPrefix (columnSum e K) 5) := by
  have hhead := congrArg (fun w : List Nat => w.headD 0) hp
  change columnSum d L 0 = 1 at hhead
  obtain ⟨e,K,he,hwidth,hcols,ho⟩ :=
    actual_head_one_growing_predecessor t L d ht (by omega) hd hhead
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change DecimalDigits.carry q K = 1 at ho
  change nextWidth q K = L at hwidth
  have hKeq : K+1 = L := by simpa [nextWidth,ho] using hwidth
  have hK : 5 ≤ K := by omega
  have hip := (image_five q K L d (by omega) hcols).trans hp
  obtain ⟨hzero,htail⟩ := growing_five_frame 1 4 3 8 13
    (by decide) (by decide) q K ha hK ho hip
  have hsource := one_four_three_growing_source _ htail
  have hword : wordPrefix q 5 = 10 :: segment q 1 4 := by
    change q 0 :: segment q 1 4 = 10 :: segment q 1 4
    rw [hzero]
  refine ⟨e,K,he,hKeq,hwidth,hcols,ho,?_⟩
  rw [hword]
  exact hsource

/-- Two additional genuine rows, with full time and width links. -/
theorem actual_two_eight_six_seventeen_history
    (t L : Nat) (d : Nat → Nat)
    (ht : 2 ≤ t) (hL : 6 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [2,8,6,17,6]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      K = L ∧ nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      wordPrefix (columnSum e K) 5 = [1,4,3,8,13] ∧
      ∃ f H, Canonical (orbit 196 (t-2)) f H ∧
        H+1 = K ∧ nextWidth (columnSum f H) H = K ∧
        (∀ i, i < K → nextColumns (columnSum f H) H i = columnSum e K i) ∧
        DecimalDigits.carry (columnSum f H) H = 1 ∧
        NextGrowingSources (wordPrefix (columnSum f H) 5) := by
  obtain ⟨e,K,he,hKeq,hwidth,hcols,ho,hsource⟩ :=
    actual_two_eight_six_seventeen_previous t L d (by omega) hL hd hp
  obtain ⟨f,H,hf,hHeq,hwidthf,hcolsf,hof,hsourcef⟩ :=
    actual_one_four_three_previous (t-1) K e
      (by omega) (by omega) he hsource
  have ht2 : (t-1)-1 = t-2 := by omega
  exact ⟨e,K,he,hKeq,hwidth,hcols,ho,hsource,
    f,H,by simpa only [ht2] using hf,hHeq,hwidthf,hcolsf,hof,hsourcef⟩

/-- Extend only the b=0 nongrowing branch; retain the original growing branch. -/
theorem actual_nine_thirteen_bzero_history
    (t L : Nat) (d : Nat → Nat)
    (ht : 4 ≤ t) (hL : 6 ≤ L)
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
              NextGrowingSources (wordPrefix (columnSum h N) 5))) := by
  obtain ⟨e,K,he,hwidth,hcols,hcases⟩ :=
    actual_nine_thirteen_fifth_history t L 0 d
      (by omega) hL (by decide) hd (by simpa using hp)
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  rcases hcases with hgrowing |
    ⟨ho,hKeq,hN,f,H,hf,hHeq,hwidthf,hcolsf,hof,hF⟩
  · exact Or.inl hgrowing
  · have hsourcee : wordPrefix (columnSum e K) 5 = [4,16,13,14,14] := by
      simpa [NongrowingSources] using hN
    have hsourcef : wordPrefix (columnSum f H) 5 = [2,8,6,17,6] := by
      simpa [SecondNongrowingSources] using hF
    obtain ⟨g,J,hg,hJeq,hwidthg,hcolsg,hog,hsourceg,
      h,N,hh,hNeq,hwidthh,hcolsh,hoh,hsourceh⟩ :=
      actual_two_eight_six_seventeen_history (t-2) H f
        (by omega) (by omega) hf hsourcef
    have ht3 : (t-2)-1 = t-3 := by omega
    have ht4 : (t-2)-2 = t-4 := by omega
    have hg3 : Canonical (orbit 196 (t-3)) g J := by
      simpa only [ht3] using hg
    have hh4 : Canonical (orbit 196 (t-4)) h N := by
      simpa only [ht4] using hh
    exact Or.inr ⟨ho,hKeq,hsourcee,f,H,hf,hHeq,hwidthf,hcolsf,hof,hsourcef,
      g,J,hg3,hJeq,hwidthg,hcolsg,hog,hsourceg,
      h,N,hh4,hNeq,hwidthh,hcolsh,hoh,hsourceh⟩

#print axioms growing_equal_balance
#print axioms two_eight_six_seventeen_growing_impossible
#print axioms two_eight_six_seventeen_nongrowing_source
#print axioms one_four_three_growing_source
#print axioms actual_two_eight_six_seventeen_previous
#print axioms actual_one_four_three_previous
#print axioms actual_two_eight_six_seventeen_history
#print axioms actual_nine_thirteen_bzero_history

end Actual196BSecondNongrowingRootOneLowNineThirteenBZeroContinuation
