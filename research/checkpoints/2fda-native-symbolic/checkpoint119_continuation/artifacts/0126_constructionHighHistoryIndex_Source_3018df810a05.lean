import P196.Actual196BSecondNongrowingRootOneLowNineThirteenTransport
import P196.Actual196BSecondNongrowingRootOneLowSixthTwelve

/-!
Extend the b=1 branch of the actual [9,13,8+9*b,10,9] history.
The same four predecessors have incoming modes0,0,0,1. The two bounded
ports c and p remain explicit; no whole-prefix exclusion is asserted.
The private structural utilities are exact attributed copies from
LowNineThirteenTransport and LowFiveSixSixTransport.
All source and actual-column statements are symbolic; no inverse
enumeration or proof execution is part of this source package.
-/
namespace Actual196BSecondNongrowingRootOneLowNineThirteenHighHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowReturnObstruction
open Actual196BSecondNongrowingRootOneLowFourStepMode
open Actual196BSecondNongrowingRootOneLowSixthTwelve
open Actual196BSecondNongrowingRootOneLowNineThirteenTransport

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

private theorem image_five
    (q r : Nat → Nat) (K L : Nat) (hL : 5 ≤ L)
    (hcols : ∀ i, i < L → nextColumns q K i = r i) :
    wordPrefix (nextColumns q K) 5 = wordPrefix r 5 := by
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

/-- The final output must be at least9 after the forced lower boundary. -/
theorem two_eight_nine_two_small_growing_impossible
    (w : Nat) (s : List Nat) (hw : w ≤ 8)
    (h : OverflowTail [8,9,2,w] s 11 1 1) : False := by
  obtain ⟨a1,z1,_s1,_hs1,ha1,hz1,hy1,hv1,tail1⟩ := overflow_uncons h
  obtain ⟨r1,hr1,hrev1⟩ := tail1.outer_carry
  obtain ⟨heq1,hlow1⟩ := growing_source_balance 2 6 1 a1 z1 r1
    (by decide) (by decide) (by decide) ha1 hz1 hr1 hy1 hv1 hrev1
  rw [hlow1,heq1] at tail1
  obtain ⟨a2,z2,_s2,_hs2,ha2,hz2,hy2,hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨r2,hr2,hrev2⟩ := tail2.outer_carry
  obtain ⟨heq2,hlow2⟩ := growing_source_balance 6 3 z1 a2 z2 r2
    (by decide) (by decide) hz1 ha2 hz2 hr2 hy2 hv2 hrev2
  rw [hlow2,heq2] at tail2
  obtain ⟨a3,z3,_s3,_hs3,ha3,hz3,hy3,hv3,tail3⟩ := overflow_uncons tail2
  obtain ⟨_hz2one,hz3zero,heq3,hlow3⟩ :=
    growing_minus_one_balance 3 z2 a3 z3
      (by decide) hz2 ha3 hz3 hy3 hv3
  rw [hlow3,heq3,hz3zero] at tail3
  obtain ⟨a4,z4,_s4,_hs4,_ha4,_hz4,hy4,hv4,_tail4⟩ :=
    overflow_uncons tail3
  have hz4zero : z4 = 0 := by
    simp only [SevenColumn.carry] at hy4
    omega
  rw [hz4zero] at hv4
  simp only [SevenColumn.lowDigit] at hv4
  omega

/-- The emitted9 boundary is retained at its exact zero input ports. -/
theorem two_eight_nine_nongrowing_source
    (c : Nat) (hc : c ≤ 1) (s : List Nat)
    (h : NoOverflow [2,8,9,2,4+3*c] s 0 0) :
    s = [1,4,4,11,1+2*c] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 2 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have heq0' : a0 = 1 := by simpa using heq0
  have hport0' : z0 = 0 := by simpa using hport0
  rw [hlow0,hport0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 8 a1 0 0 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have heq1' : a1 = 4 := by simpa using heq1
  have hport1' : z1 = 0 := by simpa using hport1
  rw [hlow1,hport1'] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nine_zero_ports a2 z2 ha2 hz2 hy2 hv2
  rw [hlow2,hport2] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨heq3,hport3,hlow3⟩ := nongrowing_inverse_unique 2 a3 0 1 z3
    (by decide) (by decide) (by decide) ha3 (by decide) hz3 hy3 hv3
  have heq3' : a3 = 11 := by simpa using heq3
  have hport3' : z3 = 0 := by simpa using hport3
  rw [hlow3,hport3'] at tail3
  obtain ⟨a4,z4,_s5,hs4,ha4,hz4,hy4,hv4,tail4⟩ := nongrowing_uncons tail3
  obtain ⟨heq4,_hport4,_hlow4⟩ := nongrowing_inverse_unique (4+3*c) a4 1 0 z4
    (by omega) (by omega) (by omega) ha4 (by decide) hz4 hy4 hv4
  have heq4' : a4 = 1+2*c := by omega
  cases tail4
  rw [hs0,hs1,hs2,hs3,hs4,heq0',heq1',heq2,heq3',heq4']

theorem two_eight_nine_forward_nongrowing
    (c : Nat) (q : Nat → Nat) (K : Nat)
    (hc : c ≤ 1) (ha : Admissible K q) (hK : 5 ≤ K)
    (hp : wordPrefix (nextColumns q K) 5 = [2,8,9,2,4+3*c]) :
    DecimalDigits.carry q K = 0 := by
  by_cases ho : DecimalDigits.carry q K = 0
  · exact ho
  · have hbnd := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K = 1 := by omega
    obtain ⟨_hzero,htail⟩ := growing_five_frame 2 8 9 2 (4+3*c)
      (by decide) (by decide) q K ha hK ho1 hp
    exact False.elim
      (two_eight_nine_two_small_growing_impossible (4+3*c) _ (by omega) htail)

/-- This is the same actual nongrowing predecessor, with all columns retained. -/
theorem actual_two_eight_nine_fifth_predecessor
    (t L c : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hL : 6 ≤ L) (hc : c ≤ 1)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [2,8,9,2,4+3*c]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      wordPrefix (columnSum e K) 5 = [1,4,4,11,1+2*c] := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  change nextWidth q K = L at hwidth
  have hK : 5 ≤ K := by omega
  have hip := (image_five q (columnSum d L) K L (by omega) hcols).trans hp
  have ho := two_eight_nine_forward_nongrowing c q K hc ha hK hip
  have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_five q K _ ha hK ho hip
  exact ⟨e,K,he,hKeq,hwidth,hcols,ho,
    two_eight_nine_nongrowing_source c hc _ hno⟩

/-- The plus-ten boundary fixes two inner coefficients; its last reverse
port forces the final source coefficient above9. -/
theorem one_four_four_eleven_growing_source
    (c : Nat) (hc : c ≤ 1) (s : List Nat)
    (h : OverflowTail [4,4,11,1+2*c] s 10 1 1) :
    ∃ p, p ≤ 1 ∧ s = [3+9*p,1,9,11+2*c] := by
  obtain ⟨a1,z1,_s1,hs1,ha1,hz1,hy1,hv1,tail1⟩ := overflow_uncons h
  obtain ⟨r1,hr1,hrev1⟩ := tail1.outer_carry
  obtain ⟨heq1,hlow1⟩ := growing_source_balance 1 3 1 a1 z1 r1
    (by decide) (by decide) (by decide) ha1 hz1 hr1 hy1 hv1 hrev1
  rw [hlow1,heq1] at tail1
  obtain ⟨a2,z2,_s2,hs2,ha2,hz2,hy2,hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨r2,hr2,hrev2⟩ := tail2.outer_carry
  obtain ⟨heq2,hlow2⟩ := growing_source_balance 3 1 z1 a2 z2 r2
    (by decide) (by decide) hz1 ha2 hz2 hr2 hy2 hv2 hrev2
  rw [hlow2,heq2] at tail2
  obtain ⟨a3,z3,_s3,hs3,ha3,hz3,hy3,hv3,tail3⟩ := overflow_uncons tail2
  obtain ⟨hz2zero,hz3one,heq3,hlow3⟩ :=
    growing_plus_ten_balance 1 z2 a3 z3 hz2 ha3 hz3 hy3 hv3
  rw [hlow3,heq3,hz3one] at tail3
  obtain ⟨a4,z4,_s4,hs4,ha4,hz4,hy4,hv4,tail4⟩ := overflow_uncons tail3
  obtain ⟨r4,hr4,hrev4⟩ := tail4.outer_carry
  have heq4 : a4 = 11+2*c := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy4 hv4 hrev4
    omega
  refine ⟨z1,by omega,?_⟩
  cases tail4
  rw [hs1,hs2,hs3,hs4,heq1,heq2,hz2zero,heq3,heq4]

/-- Head1 forces growth of the genuine preceding row. -/
theorem actual_one_four_four_eleven_predecessor
    (t L c : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hL : 6 ≤ L) (hc : c ≤ 1)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [1,4,4,11,1+2*c]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K+1 = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 1 ∧
      ∃ p, p ≤ 1 ∧ wordPrefix (columnSum e K) 5 = [10,3+9*p,1,9,11+2*c] := by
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
  have hip := (image_five q (columnSum d L) K L (by omega) hcols).trans hp
  obtain ⟨hzero,htail⟩ := growing_five_frame 1 4 4 11 (1+2*c)
    (by decide) (by decide) q K ha hK ho hip
  obtain ⟨p,hp1,hsource⟩ := one_four_four_eleven_growing_source c hc _ htail
  refine ⟨e,K,he,hKeq,hwidth,hcols,ho,p,hp1,?_⟩
  change q 0 :: segment q 1 4 = [10,3+9*p,1,9,11+2*c]
  rw [hzero,hsource]

/-- The b=1 original branch retains four genuine predecessors. The bit c
is chosen from the SAME second row and is used in both later rows. -/
theorem actual_nine_thirteen_seventeen_four_step_history
    (t L : Nat) (d : Nat → Nat)
    (ht : 4 ≤ t) (hL : 6 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [9,13,17,10,9]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      NongrowingSources 1 (wordPrefix (columnSum e K) 5) ∧
      ∃ f H, Canonical (orbit 196 (t-2)) f H ∧ H = K ∧
        nextWidth (columnSum f H) H = K ∧
        (∀ i, i < K → nextColumns (columnSum f H) H i = columnSum e K i) ∧
        DecimalDigits.carry (columnSum f H) H = 0 ∧
        ∃ c, c ≤ 1 ∧ wordPrefix (columnSum f H) 5 = [2,8,9,2,4+3*c] ∧
          ∃ g J, Canonical (orbit 196 (t-3)) g J ∧ J = H ∧
            nextWidth (columnSum g J) J = H ∧
            (∀ i, i < H → nextColumns (columnSum g J) J i = columnSum f H i) ∧
            DecimalDigits.carry (columnSum g J) J = 0 ∧
            wordPrefix (columnSum g J) 5 = [1,4,4,11,1+2*c] ∧
            ∃ h M, Canonical (orbit 196 (t-4)) h M ∧ M+1 = J ∧
              nextWidth (columnSum h M) M = J ∧
              (∀ i, i < J → nextColumns (columnSum h M) M i = columnSum g J i) ∧
              DecimalDigits.carry (columnSum h M) M = 1 ∧
              ∃ p, p ≤ 1 ∧
                wordPrefix (columnSum h M) 5 = [10,3+9*p,1,9,11+2*c] := by
  have hp' : wordPrefix (columnSum d L) 5 = [9,13,8+9*1,10,9] := by
    simpa using hp
  obtain ⟨e,K,he,hwidth,hcols,hhistory⟩ :=
    actual_nine_thirteen_fifth_history t L 1 d
      (by omega) hL (by decide) hd hp'
  rcases hhistory with hG | hN
  · have hbad : (1 : Nat) = 0 := hG.2.1
    omega
  · obtain ⟨heo,hKeq,hE,f,H,hf,hHeq,hfwidth,hfcols,hfo,hF⟩ := hN
    have hchoice : ∃ c, c ≤ 1 ∧
        wordPrefix (columnSum f H) 5 = [2,8,9,2,4+3*c] := by
      rcases hF with ⟨hbad,_⟩ | ⟨_hbone,hF⟩
      · omega
      · rcases hF with hF | hF
        · exact ⟨0,by decide,by simpa using hF⟩
        · exact ⟨1,by decide,by simpa using hF⟩
    obtain ⟨c,hc,hfprefix⟩ := hchoice
    obtain ⟨g,J,hg,hJeq,hgwidth,hgcols,hgo,hgprefix⟩ :=
      actual_two_eight_nine_fifth_predecessor (t-2) H c f
        (by omega) (by omega) hc hf hfprefix
    have hgt : (t-2)-1 = t-3 := by omega
    have hg' : Canonical (orbit 196 (t-3)) g J := by
      simpa only [hgt] using hg
    obtain ⟨h,M,hh,hMeq,hhwidth,hhcols,hho,p,hp1,hhprefix⟩ :=
      actual_one_four_four_eleven_predecessor (t-3) J c g
        (by omega) (by omega) hc hg' hgprefix
    have hht : (t-3)-1 = t-4 := by omega
    have hh' : Canonical (orbit 196 (t-4)) h M := by
      simpa only [hht] using hh
    exact ⟨e,K,he,hKeq,hwidth,hcols,heo,hE,
      f,H,hf,hHeq,hfwidth,hfcols,hfo,c,hc,hfprefix,
      g,J,hg',hJeq,hgwidth,hgcols,hgo,hgprefix,
      h,M,hh',hMeq,hhwidth,hhcols,hho,p,hp1,hhprefix⟩

#print axioms two_eight_nine_two_small_growing_impossible
#print axioms two_eight_nine_nongrowing_source
#print axioms two_eight_nine_forward_nongrowing
#print axioms actual_two_eight_nine_fifth_predecessor
#print axioms one_four_four_eleven_growing_source
#print axioms actual_one_four_four_eleven_predecessor
#print axioms actual_nine_thirteen_seventeen_four_step_history

end Actual196BSecondNongrowingRootOneLowNineThirteenHighHistory
