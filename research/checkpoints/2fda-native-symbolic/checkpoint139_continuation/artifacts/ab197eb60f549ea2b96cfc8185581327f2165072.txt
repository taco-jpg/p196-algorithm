import P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingContinuation

/-!
Extend the SAME oldest actual row in ThirdGrowingContinuation by one predecessor.
Both incoming modes remain.  The nongrowing prefix is explicit; the growing
mode forces the earlier ports a = 0 and b = 1 and retains every terminal
carry exception, including source coefficients 9 and 18.
All later coefficients and both unrelated history alternatives are untouched.
This source is a candidate: independent review and strict compilation are pending.
-/
namespace Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNext

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowNineThirteenTransport
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingFour
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingContinuation

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/- The next five private utilities are exact attributed copies from the
   directly imported ThirdGrowingContinuation, source 7760aea4. -/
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

private theorem nongrowing_four
    (q : Nat → Nat) (K : Nat) (p : List Nat)
    (ha : Admissible K q) (hK : 4 ≤ K)
    (ho : DecimalDigits.carry q K = 0)
    (hp : wordPrefix (nextColumns q K) 4 = p) :
    NoOverflow p (wordPrefix q 4) 0 0 := by
  have h := actual_noOverflow q K 0 4 ha (by omega) ho
  simp only [Nat.sub_zero] at h
  rw [ho] at h
  change NoOverflow (wordPrefix (nextColumns q K) 4) (wordPrefix q 4) 0 0 at h
  rw [hp] at h
  exact h

/-- Necessary final-coefficient alternatives, with the exceptional nines retained. -/
def NextGrowingFourth (v w c p x : Nat) : Prop :=
  (c = 0 ∧ (x = v+w ∨ x = v+w+9) ∧
    (v+w = 0 → x = 9 → p = 1)) ∨
  (c = 1 ∧ v+w ≤ 1 ∧ (x = 9 ∨ x = 18) ∧
    (x = 9 → p = 0) ∧ (v+w = 1 → x = 9))

/-- The growing source retains its new binary port and its terminal coefficient. -/
def NextGrowingSources (v w c : Nat) (s : List Nat) : Prop :=
  ∃ p x, p < 2 ∧ s = [9,17,4+v+9*p,x] ∧ NextGrowingFourth v w c p x

private theorem ten_seven_first_growing_ports (a x z r : Nat)
    (hx : x < 19) (hz : z < 2) (hr : r < 2)
    (hy : SevenColumn.carry 9 z = 1)
    (hout : 7+9*a = lowDigit x 0 + lowDigit 9 z)
    (hreverse : SevenColumn.carry x r = z) :
    a = 0 ∧ x = 17 ∧ z = 1 ∧ SevenColumn.carry x 0 = 1 := by
  have hmod0 := Nat.mod_add_div x 10
  have hmodr := Nat.mod_add_div (x+r) 10
  refine ⟨?_,?_,?_,?_⟩ <;>
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at * <;> omega

private theorem final_growing_boundary (v w c p x z r : Nat)
    (hv : v ≤ 1) (hw : w ≤ 1) (hc : c < 2) (hp : p < 2)
    (hx : x < 19) (hz : z < 2) (hr : r < 2)
    (hy : SevenColumn.carry (4+v+9*p) z = p)
    (hout : 4+2*v+w+9*c = lowDigit x p + lowDigit (4+v+9*p) z)
    (hreverse : SevenColumn.carry x r = z) :
    NextGrowingFourth v w c p x := by
  have hmodp := Nat.mod_add_div (x+p) 10
  have hmodr := Nat.mod_add_div (x+r) 10
  have hv' : v = 0 ∨ v = 1 := by omega
  have hw' : w = 0 ∨ w = 1 := by omega
  have hc' : c = 0 ∨ c = 1 := by omega
  have hp' : p = 0 ∨ p = 1 := by omega
  have hz' : z = 0 ∨ z = 1 := by omega
  have hr' : r = 0 ∨ r = 1 := by omega
  rcases hv' with rfl | rfl <;> rcases hw' with rfl | rfl <;>
    rcases hc' with rfl | rfl <;> rcases hp' with rfl | rfl <;>
    rcases hz' with rfl | rfl <;> rcases hr' with rfl | rfl
  all_goals
    simp only [NextGrowingFourth,SevenColumn.carry,SevenColumn.lowDigit] at *
    omega

/-- Every nongrowing source has the explicit four-column prefix. -/
theorem ten_seven_plus_nongrowing_source
    (a b c v w : Nat)
    (ha : a < 2) (hb : b < 2) (hc : c < 2)
    (hv : v ≤ 1) (hw : w ≤ 1) (s : List Nat)
    (h : NoOverflow [10,7+9*a,3+v+9*b,4+2*v+w+9*c] s 0 0) :
    s = [5,3+5*a,10*(1-a)+(3+v+9*b)/2,
      10*((3+v+9*b)%2)+(3+a+2*v+w+9*c)/2] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 10 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have heq0' : a0 = 5 := by simpa using heq0
  have hport0' : z0 = 0 := by simpa using hport0
  rw [hlow0,hport0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ :=
    nongrowing_inverse_unique (7+9*a) a1 0 0 z1
      (by omega) (by omega) (by omega) ha1 (by decide) hz1 hy1 hv1
  have ha' : a = 0 ∨ a = 1 := by omega
  have heq1' : a1 = 3+5*a := by
    rcases ha' with rfl | rfl <;> simpa using heq1
  have hport1' : z1 = 1-a := by
    rcases ha' with rfl | rfl <;> simpa using hport1
  rw [hlow1,hport1'] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ :=
    nongrowing_inverse_unique (3+v+9*b) a2 0 (1-a) z2
      (by omega) (by omega) (by omega) ha2 (by decide) hz2 hy2 hv2
  have heq2' : a2 = 10*(1-a)+(3+v+9*b)/2 := by
    simpa only [Nat.sub_zero] using heq2
  have hport2' : z2 = (3+v+9*b)%2 := by
    simpa only [Nat.sub_zero] using hport2
  rw [hlow2,hport2'] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨heq3,_hport3,_hlow3⟩ :=
    nongrowing_inverse_unique (4+2*v+w+9*c) a3 (1-a) ((3+v+9*b)%2) z3
      (by omega) (by omega) (by omega) ha3 (by omega) hz3 hy3 hv3
  have hsub : 4+2*v+w+9*c-(1-a) = 3+a+2*v+w+9*c := by omega
  rw [hsub] at heq3
  cases tail3
  rw [hs0,hs1,hs2,hs3,heq0',heq1',heq2',heq3]

/-- Growing emission forces the old ports a = 0 and b = 1. -/
theorem ten_seven_plus_growing_source
    (a b c v w : Nat) (hb : b < 2) (hc : c < 2)
    (hv : v ≤ 1) (hw : w ≤ 1) (s : List Nat)
    (h : OverflowTail [7+9*a,3+v+9*b,4+2*v+w+9*c] s 9 0 1) :
    a = 0 ∧ b = 1 ∧
      ∃ p x, p < 2 ∧ s = [17,4+v+9*p,x] ∧ NextGrowingFourth v w c p x := by
  obtain ⟨a1,z1,_s1,hs1,ha1,hz1,hy1,hv1,tail1⟩ := overflow_uncons h
  obtain ⟨r1,hr1,hrev1⟩ := tail1.outer_carry
  obtain ⟨hAzero,heq1,hport1,hlow1⟩ :=
    ten_seven_first_growing_ports a a1 z1 r1 ha1 hz1 hr1 hy1 hv1 hrev1
  rw [hlow1,heq1,hport1] at tail1
  obtain ⟨a2,z2,_s2,hs2,ha2,hz2,hy2,hv2,tail2⟩ := overflow_uncons tail1
  have hbound := growing_output_bounds 8 1 (3+v+9*b) a2 z2
    (by decide) hz2 hy2 hv2
  have hBone : b = 1 := by omega
  have hv2' : 8+(4+v) = lowDigit a2 1 + lowDigit 17 z2 := by
    rw [hBone] at hv2
    omega
  obtain ⟨r2,hr2,hrev2⟩ := tail2.outer_carry
  obtain ⟨heq2,hlow2⟩ :=
    growing_source_balance 8 (4+v) 1 a2 z2 r2
      (by omega) (by omega) (by decide) ha2 hz2 hr2 hy2 hv2' hrev2
  rw [hlow2,heq2] at tail2
  obtain ⟨a3,z3,_s3,hs3,ha3,hz3,hy3,hv3,tail3⟩ := overflow_uncons tail2
  obtain ⟨r3,hr3,hrev3⟩ := tail3.outer_carry
  have hlast := final_growing_boundary v w c z2 a3 z3 r3
    hv hw hc hz2 ha3 hz3 hr3 hy3 hv3 hrev3
  cases tail3
  refine ⟨hAzero,hBone,z2,a3,hz2,?_,hlast⟩
  rw [hs1,hs2,hs3,heq1,heq2]

/-- The exceptional growing outer coefficient for output ten is nine. -/
theorem ten_seven_plus_growing_forward_source
    (a b c v w : Nat) (hb : b < 2) (hc : c < 2)
    (hv : v ≤ 1) (hw : w ≤ 1) (q : Nat → Nat) (K : Nat)
    (hA : Admissible K q) (hK : 4 ≤ K)
    (ho : DecimalDigits.carry q K = 1)
    (hp : wordPrefix (nextColumns q K) 4 = [10,7+9*a,3+v+9*b,4+2*v+w+9*c]) :
    a = 0 ∧ b = 1 ∧ NextGrowingSources v w c (wordPrefix q 4) := by
  have htail := actual_overflowTail q K 1 3 hA (by decide) (by omega) ho
  have hidx : K-1+1 = K := by omega
  rw [Nat.sub_self,hidx,ho] at htail
  change OverflowTail (segment (nextColumns q K) 1 3) (segment q 1 3)
    (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
  have hhead := congrArg (fun s : List Nat => s.headD 0) hp
  change nextColumns q K 0 = 10 at hhead
  have hemit := folded_emission_overflow q K 0 hA.1 ho
  have houter : 10 = 1 + SevenColumn.lowDigit (q 0) 0 := by
    rw [← hhead]
    simpa only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false,ho,
      DecimalDigits.carry,SevenColumn.lowDigit,Nat.add_comm] using hemit
  have hq0 : q 0 < 19 := by
    have hh := hA.2.2.1 0 hA.1
    omega
  obtain ⟨z,hz,hy⟩ := htail.outer_carry
  obtain ⟨_hv,heq⟩ := overflowFirst_eq hq0 hz hy houter
  have hzero : q 0 = 9 := by
    change 9 = q 0 at heq
    exact heq.symm
  have hrest := congrArg List.tail hp
  change segment (nextColumns q K) 1 3 = [7+9*a,3+v+9*b,4+2*v+w+9*c] at hrest
  rw [hrest,hzero] at htail
  change OverflowTail [7+9*a,3+v+9*b,4+2*v+w+9*c] (segment q 1 3) 9 0 1 at htail
  obtain ⟨hAzero,hBone,p,x,hpbound,hsource,hlast⟩ :=
    ten_seven_plus_growing_source a b c v w hb hc hv hw _ htail
  refine ⟨hAzero,hBone,p,x,hpbound,?_,hlast⟩
  change q 0 :: segment q 1 3 = [9,17,4+v+9*p,x]
  rw [hzero,hsource]

/-- Reflection excludes width four before another actual predecessor is selected. -/
theorem ten_seven_plus_width
    (a b c v w L : Nat) (q : Nat → Nat)
    (hc : c < 2) (hv : v ≤ 1) (hw : w ≤ 1) (hL : 4 ≤ L)
    (hA : Admissible L q)
    (hp : wordPrefix q 4 = [10,7+9*a,3+v+9*b,4+2*v+w+9*c]) :
    5 ≤ L := by
  have h0 := congrArg (fun s : List Nat => s.headD 0) hp
  have h3 := congrArg (fun s : List Nat => s.getD 3 0) hp
  change q 0 = 10 at h0
  change q 3 = 4+2*v+w+9*c at h3
  have hne : L ≠ 4 := by
    intro hfour
    have hsym := hA.2.2.2.1 0 (by omega)
    have hsym' : q 0 = q 3 := by simpa only [hfour] using hsym
    rw [h0,h3] at hsym'
    omega
  omega

/-- A complete actual link, including both incoming modes and every remaining port. -/
def NextPredecessorHistory (a b c v w t L : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
    nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    ((DecimalDigits.carry (columnSum e K) K = 0 ∧ K = L ∧
      wordPrefix (columnSum e K) 4 =
        [5,3+5*a,10*(1-a)+(3+v+9*b)/2,
          10*((3+v+9*b)%2)+(3+a+2*v+w+9*c)/2]) ∨
     (DecimalDigits.carry (columnSum e K) K = 1 ∧ K+1 = L ∧
      a = 0 ∧ b = 1 ∧ NextGrowingSources v w c (wordPrefix (columnSum e K) 4)))

/-- The next predecessor is the SAME canonical row in both mode branches. -/
theorem actual_ten_seven_plus_next_history
    (a b c v w t L : Nat) (d : Nat → Nat)
    (ha : a < 2) (hb : b < 2) (hc : c < 2)
    (hv : v ≤ 1) (hw : w ≤ 1) (ht : 0 < t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [10,7+9*a,3+v+9*b,4+2*v+w+9*c]) :
    NextPredecessorHistory a b c v w t L d := by
  have hLfive := ten_seven_plus_width a b c v w L (columnSum d L)
    hc hv hw hL (canonical_admissible _ _ _ hd) hp
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have hA : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 4 ≤ K := by omega
  have hip := (image_four q K L d hL hcols).trans hp
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  by_cases ho : DecimalDigits.carry q K = 0
  · have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
    have hno := nongrowing_four q K [10,7+9*a,3+v+9*b,4+2*v+w+9*c]
      hA hK ho hip
    exact Or.inl ⟨ho,hKeq,ten_seven_plus_nongrowing_source a b c v w ha hb hc hv hw _ hno⟩
  · have hbound := DecimalDigits.carry_bounded q K hA.2.2.1 K (Nat.le_refl K)
    have hgo : DecimalDigits.carry q K = 1 := by omega
    have hKeq : K+1 = L := by simpa [nextWidth,hgo] using hwidth
    obtain ⟨hAzero,hBone,hsource⟩ :=
      ten_seven_plus_growing_forward_source a b c v w hb hc hv hw q K hA hK hgo hip
    exact Or.inr ⟨hgo,hKeq,hAzero,hBone,hsource⟩

/-- The original history with one additional SAME-witness predecessor link. -/
def ZeroPortThirdGrowingNextHistory (t L : Nat) (d : Nat → Nat) (r z : Nat) : Prop :=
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
                      NextPredecessorHistory a b c v w (t-7) R l) ∨
         (DecimalDigits.carry (columnSum g J) J = 0 ∧ J = H ∧
          wordPrefix (columnSum g J) 5 = [1,5,7,5+r,10+(5+5*r+3*z)/2] ∧
          r = 0 ∧ z = 0))

/-- Extend the existing oldest U witness and retain the unrelated nongrowing arm. -/
theorem refine_third_growing_next_history
    (t L : Nat) (d : Nat → Nat) (r z : Nat)
    (ht : 8 ≤ t) (hL : 6 ≤ L)
    (history : ZeroPortThirdGrowingContinuationHistory t L d r z) :
    ZeroPortThirdGrowingNextHistory t L d r z := by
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
      l,R,hl,hReq,hlwidth,hlcols,hlo,a,b,c,ha,hb,hc,hU⟩ := hG
    have hR : 4 ≤ R := by omega
    have hnext := actual_ten_seven_plus_next_history a b c v w (t-7) R l
      ha hb hc (by omega) (by omega) (by omega) hR hl hU
    exact Or.inl ⟨hgo,hJeq,v,w,k,hv,hw,hk,hGprefix,
      h,N,hh,hNeq,hhwidth,hhcols,hho,hHprefix,hbound,
      i,P,hi,hPeq,hiwidth,hicols,hio,hI,
      j,Q,hj,hQeq,hjwidth,hjcols,hjo,hT,
      l,R,hl,hReq,hlwidth,hlcols,hlo,a,b,c,ha,hb,hc,hU,hnext⟩
  · exact Or.inr hN

/-- Actual zero-port rows acquire the next full link only in the specified arm. -/
theorem actual_zero_ports_third_growing_next_history
    (t L : Nat) (d : Nat → Nat) (r z : Nat)
    (ht : 8 ≤ t) (hL : 6 ≤ L) (hr : r ≤ 1) (hz : z ≤ 1)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [10,3,0,8+9*r,5+9*z]) :
    ZeroPortThirdGrowingNextHistory t L d r z := by
  apply refine_third_growing_next_history t L d r z ht hL
  exact actual_zero_ports_third_growing_continuation_history t L d r z
    (by omega) hL hr hz hd hp

/-- Preserve the first-growing alternative and the complete original four-row prefix. -/
theorem actual_nine_thirteen_bzero_third_growing_next_history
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
                ZeroPortThirdGrowingNextHistory (t-4) N h r z))) := by
  obtain ⟨e,K,he,hwidth,hcols,hchoice⟩ :=
    actual_nine_thirteen_bzero_third_growing_continuation_history t L d
      (by omega) hL hd hp
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  rcases hchoice with hG | hN
  · exact Or.inl hG
  · obtain ⟨heo,hKeq,hE,f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
      g,J,hg,hJeq,hgwidth,hgcols,hgo,hGprefix,
      h,N,hh,hNeq,hhwidth,hhcols,hho,r,z,hr,hz,hV,htail⟩ := hN
    have hrefined := refine_third_growing_next_history (t-4) N h r z
      (by omega) (by omega) htail
    exact Or.inr ⟨heo,hKeq,hE,f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
      g,J,hg,hJeq,hgwidth,hgcols,hgo,hGprefix,
      h,N,hh,hNeq,hhwidth,hhcols,hho,r,z,hr,hz,hV,hrefined⟩

#print axioms ten_seven_plus_nongrowing_source
#print axioms ten_seven_plus_growing_source
#print axioms ten_seven_plus_growing_forward_source
#print axioms ten_seven_plus_width
#print axioms actual_ten_seven_plus_next_history
#print axioms refine_third_growing_next_history
#print axioms actual_zero_ports_third_growing_next_history
#print axioms actual_nine_thirteen_bzero_third_growing_next_history

end Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNext
