import P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingFour
import P196.Actual196BSecondNongrowingRootOneLowFifthZeroBranch

/-!
Extend the surviving third-growing history through two further genuine rows.
The current row [2,17,3*v,D] has a nongrowing predecessor [1,8,10+v,7+3*v+w],
whose own predecessor grows with prefix [10,7+9*a,3+v+9*b,4+2*v+w+9*c].
Every existing canonical witness, full forward relation and unrelated alternative
is retained. Later coefficients are unrestricted. No inverse census is used.
This is an author source candidate; independent review and strict compilation
remain pending.
-/
namespace Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingContinuation

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowFourStepMode
open Actual196BSecondNongrowingRootOneLowFifthZeroBranch
open Actual196BSecondNongrowingRootOneLowNineThirteenTransport
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingFour

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/- The five private constructor/projection utilities below are exact code copies
   from ThirdGrowingFour. Their complete defining bodies and source pins are
   recorded in the accompanying API and attribution table. -/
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

/-- The exceptional target zero is treated directly, without interior uniqueness. -/
private theorem zero_three_nongrowing_ports (v a z : Nat)
    (hv : v ≤ 1) (ha : a < 19) (hz : z < 2)
    (hy : SevenColumn.carry a z = 1)
    (hout : 3*v = lowDigit a 0 + lowDigit a z) :
    a = 10+v ∧ z = v ∧ SevenColumn.carry a 0 = 1 := by
  have hmod0 := Nat.mod_add_div a 10
  have hmodz := Nat.mod_add_div (a+z) 10
  have hv' : v = 0 ∨ v = 1 := by omega
  rcases hv' with rfl | rfl
  all_goals
    refine ⟨?_,?_,?_⟩ <;>
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at * <;> omega

/-- The last target may be eighteen; its scalar equations are handled directly. -/
private theorem two_seventeen_last_nongrowing (r v w a z : Nat)
    (hr : r ≤ 1) (hv : v ≤ 1) (hw : w ≤ 1)
    (hbound : r+w ≤ 1+v)
    (ha : a < 19) (hz : z < 2)
    (hy : SevenColumn.carry a z = v)
    (hout : 10*(1-v)+(12+r+5*w-10*v)/2 =
      lowDigit a 1 + lowDigit a z) :
    a = 7+3*v+w := by
  have hmod1 := Nat.mod_add_div (a+1) 10
  have hmodz := Nat.mod_add_div (a+z) 10
  have hr' : r = 0 ∨ r = 1 := by omega
  have hv' : v = 0 ∨ v = 1 := by omega
  have hw' : w = 0 ∨ w = 1 := by omega
  rcases hr' with rfl | rfl <;>
    rcases hv' with rfl | rfl <;>
    rcases hw' with rfl | rfl
  all_goals
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at *
    omega

/-- Exact nongrowing inversion of the four columns, with zero and eighteen legal. -/
theorem two_seventeen_zero_three_nongrowing_source
    (r v w : Nat) (hr : r ≤ 1) (hv : v ≤ 1) (hw : w ≤ 1)
    (hbound : r+w ≤ 1+v) (s : List Nat)
    (h : NoOverflow [2,17,3*v,10*(1-v)+(12+r+5*w-10*v)/2] s 0 0) :
    s = [1,8,10+v,7+3*v+w] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 2 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have heq0' : a0 = 1 := by simpa using heq0
  have hport0' : z0 = 0 := by simpa using hport0
  rw [hlow0,hport0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 17 a1 0 0 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have heq1' : a1 = 8 := by simpa using heq1
  have hport1' : z1 = 1 := by simpa using hport1
  rw [hlow1,hport1'] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ :=
    zero_three_nongrowing_ports v a2 z2 hv ha2 hz2 hy2 hv2
  rw [hlow2,hport2] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  have heq3 := two_seventeen_last_nongrowing r v w a3 z3
    hr hv hw hbound ha3 hz3 hy3 hv3
  cases tail3
  rw [hs0,hs1,hs2,hs3,heq0',heq1',heq2,heq3]

/-- The large second output forces the SAME actual predecessor to be nongrowing. -/
theorem actual_two_seventeen_zero_three_previous
    (r v w t L : Nat) (d : Nat → Nat)
    (hr : r ≤ 1) (hv : v ≤ 1) (hw : w ≤ 1) (hbound : r+w ≤ 1+v)
    (ht : 1 ≤ t) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 =
      [2,17,3*v,10*(1-v)+(12+r+5*w-10*v)/2]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      wordPrefix (columnSum e K) 4 = [1,8,10+v,7+3*v+w] := by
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
  have h0 := congrArg (fun p : List Nat => p.headD 0) hip
  have h1 := congrArg (fun p : List Nat => p.getD 1 0) hip
  change nextColumns q K 0 = 2 at h0
  change nextColumns q K 1 = 17 at h1
  have ho := forward_large_second_nongrowing q K 2 17 ha (by omega)
    (by decide) (by decide) (by decide) h0 h1
  have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
  have hsource := two_seventeen_zero_three_nongrowing_source r v w hr hv hw hbound _
    (nongrowing_four q K _ ha hK ho hip)
  exact ⟨e,K,he,hKeq,hwidth,hcols,ho,hsource⟩

/-- Three source balances retain all three binary ports and the terminal reverse carry. -/
theorem one_eight_ten_plus_growing_source
    (v w : Nat) (hv : v ≤ 1) (hw : w ≤ 1) (s : List Nat)
    (h : OverflowTail [8,10+v,7+3*v+w] s 10 1 1) :
    ∃ a b c, a < 2 ∧ b < 2 ∧ c < 2 ∧
      s = [7+9*a,3+v+9*b,4+2*v+w+9*c] := by
  obtain ⟨a1,z1,_s1,hs1,ha1,hz1,hy1,hv1,tail1⟩ := overflow_uncons h
  obtain ⟨r1,hr1,hreverse1⟩ := tail1.outer_carry
  obtain ⟨heq1,hlow1⟩ := growing_source_balance 1 7 1 a1 z1 r1
    (by decide) (by decide) (by decide) ha1 hz1 hr1 hy1 hv1 hreverse1
  rw [hlow1,heq1] at tail1
  obtain ⟨a2,z2,_s2,hs2,ha2,hz2,hy2,hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨r2,hr2,hreverse2⟩ := tail2.outer_carry
  have hv2' : 7+(3+v) = lowDigit a2 z1 + lowDigit (7+9*z1) z2 := by omega
  obtain ⟨heq2,hlow2⟩ := growing_source_balance 7 (3+v) z1 a2 z2 r2
    (by omega) (by omega) hz1 ha2 hz2 hr2 hy2 hv2' hreverse2
  rw [hlow2,heq2] at tail2
  obtain ⟨a3,z3,_s3,hs3,ha3,hz3,hy3,hv3,tail3⟩ := overflow_uncons tail2
  obtain ⟨r3,hr3,hreverse3⟩ := tail3.outer_carry
  have hv3' : (3+v)+(4+2*v+w) =
      lowDigit a3 z2 + lowDigit (3+v+9*z2) z3 := by omega
  obtain ⟨heq3,_hlow3⟩ := growing_source_balance (3+v) (4+2*v+w) z2 a3 z3 r3
    (by omega) (by omega) hz2 ha3 hz3 hr3 hy3 hv3' hreverse3
  cases tail3
  refine ⟨z1,z2,z3,hz1,hz2,hz3,?_⟩
  rw [hs1,hs2,hs3,heq1,heq2,heq3]

/-- The SAME growing source has its exact necessary four-column prefix. -/
theorem one_eight_ten_plus_forward_source
    (v w : Nat) (hv : v ≤ 1) (hw : w ≤ 1)
    (q : Nat → Nat) (K : Nat) (ha : Admissible K q) (hK : 4 ≤ K)
    (ho : DecimalDigits.carry q K = 1)
    (hp : wordPrefix (nextColumns q K) 4 = [1,8,10+v,7+3*v+w]) :
    ∃ a b c, a < 2 ∧ b < 2 ∧ c < 2 ∧
      wordPrefix q 4 = [10,7+9*a,3+v+9*b,4+2*v+w+9*c] := by
  have htail := actual_overflowTail q K 1 3 ha (by decide) (by omega) ho
  have hidx : K-1+1 = K := by omega
  rw [Nat.sub_self,hidx,ho] at htail
  change OverflowTail (segment (nextColumns q K) 1 3) (segment q 1 3)
    (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
  have hhead := congrArg (fun p : List Nat => p.headD 0) hp
  change nextColumns q K 0 = 1 at hhead
  have hemit := folded_emission_overflow q K 0 ha.1 ho
  have hemit' : nextColumns q K 0 = 1 + SevenColumn.lowDigit (q 0) 0 := by
    simpa only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false,ho,
      DecimalDigits.carry,SevenColumn.lowDigit,Nat.add_comm] using hemit
  have houter : 1 = 1 + SevenColumn.lowDigit (q 0) 0 := hhead.symm.trans hemit'
  have hq0 : q 0 < 19 := by
    have hh := ha.2.2.1 0 ha.1
    omega
  obtain ⟨z,hz,hy⟩ := htail.outer_carry
  obtain ⟨_hv,heq⟩ := overflowFirst_eq hq0 hz hy houter
  have hzero : q 0 = 10 := by
    change 10 = q 0 at heq
    exact heq.symm
  have hrest := congrArg List.tail hp
  change segment (nextColumns q K) 1 3 = [8,10+v,7+3*v+w] at hrest
  rw [hrest,hzero] at htail
  change OverflowTail [8,10+v,7+3*v+w] (segment q 1 3) 10 1 1 at htail
  obtain ⟨a,b,c,ha',hb',hc',hsource⟩ :=
    one_eight_ten_plus_growing_source v w hv hw _ htail
  refine ⟨a,b,c,ha',hb',hc',?_⟩
  change q 0 :: segment q 1 3 = [10,7+9*a,3+v+9*b,4+2*v+w+9*c]
  rw [hzero,hsource]

/-- Two genuine predecessors, first nongrowing and then growing, with every full link. -/
theorem actual_two_seventeen_zero_three_history
    (r v w t L : Nat) (d : Nat → Nat)
    (hr : r ≤ 1) (hv : v ≤ 1) (hw : w ≤ 1) (hbound : r+w ≤ 1+v)
    (ht : 2 ≤ t) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 =
      [2,17,3*v,10*(1-v)+(12+r+5*w-10*v)/2]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      wordPrefix (columnSum e K) 4 = [1,8,10+v,7+3*v+w] ∧
      ∃ f H, Canonical (orbit 196 (t-2)) f H ∧ H+1 = K ∧
        nextWidth (columnSum f H) H = K ∧
        (∀ i, i < K → nextColumns (columnSum f H) H i = columnSum e K i) ∧
        DecimalDigits.carry (columnSum f H) H = 1 ∧
        ∃ a b c, a < 2 ∧ b < 2 ∧ c < 2 ∧
          wordPrefix (columnSum f H) 4 = [10,7+9*a,3+v+9*b,4+2*v+w+9*c] := by
  obtain ⟨e,K,he,hKeq,hwidth,hcols,ho,hsource⟩ :=
    actual_two_seventeen_zero_three_previous r v w t L d
      hr hv hw hbound (by omega) hL hd hp
  have hhead := congrArg (fun p : List Nat => p.headD 0) hsource
  change columnSum e K 0 = 1 at hhead
  obtain ⟨f,H,hf,hfwidth,hfcols,hfo⟩ :=
    actual_head_one_growing_predecessor (t-1) K e
      (by omega) (by omega) he hhead
  have hHeq : H+1 = K := by simpa [nextWidth,hfo] using hfwidth
  have hH : 4 ≤ H := by omega
  have hip := (image_four (columnSum f H) H K e (by omega) hfcols).trans hsource
  obtain ⟨a,b,c,ha,hb,hc,hprefix⟩ :=
    one_eight_ten_plus_forward_source v w hv hw (columnSum f H) H
      (canonical_admissible _ _ _ hf) hH hfo hip
  have hftime : (t-1)-1 = t-2 := by omega
  exact ⟨e,K,he,hKeq,hwidth,hcols,ho,hsource,
    f,H,by simpa only [hftime] using hf,hHeq,hfwidth,hfcols,hfo,
    a,b,c,ha,hb,hc,hprefix⟩

/-- Extend only the existing third-growing arm by its same nongrowing and growing rows. -/
def ZeroPortThirdGrowingContinuationHistory (t L : Nat) (d : Nat → Nat) (r z : Nat) : Prop :=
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
                        [10,7+9*a,3+v+9*b,4+2*v+w+9*c]) ∨
         (DecimalDigits.carry (columnSum g J) J = 0 ∧ J = H ∧
          wordPrefix (columnSum g J) 5 = [1,5,7,5+r,10+(5+5*r+3*z)/2] ∧
          r = 0 ∧ z = 0))

/-- Refine the existing W witness rather than select a replacement actual row. -/
theorem refine_third_growing_continuation_history
    (t L : Nat) (d : Nat → Nat) (r z : Nat)
    (ht : 7 ≤ t) (hL : 6 ≤ L) (hr : r ≤ 1)
    (history : ZeroPortSecondNongrowingHistory t L d r z) :
    ZeroPortThirdGrowingContinuationHistory t L d r z := by
  obtain ⟨e,K,he,hKeq,hewidth,hecols,heo,hE,
    f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
    g,J,hg,hgwidth,hgcols,hchoice⟩ := history
  refine ⟨e,K,he,hKeq,hewidth,hecols,heo,hE,
    f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,g,J,hg,hgwidth,hgcols,?_⟩
  rcases hchoice with hG | hN
  · obtain ⟨hgo,hJeq,v,w,k,hv,hw,hk,hGprefix,
      h,N,hh,hNeq,hhwidth,hhcols,hho,hHprefix,hbound,
      i,P,hi,hPeq,hiwidth,hicols,hio,hI⟩ := hG
    have hP : 5 ≤ P := by omega
    obtain ⟨j,Q,hj,hQeq,hjwidth,hjcols,hjo,hT,
      l,R,hl,hReq,hlwidth,hlcols,hlo,a,b,c,ha,hb,hc,hU⟩ :=
      actual_two_seventeen_zero_three_history r v w (t-5) P i
        hr (by omega) (by omega) hbound (by omega) hP hi hI
    have hjtime : (t-5)-1 = t-6 := by omega
    have hltime : (t-5)-2 = t-7 := by omega
    rw [hjtime] at hj
    rw [hltime] at hl
    exact Or.inl ⟨hgo,hJeq,v,w,k,hv,hw,hk,hGprefix,
      h,N,hh,hNeq,hhwidth,hhcols,hho,hHprefix,hbound,
      i,P,hi,hPeq,hiwidth,hicols,hio,hI,
      j,Q,hj,hQeq,hjwidth,hjcols,hjo,hT,
      l,R,hl,hReq,hlwidth,hlcols,hlo,a,b,c,ha,hb,hc,hU⟩
  · exact Or.inr hN

/-- Actual zero-port rows retain every alternative and acquire two further full links. -/
theorem actual_zero_ports_third_growing_continuation_history
    (t L : Nat) (d : Nat → Nat) (r z : Nat)
    (ht : 7 ≤ t) (hL : 6 ≤ L) (hr : r ≤ 1) (hz : z ≤ 1)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [10,3,0,8+9*r,5+9*z]) :
    ZeroPortThirdGrowingContinuationHistory t L d r z := by
  apply refine_third_growing_continuation_history t L d r z ht hL hr
  exact actual_zero_ports_second_nongrowing_history t L d r z
    (by omega) hL hr hz hd hp

/-- The original bzero family preserves its first-growing alternative and all four initial rows. -/
theorem actual_nine_thirteen_bzero_third_growing_continuation_history
    (t L : Nat) (d : Nat → Nat)
    (ht : 11 ≤ t) (hL : 7 ≤ L)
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
                ZeroPortThirdGrowingContinuationHistory (t-4) N h r z))) := by
  obtain ⟨e,K,he,hwidth,hcols,hchoice⟩ :=
    actual_nine_thirteen_bzero_second_nongrowing_history t L d (by omega) hL hd hp
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  rcases hchoice with hG | hN
  · exact Or.inl hG
  · obtain ⟨heo,hKeq,hE,f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
      g,J,hg,hJeq,hgwidth,hgcols,hgo,hGprefix,
      h,N,hh,hNeq,hhwidth,hhcols,hho,r,z,hr,hz,hV,htail⟩ := hN
    have hrefined := refine_third_growing_continuation_history (t-4) N h r z
      (by omega) (by omega) hr htail
    exact Or.inr ⟨heo,hKeq,hE,f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
      g,J,hg,hJeq,hgwidth,hgcols,hgo,hGprefix,
      h,N,hh,hNeq,hhwidth,hhcols,hho,r,z,hr,hz,hV,hrefined⟩

#print axioms two_seventeen_zero_three_nongrowing_source
#print axioms actual_two_seventeen_zero_three_previous
#print axioms one_eight_ten_plus_growing_source
#print axioms one_eight_ten_plus_forward_source
#print axioms actual_two_seventeen_zero_three_history
#print axioms refine_third_growing_continuation_history
#print axioms actual_zero_ports_third_growing_continuation_history
#print axioms actual_nine_thirteen_bzero_third_growing_continuation_history

end Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingContinuation
