import P196.Actual196TwoFourteenPZeroAOneObstruction

/-!
The SAME p=0,a=1 predecessor must grow. The original actual history and all
four reverse ports are retained. The terminal bound implies b=1 -> c=0.
Neither the surviving growing family nor decimal196 is excluded here.
-/
namespace Actual196TwoFourteenPZeroAOne

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196FourteenSourceEighteenZeroReturn
open Actual196FourteenSourceNineReturnSlice
  (first_three_of_four growing_actual_interior_balance growing_actual_equal_balance)
open Actual196TwoFourteenOuterDescent Actual196TwoFourteenPZeroPrehistory

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem six_eight_aone_width
    (K z r b c : Nat) (q : Nat → Nat) (hK : 5 ≤ K)
    (hz : z < 2) (hr : r < 2) (hb : b < 2) (hc : c < 2)
    (ha : Admissible K q)
    (hp : wordPrefix q 4 =
      [6,8,2+z+4*b,10*b+(2+3*z+2*r+9*c)/2]) : 6 ≤ K := by
  by_cases hw : 6 ≤ K
  · exact hw
  · have hK5 : K = 5 := by omega
    have h1 := congrArg (fun s : List Nat => s.getD 1 0) hp
    have h2 := congrArg (fun s : List Nat => s.getD 2 0) hp
    have h3 := congrArg (fun s : List Nat => s.getD 3 0) hp
    change q 1 = 8 at h1
    change q 2 = 2+z+4*b at h2
    change q 3 = 10*b+(2+3*z+2*r+9*c)/2 at h3
    have hs := ha.2.2.2.1 1 (by omega)
    have hi : K-1-1 = 3 := by omega
    rw [hi,h1,h3] at hs
    have heven := ha.2.2.2.2 2 (by omega) (by omega)
    rw [h2] at heven
    have hz0 : z = 0 := by omega
    have hbcase : b = 0 ∨ b = 1 := by omega
    rcases hbcase with rfl | rfl <;> omega

theorem six_eight_small_nongrowing_source
    (z b u : Nat) (hz : z < 2) (hb : b < 2) (s : List Nat)
    (h : NoOverflow [6,8,2+z+4*b,u] s 0 0) :
    ∃ w, s = [3,4,1+2*b,w] := by
  obtain ⟨A,B,C,D,p,q,j,n,hs,hA,hB,hC,_hD,hp,hq,hj,_hn,
    hy0,hv0,hy1,hv1,hy2,hv2,_hy3,_hv3⟩ :=
    nongrowing_four_view 6 8 (2+z+4*b) u s h
  have hf : A = 3 ∧ B = 4 ∧ p = 0 ∧ q = 0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy0 hv0 hy1 hv1
    omega
  rcases hf with ⟨rfl,rfl,rfl,rfl⟩
  change 2+z+4*b = lowDigit C 0 + lowDigit C j at hv2
  obtain ⟨heq,_hport,_hlow⟩ := nongrowing_inverse_unique (2+z+4*b) C 0 0 j
    (by omega) (by omega) (by omega) hC (by decide) hj hy2 hv2
  have hCform : C = 1+2*b := by omega
  exact ⟨D,by simpa only [hCform] using hs⟩

theorem actual_six_eight_small_growing_predecessor
    (t L z b u : Nat) (d : Nat → Nat) (hL : 6 ≤ L)
    (hz : z < 2) (hb : b < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [6,8,2+z+4*b,u]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 1 ∧ K+1 = L := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,hcols⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hw
  have hmax : nextWidth q K ≤ K+1 := by unfold nextWidth; split <;> omega
  have hip := (image_four q K L d (by omega) hcols).trans hp
  have ho : DecimalDigits.carry q K = 1 := by
    by_cases hzero : DecimalDigits.carry q K = 0
    · have hKL : K = L := by simpa [nextWidth,hzero] using hw
      have hno := nongrowing_prefix q K 4 [6,8,2+z+4*b,u] ha
        (by omega) hzero hip
      obtain ⟨w,hs⟩ := six_eight_small_nongrowing_source z b u hz hb _ hno
      have hs3 := first_three_of_four q 3 4 (1+2*b) w hs
      exact False.elim (actual_three_four_one_three_impossible (t-1) K b e
        (by omega) hb he hs3)
    · have hbit := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
      omega
  have hKL : K+1 = L := by simpa [nextWidth,ho] using hw
  exact ⟨e,K,he,hw,hcols,ho,hKL⟩

theorem actual_growing_output_bound
    (q : Nat → Nat) (K i A p v : Nat)
    (ha : Admissible K q) (hi : 0 < i) (hKi : i < K)
    (ho : DecimalDigits.carry q K = 1) (hp : p < 2)
    (hprev : q (i-1) = A+9*p)
    (hlow : DecimalDigits.carry q i = p)
    (hupper : DecimalDigits.carry q (K-i+1) = p)
    (hout : nextColumns q K i = v) : A ≤ v+1 ∧ v ≤ A+10 := by
  have hi0 : i-1+1 = i := by omega
  have hi1 : K-1-(i-1) = K-i := by omega
  have hi2 : K-(i-1) = K-i+1 := by omega
  have hdelay := folded_delay_update q K (i-1) (by omega) ha.2.2.2.1
  rw [hi0,hi1,hprev] at hdelay
  have hemit := folded_emission_overflow q K i hKi ho
  rw [hout,hlow,hdelay] at hemit
  change v = SevenColumn.lowDigit (q i) p +
    SevenColumn.lowDigit (A+9*p) (DecimalDigits.carry q (K-i)) at hemit
  have hprevious := (folded_carry_transition q K (i-1)
    (by omega) ha.2.2.2.1).2
  rw [hi1,hi2,hprev,hupper] at hprevious
  have hy : SevenColumn.carry (A+9*p) (DecimalDigits.carry q (K-i)) = p :=
    hprevious.symm
  have hz := DecimalDigits.carry_bounded q K ha.2.2.1 (K-i) (by omega)
  exact growing_output_bounds A p v (q i) (DecimalDigits.carry q (K-i))
    hp (by omega) hy hemit

def AOneGrowingPorts (q : Nat → Nat) (K z r b c p j k n : Nat) : Prop :=
  p < 2 ∧ j < 2 ∧ k < 2 ∧ n < 2 ∧
  DecimalDigits.carry q K = 1 ∧
  DecimalDigits.carry q 1 = 1 ∧
  DecimalDigits.carry q 2 = p ∧
  DecimalDigits.carry q 3 = j ∧
  DecimalDigits.carry q 4 = k ∧
  DecimalDigits.carry q (K-1) = p ∧
  DecimalDigits.carry q (K-2) = j ∧
  DecimalDigits.carry q (K-3) = k ∧
  DecimalDigits.carry q (K-4) = n ∧
  wordPrefix q 4 =
    [15,2+9*p,z+4*b+9*j,
      (10*b+(2+3*z+2*r+9*c)/2-(z+4*b))+9*k] ∧
  (b = 1 → c = 0) ∧ (z = 0 → b = 0 → j ≤ p)


theorem six_eight_aone_growing_ports
    (K z r b c : Nat) (q : Nat → Nat) (hK : 5 ≤ K)
    (hz : z < 2) (hr : r < 2) (hb : b < 2) (hc : c < 2)
    (ha : Admissible K q) (ho : DecimalDigits.carry q K = 1)
    (hp : wordPrefix (nextColumns q K) 4 =
      [6,8,2+z+4*b,10*b+(2+3*z+2*r+9*c)/2]) :
    ∃ p j k n, AOneGrowingPorts q K z r b c p j k n := by
  let p := DecimalDigits.carry q (K-1)
  let j := DecimalDigits.carry q (K-2)
  let k := DecimalDigits.carry q (K-3)
  let n := DecimalDigits.carry q (K-4)
  have hpbit : p < 2 := by
    have hbound := DecimalDigits.carry_bounded q K ha.2.2.1 (K-1) (by omega)
    dsimp [p]
    omega
  have hjbit : j < 2 := by
    have hbound := DecimalDigits.carry_bounded q K ha.2.2.1 (K-2) (by omega)
    dsimp [j]
    omega
  have hkbit : k < 2 := by
    have hbound := DecimalDigits.carry_bounded q K ha.2.2.1 (K-3) (by omega)
    dsimp [k]
    omega
  have hnbit : n < 2 := by
    have hbound := DecimalDigits.carry_bounded q K ha.2.2.1 (K-4) (by omega)
    dsimp [n]
    omega
  obtain ⟨hfirst,_htail⟩ := growing_four_frame 6 8 (2+z+4*b)
    (10*b+(2+3*z+2*r+9*c)/2) (by decide) (by decide) q K ha
    (by omega) ho hp
  have hq0 : q 0 = 15 := by simpa using hfirst
  have hc1 : DecimalDigits.carry q 1 = 1 := by
    change (q 0+0)/10 = 1
    rw [hq0]
  have hout1 := congrArg (fun s : List Nat => s.getD 1 0) hp
  have hout2 := congrArg (fun s : List Nat => s.getD 2 0) hp
  have hout3 := congrArg (fun s : List Nat => s.getD 3 0) hp
  change nextColumns q K 1 = 8 at hout1
  change nextColumns q K 2 = 2+z+4*b at hout2
  change nextColumns q K 3 = 10*b+(2+3*z+2*r+9*c)/2 at hout3
  have hupper1 : DecimalDigits.carry q (K-1+1) = 1 := by
    rw [show K-1+1 = K by omega]
    exact ho
  obtain ⟨hq1,hc2⟩ := growing_actual_interior_balance q K 1 6 2 1
    ha (by decide) (by omega) ho (by decide) (by decide) (by decide)
    hq0 hc1 hupper1 hout1
  change q 1 = 2+9*p at hq1
  change DecimalDigits.carry q 2 = p at hc2
  have hupper2 : DecimalDigits.carry q (K-2+1) = p := by
    rw [show K-2+1 = K-1 by omega]
  have hstep2 : q 2 = z+4*b+9*j ∧ DecimalDigits.carry q 3 = j ∧
      (z = 0 → b = 0 → j ≤ p) := by
    by_cases hzero : z+4*b = 0
    · have hemit : nextColumns q K 2 = 2 := by omega
      obtain ⟨hsource,hcarry,horder⟩ := growing_actual_equal_balance q K 2 2 p
        ha (by decide) (by omega) ho hpbit hq1 hc2 hupper2 hemit
      refine ⟨?_,hcarry,?_⟩
      · rw [hzero]
        simpa using hsource
      · intro _hz0 _hb0
        exact horder
    · have hB : 1 ≤ z+4*b := by omega
      have hB8 : z+4*b ≤ 8 := by omega
      have hemit : nextColumns q K 2 = 2+(z+4*b) := by omega
      obtain ⟨hsource,hcarry⟩ := growing_actual_interior_balance q K 2 2
        (z+4*b) p ha (by decide) (by omega) ho hB hB8 hpbit hq1 hc2
        hupper2 hemit
      refine ⟨hsource,hcarry,?_⟩
      intro hz0 hb0
      omega
  obtain ⟨hq2,hc3,horder⟩ := hstep2
  have hupper3 : DecimalDigits.carry q (K-3+1) = j := by
    rw [show K-3+1 = K-2 by omega]
  obtain ⟨_hlower,hupper⟩ := actual_growing_output_bound q K 3 (z+4*b) j
    (10*b+(2+3*z+2*r+9*c)/2) ha (by decide) (by omega) ho hjbit
    hq2 hc3 hupper3 hout3
  have hbc : b = 1 → c = 0 := by
    intro hb1
    omega
  have hdiff1 : 1 ≤ 10*b+(2+3*z+2*r+9*c)/2-(z+4*b) := by
    omega
  have hdiff8 : 10*b+(2+3*z+2*r+9*c)/2-(z+4*b) ≤ 8 := by
    have hbcase : b = 0 ∨ b = 1 := by omega
    rcases hbcase with hb0 | hb1
    · omega
    · have hc0 := hbc hb1
      omega
  have hemit3 : nextColumns q K 3 = (z+4*b)+
      (10*b+(2+3*z+2*r+9*c)/2-(z+4*b)) := by omega
  obtain ⟨hq3,hc4⟩ := growing_actual_interior_balance q K 3 (z+4*b)
    (10*b+(2+3*z+2*r+9*c)/2-(z+4*b)) j ha (by decide) (by omega) ho
    hdiff1 hdiff8 hjbit hq2 hc3 hupper3 hemit3
  change q 3 = (10*b+(2+3*z+2*r+9*c)/2-(z+4*b))+9*k at hq3
  change DecimalDigits.carry q 4 = k at hc4
  refine ⟨p,j,k,n,hpbit,hjbit,hkbit,hnbit,ho,hc1,hc2,hc3,hc4,
    rfl,rfl,rfl,rfl,?_,hbc,horder⟩
  rw [prefix_four,hq0,hq1,hq2,hq3]


def AOneGrowingPrevious (t L z r b c : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K+1 = L ∧ 5 ≤ K ∧
    nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    ∃ p j k n, AOneGrowingPorts (columnSum e K) K z r b c p j k n

theorem actual_six_eight_aone_growing_history
    (t L z r b c : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hz : z < 2) (hr : r < 2) (hb : b < 2) (hc : c < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 =
      [6,8,2+z+4*b,10*b+(2+3*z+2*r+9*c)/2]) :
    AOneGrowingPrevious t L z r b c d := by
  have hL6 := six_eight_aone_width L z r b c (columnSum d L) hL hz hr hb hc
    (canonical_admissible _ _ _ hd) hp
  obtain ⟨e,K,he,hw,hcols,ho,hKL⟩ :=
    actual_six_eight_small_growing_predecessor t L z b
      (10*b+(2+3*z+2*r+9*c)/2) d hL6 hz hb hd hp
  have hK : 5 ≤ K := by omega
  have hip := (image_four (columnSum e K) K L d (by omega) hcols).trans hp
  obtain ⟨p,j,k,n,hports⟩ := six_eight_aone_growing_ports K z r b c
    (columnSum e K) hK hz hr hb hc (canonical_admissible _ _ _ he) ho hip
  exact ⟨e,K,he,hKL,hK,hw,hcols,p,j,k,n,hports⟩

theorem pzero_aone_two_predecessors
    (t L J7 z r b c n7 : Nat) (e7 : Nat → Nat)
    (history : PZeroActualSource t L J7 z r 1 b c n7 e7) :
    PZeroActualSource t L J7 z r 1 b c n7 e7 ∧
      ∃ e K,
        SameNongrowingFourStep (t-7) J7 e7 e K
          [12,16,4+2*z+9*b,2+3*z+2*r+9*c]
          [6,8,2+z+4*b,10*b+(2+3*z+2*r+9*c)/2] ∧
        AOneGrowingPrevious ((t-7)-1) K z r b c e := by
  have keep := history
  obtain ⟨_keep,previous⟩ :=
    pzero_actual_source_refined t L J7 z r 1 b c n7 e7 history
  obtain ⟨_he7,_hJL,hJ,hz,hr,hports,_hcarry,hprefix⟩ := history
  obtain ⟨e,K,he,hKL,hw,hcols,ho,hno,hsource⟩ := previous
  have hprefix' : wordPrefix (columnSum e7 J7) 4 =
      [12,16,4+2*z+9*b,2+3*z+2*r+9*c] := by
    simpa using hprefix
  have hsource' : wordPrefix (columnSum e K) 4 =
      [6,8,2+z+4*b,10*b+(2+3*z+2*r+9*c)/2] := by
    simpa using hsource
  have hno' : NoOverflow [12,16,4+2*z+9*b,2+3*z+2*r+9*c]
      (wordPrefix (columnSum e K) 4) 0 0 := by
    simpa using hno
  refine ⟨keep,e,K,⟨he,hKL,hw,hcols,ho,hprefix',hsource',hno'⟩,?_⟩
  exact actual_six_eight_aone_growing_history ((t-7)-1) K z r b c e
    (by omega) hz hr hports.2.1 hports.2.2.1 he hsource'


theorem pzero_aone_smaller_width_endpoint
    (t L J7 z r b c n7 : Nat) (e7 : Nat → Nat)
    (history : PZeroActualSource t L J7 z r 1 b c n7 e7) :
    PZeroActualSource t L J7 z r 1 b c n7 e7 ∧
      ∃ e K f Q p j k n,
        SameNongrowingFourStep (t-7) J7 e7 e K
          [12,16,4+2*z+9*b,2+3*z+2*r+9*c]
          [6,8,2+z+4*b,10*b+(2+3*z+2*r+9*c)/2] ∧
        Canonical (orbit 196 (t-9)) f Q ∧
        Q+1 = K ∧ 5 ≤ Q ∧ Q+4 = L ∧ t-9 < t ∧ Q < L ∧
        nextWidth (columnSum f Q) Q = K ∧
        (∀ i, i < K → nextColumns (columnSum f Q) Q i = columnSum e K i) ∧
        AOneGrowingPorts (columnSum f Q) Q z r b c p j k n := by
  obtain ⟨keep,e,K,hng,hg⟩ :=
    pzero_aone_two_predecessors t L J7 z r b c n7 e7 history
  obtain ⟨f,Q,hf,hQK,hQ,hw,hcols,p,j,k,n,hports⟩ := hg
  have hKL : K = J7 := hng.2.1
  have hJL : J7+3 = L := keep.2.1
  have hJ : 5 ≤ J7 := keep.2.2.1
  have htpos := actual_width_four_positive (t-7) J7 e7 (by omega) keep.1
  have htime : ((t-7)-1)-1 = t-9 := by omega
  rw [htime] at hf
  exact ⟨keep,e,K,f,Q,p,j,k,n,hng,hf,hQK,hQ,by omega,by omega,
    by omega,hw,hcols,hports⟩

#print axioms six_eight_aone_width
#print axioms six_eight_small_nongrowing_source
#print axioms actual_six_eight_small_growing_predecessor
#print axioms actual_growing_output_bound
#print axioms six_eight_aone_growing_ports
#print axioms actual_six_eight_aone_growing_history
#print axioms pzero_aone_two_predecessors
#print axioms pzero_aone_smaller_width_endpoint

end Actual196TwoFourteenPZeroAOne

