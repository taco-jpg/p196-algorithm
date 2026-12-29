import P196.Actual196BSecondNongrowingRootOneLowFourStepMode

/-!
Continue only the R25 p=1,z=1 source family. The actual row
[12,18,18,2+2*r+9*c] has a same-width nongrowing predecessor
[6,9,9,1+r+4*c], with every lower and reverse carry retained.
Six private utilities are exact attributed structural copies from R26.
The head-bound utility is copied with private visibility from its existing source.
This module imports only an already accepted dependency; the R25 attachment
is external context and is not assumed as an axiom. Strict execution is pending.
-/
namespace Actual196FourteenSourceEighteenBranch

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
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

private theorem nongrowing_eighteen_source
    (a x y z : Nat) (_ha : a < 19) (hx : x < 2) (hz : z < 2)
    (hy : SevenColumn.carry a z = y)
    (hv : 18 = lowDigit a x + lowDigit a z) :
    a = 10*y+(18-x)/2 ∧ z = (18-x)%2 ∧ SevenColumn.carry a x = y := by
  have hx' : x = 0 ∨ x = 1 := by omega
  have hz' : z = 0 ∨ z = 1 := by omega
  rcases hx' with rfl | rfl <;> rcases hz' with rfl | rfl <;>
    refine ⟨?_,?_,?_⟩ <;>
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at * <;> omega

private theorem actual_width_five_three
    (t L : Nat) (d : Nat → Nat)
    (hL : 5 ≤ L) (hd : Canonical (orbit 196 t) d L) : 3 ≤ t := by
  obtain ⟨e,W,he,_hl,hu⟩ := DecimalWidthGrowth.numeric196_width_bounds t
  have hW : L = W :=
    (DecimalQuantitativeMass.decimalLength_of_canonical _ _ _ hd).symm.trans
      (DecimalQuantitativeMass.decimalLength_of_canonical _ _ _ he)
  rw [← hW] at hu
  omega

private theorem forward_head_gt_ten_nongrowing
    (q : Nat → Nat) (K : Nat) (ha : Admissible K q)
    (hhead : 10 < nextColumns q K 0) :
    DecimalDigits.carry q K = 0 := by
  by_cases ho : DecimalDigits.carry q K = 0
  · exact ho
  · have hc := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K = 1 := by omega
    have hemit := folded_emission_overflow q K 0 ha.1 ho1
    have houter : nextColumns q K 0 = 1 + SevenColumn.lowDigit (q 0) 0 := by
      simpa only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false,ho1,
        DecimalDigits.carry,SevenColumn.lowDigit,Nat.add_comm] using hemit
    simp only [SevenColumn.lowDigit] at houter
    omega

/-- The double-eighteen nongrowing source is exact, including its fourth column. -/
theorem twelve_eighteen_eighteen_nongrowing_source
    (r c : Nat) (hr : r < 2) (hc : c < 2) (s : List Nat)
    (h : NoOverflow [12,18,18,2+2*r+9*c] s 0 0) :
    s = [6,9,9,1+r+4*c] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 12 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 6 := by simpa using heq0
  have hz0' : z0 = 0 := by simpa using hport0
  rw [hlow0,hz0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_eighteen_source
    a1 0 0 z1 ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 9 := by simpa using heq1
  have hz1' : z1 = 0 := by simpa using hport1
  rw [hlow1,hz1'] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_eighteen_source
    a2 0 0 z2 ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 9 := by simpa using heq2
  have hz2' : z2 = 0 := by simpa using hport2
  rw [hlow2,hz2'] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨heq3,_hport3,_hlow3⟩ := nongrowing_inverse_unique
    (2+2*r+9*c) a3 0 0 z3 (by omega) (by omega) (by omega)
    ha3 (by decide) hz3 hy3 hv3
  have h3 : a3 = 1+r+4*c := by
    simp only [Nat.mul_zero,Nat.zero_add,Nat.sub_zero] at heq3
    omega
  cases tail3
  rw [hs0,hs1,hs2,hs3,h0,h1,h2,h3]

/-- All reverse ports belong to the same source q. -/
def EighteenBranchNongrowingPorts (q : Nat → Nat) (K r c : Nat) : Prop :=
  r < 2 ∧ c < 2 ∧ DecimalDigits.carry q K = 0 ∧
    DecimalDigits.carry q 1 = 0 ∧ DecimalDigits.carry q 2 = 0 ∧
    DecimalDigits.carry q 3 = 0 ∧ DecimalDigits.carry q 4 = 0 ∧
    DecimalDigits.carry q (K-1) = 0 ∧
    DecimalDigits.carry q (K-2) = 0 ∧
    DecimalDigits.carry q (K-3) = 0 ∧
    DecimalDigits.carry q (K-4) = c ∧
    wordPrefix q 4 = [6,9,9,1+r+4*c]

theorem twelve_eighteen_eighteen_nongrowing_ports
    (q : Nat → Nat) (K r c : Nat)
    (ha : Admissible K q) (hK : 4 ≤ K) (hr : r < 2) (hc : c < 2)
    (ho : DecimalDigits.carry q K = 0)
    (hp : wordPrefix (nextColumns q K) 4 = [12,18,18,2+2*r+9*c]) :
    EighteenBranchNongrowingPorts q K r c := by
  have hno := nongrowing_prefix q K 4 [12,18,18,2+2*r+9*c] ha hK ho hp
  have hsource := twelve_eighteen_eighteen_nongrowing_source r c hr hc _ hno
  have hq0 := congrArg (fun w : List Nat => w.getD 0 0) hsource
  have hq1 := congrArg (fun w : List Nat => w.getD 1 0) hsource
  have hq2 := congrArg (fun w : List Nat => w.getD 2 0) hsource
  have hq3 := congrArg (fun w : List Nat => w.getD 3 0) hsource
  change q 0 = 6 at hq0
  change q 1 = 9 at hq1
  change q 2 = 9 at hq2
  change q 3 = 1+r+4*c at hq3
  have hcl1 : DecimalDigits.carry q 1 = 0 := by
    change (q 0+0)/10 = 0
    rw [hq0]
  have hcl2 : DecimalDigits.carry q 2 = 0 := by
    change (q 1+DecimalDigits.carry q 1)/10 = 0
    rw [hq1,hcl1]
  have hcl3 : DecimalDigits.carry q 3 = 0 := by
    change (q 2+DecimalDigits.carry q 2)/10 = 0
    rw [hq2,hcl2]
  have hcl4 : DecimalDigits.carry q 4 = 0 := by
    change (q 3+DecimalDigits.carry q 3)/10 = 0
    rw [hq3,hcl3]
    omega
  have hb0 := DecimalDigits.carry_bounded q K ha.2.2.1 (K-1) (by omega)
  have hb1 := DecimalDigits.carry_bounded q K ha.2.2.1 (K-2) (by omega)
  have hb2 := DecimalDigits.carry_bounded q K ha.2.2.1 (K-3) (by omega)
  have hb3 := DecimalDigits.carry_bounded q K ha.2.2.1 (K-4) (by omega)
  have hp0 := congrArg (fun w : List Nat => w.getD 0 0) hp
  have hp1 := congrArg (fun w : List Nat => w.getD 1 0) hp
  have hp2 := congrArg (fun w : List Nat => w.getD 2 0) hp
  have hp3 := congrArg (fun w : List Nat => w.getD 3 0) hp
  change nextColumns q K 0 = 12 at hp0
  change nextColumns q K 1 = 18 at hp1
  change nextColumns q K 2 = 18 at hp2
  change nextColumns q K 3 = 2+2*r+9*c at hp3
  have he0 := folded_emission_no_overflow q K 0 (by omega) ha.2.2.2.1 ho
  have he1 := folded_emission_no_overflow q K 1 (by omega) ha.2.2.2.1 ho
  have he2 := folded_emission_no_overflow q K 2 (by omega) ha.2.2.2.1 ho
  have he3 := folded_emission_no_overflow q K 3 (by omega) ha.2.2.2.1 ho
  have hi1 : K-1-1 = K-2 := by omega
  have hi2 : K-1-2 = K-3 := by omega
  have hi3 : K-1-3 = K-4 := by omega
  rw [hp0,hq0] at he0
  change 12 = (6+0)%10+(6+DecimalDigits.carry q (K-1))%10 at he0
  rw [hp1,hq1,hcl1,hi1] at he1
  rw [hp2,hq2,hcl2,hi2] at he2
  rw [hp3,hq3,hcl3,hi3] at he3
  have hz0 : DecimalDigits.carry q (K-1) = 0 := by omega
  have hz1 : DecimalDigits.carry q (K-2) = 0 := by omega
  have hz2 : DecimalDigits.carry q (K-3) = 0 := by omega
  have hz3 : DecimalDigits.carry q (K-4) = c := by omega
  exact ⟨hr,hc,ho,hcl1,hcl2,hcl3,hcl4,hz0,hz1,hz2,hz3,hsource⟩

def TwelveEighteenEighteenNongrowingHistory
    (t L r c : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
    nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    EighteenBranchNongrowingPorts (columnSum e K) K r c

/-- The actual source is obtained from the original row, not an inverse enumeration. -/
theorem actual_twelve_eighteen_eighteen_nongrowing_history
    (t L r c : Nat) (d : Nat → Nat)
    (hL : 5 ≤ L) (hr : r < 2) (hc : c < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [12,18,18,2+2*r+9*c]) :
    TwelveEighteenEighteenNongrowingHistory t L r c d := by
  have ht := actual_width_five_three t L d hL hd
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hip := (image_four q K L d (by omega) hcols).trans hp
  have hhead := congrArg (fun w : List Nat => w.headD 0) hip
  change nextColumns q K 0 = 12 at hhead
  have ho := forward_head_gt_ten_nongrowing q K ha (by omega)
  have hKL : K = L := by simpa [nextWidth,ho] using hwidth
  have hports := twelve_eighteen_eighteen_nongrowing_ports q K r c ha
    (by omega) hr hc ho hip
  exact ⟨e,K,he,hKL,hwidth,hcols,hports⟩

#print axioms twelve_eighteen_eighteen_nongrowing_source
#print axioms twelve_eighteen_eighteen_nongrowing_ports
#print axioms actual_twelve_eighteen_eighteen_nongrowing_history

end Actual196FourteenSourceEighteenBranch
