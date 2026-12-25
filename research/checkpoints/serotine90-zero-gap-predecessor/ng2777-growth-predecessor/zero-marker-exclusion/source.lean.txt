import P196.Foundations.LychrelDigitSums
import P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFourMarkerTransport
import P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFirstExit

/-!
SOURCE_ONLY_UNCOMPILED.
A zero/ten/one marker is impossible whenever its index is inside the
growing row. The interior successor contradicts reflected carries; the
last-column case contradicts the growing terminal carry. The accepted
first-exit theorem then forces an earlier four/fourteen/nine exit with
its original premises and all thirteen fifth-entry facts unchanged.
No successor output, orbit occurrence, or exclusion of that exit is asserted.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenZeroMarkerObstruction

open DecimalDigits FoldedDecimal
open P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor
open P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFirstExit

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

private theorem zero_marker_successor_scalar
    (B P u v : Nat)
    (_hB : B ≤ 10) (_hu : u ≤ 1) (_hv : v ≤ 1)
    (_hr : 1 = (B+u)/10)
    (_hP : P = (B+1)%10+(B+u)%10)
    (_hp : 1 = (P+v)/10) : False := by
  have huCases : u = 0 ∨ u = 1 := by omega
  have hvCases : v = 0 ∨ v = 1 := by omega
  rcases huCases with rfl | rfl <;>
    rcases hvCases with rfl | rfl <;> omega

/-- The exact zero/ten/one marker ports cannot occur when the next
column is still inside the SAME growing row. No next-output premise occurs. -/
private theorem zero_marker_not_interior
    (q r p : Nat → Nat) (L W V j : Nat)
    (hq : Admissible L q) (hr : Admissible W r) (hp : Admissible V p)
    (hjInterior : j+1 < L)
    (hqG : carry q L = 1) (hrNG : carry r W = 0) (hpNG : carry p V = 0)
    (hW : nextWidth q L = W)
    (hqr : ∀ i, i < W → nextColumns q L i = r i)
    (hV : nextWidth r W = V)
    (hrp : ∀ i, i < V → nextColumns r W i = p i)
    (hmarker : ZeroTenOneMarker q r p L W V j) : False := by
  rcases hmarker with ⟨hqZero, _, _, hqLow, hqBit,
    hrLow, hrHigh, _, hpHigh⟩
  have hWeq : W = L+1 := by
    simpa [nextWidth, hqG] using hW.symm
  have hVeq : V = W := by
    simpa [nextWidth, hrNG] using hV.symm
  have hir : j+1 < W := by omega
  have hip : j+1 < V := by omega
  have hri : W-1-(j+1) = W-((j+1)+1) := by omega
  have hpi : V-1-(j+1) = V-((j+1)+1) := by omega
  have hsymidx : L-1-j = L-(j+1) := by omega
  have hsym : q (L-(j+1)) = q j := by
    rw [← hsymidx]
    exact (hq.2.2.2.1 j (by omega)).symm
  have hidx : L-(j+1) < L := by omega
  have hqmod : carry q (L-(j+1))%10 = carry q (L-(j+1)) :=
    Nat.mod_eq_of_lt (by omega)
  have hB : r (j+1) = (q (j+1))%10+carry q (L-(j+1)) := by
    have he := (hqr (j+1) hir).symm.trans
      (folded_emission_overflow q L (j+1) hjInterior hqG)
    simpa only [extended, if_pos hidx, output, hsym, hqZero,
      hqLow, Nat.add_zero, Nat.zero_add, hqmod] using he
  have hB10 : r (j+1) ≤ 10 := by
    have hmod : q (j+1)%10 < 10 := Nat.mod_lt _ (by decide)
    omega
  have hrHighEq : 1 =
      (r (j+1)+carry r (W-((j+1)+1)))/10 := by
    simpa only [hri, hrHigh] using
      (folded_carry_transition r W (j+1) hir hr.2.2.2.1).2
  have hP : p (j+1) = (r (j+1)+1)%10+
      (r (j+1)+carry r (W-((j+1)+1)))%10 := by
    have he := (hrp (j+1) hip).symm.trans
      (folded_emission_no_overflow r W (j+1) hir hr.2.2.2.1 hrNG)
    simpa only [hri, hrLow] using he
  have hpHighEq : 1 =
      (p (j+1)+carry p (V-((j+1)+1)))/10 := by
    simpa only [hpi, hpHigh] using
      (folded_carry_transition p V (j+1) hip hp.2.2.2.1).2
  exact zero_marker_successor_scalar (r (j+1)) (p (j+1))
    (carry r (W-((j+1)+1))) (carry p (V-((j+1)+1))) hB10
    (carry_bounded r W hr.2.2.1 _ (by omega))
    (carry_bounded p V hp.2.2.1 _ (by omega))
    hrHighEq hP hpHighEq

/-- The interior successor contradicts reflected carries; the last
column contradicts the growing terminal carry. -/
theorem growth_two_nongrowth_zero_marker_impossible
    (q r p : Nat → Nat) (L W V j : Nat)
    (hq : Admissible L q) (hr : Admissible W r) (hp : Admissible V p)
    (hj : j < L)
    (hqG : carry q L = 1) (hrNG : carry r W = 0) (hpNG : carry p V = 0)
    (hW : nextWidth q L = W)
    (hqr : ∀ i, i < W → nextColumns q L i = r i)
    (hV : nextWidth r W = V)
    (hrp : ∀ i, i < V → nextColumns r W i = p i)
    (hmarker : ZeroTenOneMarker q r p L W V j) : False := by
  by_cases hinside : j+1 < L
  · exact zero_marker_not_interior q r p L W V j hq hr hp
      hinside hqG hrNG hpNG hW hqr hV hrp hmarker
  · have hend : j+1 = L := by omega
    have hzero : carry q L = 0 := by
      simpa only [hend] using hmarker.2.2.2.1
    omega

/-- The accepted first-exit API is reused once; only the impossible zero
marker alternative is removed. Every original premise and all thirteen
fifth-entry facts remain, with no added interior assumption. -/
theorem growth_two_nongrowth_nine_prefix_has_first_four_exit
    (q r p : Nat → Nat) (L W V j : Nat)
    (hq : Admissible L q) (hr : Admissible W r) (hp : Admissible V p)
    (hj0 : 5 ≤ j) (hj : j < L)
    (hqG : carry q L = 1) (hrNG : carry r W = 0) (hpNG : carry p V = 0)
    (hW : nextWidth q L = W)
    (hqr : ∀ i, i < W → nextColumns q L i = r i)
    (hV : nextWidth r W = V)
    (hrp : ∀ i, i < V → nextColumns r W i = p i)
    (hrprofile : PrefixCarryProfile r W 2 7 7 7 0 0 0 0 0 0 0 0)
    (hpLow4 : carry p 4 = 1) (hpHigh4 : carry p (V-4) = 0)
    (hpre : ∀ i, 4 ≤ i → i < j → nextColumns p V i = 9)
    (hmarker : nextColumns p V j = 4) :
    (q 3 = 14 ∧ q 4 = 9 ∧ r 4 = 4 ∧ p 4 = 9 ∧
      carry q 4 = 1 ∧ carry q 5 = 1 ∧
      carry q (L-3) = 1 ∧ carry q (L-4) = 0 ∧ carry q (L-5) = 0 ∧
      carry r 5 = 0 ∧ carry r (W-5) = 1 ∧
      carry p 5 = 1 ∧ carry p (V-5) = 0) ∧
      (∃ s, 5 ≤ s ∧ s < j ∧ StableNinePrefix q r p L W V 5 s ∧
        FourFourteenNineExit q r p L W V s) := by
  obtain ⟨hf, hcases⟩ :=
    growth_two_nongrowth_nine_prefix_first_exit_or_marker
      q r p L W V j hq hr hp hj0 hj hqG hrNG hpNG
      hW hqr hV hrp hrprofile hpLow4 hpHigh4 hpre hmarker
  refine ⟨hf, ?_⟩
  rcases hcases with hexit | ⟨_, hzero⟩
  · exact hexit
  · exact False.elim
      (growth_two_nongrowth_zero_marker_impossible
        q r p L W V j hq hr hp hj hqG hrNG hpNG hW hqr hV hrp hzero)

#print axioms growth_two_nongrowth_zero_marker_impossible
#print axioms growth_two_nongrowth_nine_prefix_has_first_four_exit

end P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenZeroMarkerObstruction
