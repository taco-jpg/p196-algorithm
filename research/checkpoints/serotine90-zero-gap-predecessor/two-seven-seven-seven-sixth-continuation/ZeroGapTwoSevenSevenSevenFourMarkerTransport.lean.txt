import P196.Foundations.LychrelDigitSums

/-!
SOURCE_ONLY_NATIVE_PENDING.

The terminal4 boundary on the same three-layer growing/nongrowing strip.
The output4 case is distinct from the already prepared output9 source.
No actual196 occurrence, indefinite strip, or whole-branch exclusion follows.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFourMarkerTransport

open DecimalDigits FoldedDecimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem four_marker_scalar
    (x z u v B P : Nat)
    (_hx : x ≤ 18) (_hz : z ≤ 1) (_hu : u ≤ 1) (_hv : v ≤ 1)
    (_hq : 0 = (x+z)/10)
    (_hB : B = (x+1)%10+9)
    (_hr : 1 = (B+u)/10)
    (_hP : P = B%10+(B+u)%10)
    (_hp : 0 = (P+v)/10)
    (_hout : 4 = (P+1)%10+(P+v)%10) :
    x = 0 ∧ B = 10 ∧ P = 1 ∧ u = 1 ∧ v = 1 ∧
      (x+1)/10 = 0 ∧ B/10 = 1 ∧ (P+1)/10 = 0 := by
  have hzCases : z = 0 ∨ z = 1 := by omega
  have huCases : u = 0 ∨ u = 1 := by omega
  have hvCases : v = 0 ∨ v = 1 := by omega
  rcases hzCases with rfl | rfl <;>
    rcases huCases with rfl | rfl <;>
    rcases hvCases with rfl | rfl <;> omega

/-- At the actual strip ports q1/0,r0/1,p1/0 and previousq9,
one output4 forces the exact coefficient triple0,10,1 and all next cuts.
The reflectedq cut remains a free bit. -/
theorem growth_two_nongrowth_nine_strip_four_marker
    (q r p : Nat → Nat) (L W V i : Nat)
    (hq : Admissible L q) (hr : Admissible W r) (hp : Admissible V p)
    (hi0 : 1 ≤ i) (hi : i < L)
    (hqG : carry q L = 1) (hrNG : carry r W = 0) (hpNG : carry p V = 0)
    (hW : nextWidth q L = W)
    (hqr : ∀ j, j < W → nextColumns q L j = r j)
    (hV : nextWidth r W = V)
    (hrp : ∀ j, j < V → nextColumns r W j = p j)
    (hprev : q (i-1) = 9)
    (hqLow : carry q i = 1) (hqHigh : carry q (L-i) = 0)
    (hrLow : carry r i = 0) (hrHigh : carry r (W-i) = 1)
    (hpLow : carry p i = 1) (hpHigh : carry p (V-i) = 0)
    (hout : nextColumns p V i = 4) :
    q i = 0 ∧ r i = 10 ∧ p i = 1 ∧
    carry q (i+1) = 0 ∧ carry q (L-(i+1)) ≤ 1 ∧
    carry r (i+1) = 1 ∧ carry r (W-(i+1)) = 1 ∧
    carry p (i+1) = 0 ∧ carry p (V-(i+1)) = 1 := by
  have hWeq : W = L+1 := by
    simpa [nextWidth, hqG] using hW.symm
  have hVeq : V = W := by
    simpa [nextWidth, hrNG] using hV.symm
  have hir : i < W := by omega
  have hip : i < V := by omega
  have hqi : L-1-i = L-(i+1) := by omega
  have hri : W-1-i = W-(i+1) := by omega
  have hpi : V-1-i = V-(i+1) := by omega
  have hsymidx : L-1-(i-1) = L-i := by omega
  have hsym : q (L-i) = q (i-1) := by
    rw [← hsymidx]
    exact (hq.2.2.2.1 (i-1) (by omega)).symm
  have hidx : L-i < L := by omega
  have hqbound := carry_bounded q L hq.2.2.1
  have hrbound := carry_bounded r W hr.2.2.1
  have hpbound := carry_bounded p V hp.2.2.1

  have hqHighEq : 0 = (q i+carry q (L-(i+1)))/10 := by
    simpa only [hqi, hqHigh] using
      (folded_carry_transition q L i hi hq.2.2.2.1).2
  have hB : r i = (q i+1)%10+9 := by
    have he := (hqr i hir).symm.trans
      (folded_emission_overflow q L i hi hqG)
    simpa only [extended, if_pos hidx, output, hsym, hprev,
      hqLow, hqHigh, Nat.add_zero, Nat.reduceMod] using he
  have hrHighEq : 1 = (r i+carry r (W-(i+1)))/10 := by
    simpa only [hri, hrHigh] using
      (folded_carry_transition r W i hir hr.2.2.2.1).2
  have hP : p i = (r i)%10+(r i+carry r (W-(i+1)))%10 := by
    have he := (hrp i hip).symm.trans
      (folded_emission_no_overflow r W i hir hr.2.2.2.1 hrNG)
    simpa only [hri, hrLow, Nat.add_zero] using he
  have hpHighEq : 0 = (p i+carry p (V-(i+1)))/10 := by
    simpa only [hpi, hpHigh] using
      (folded_carry_transition p V i hip hp.2.2.2.1).2
  have heOut : 4 = (p i+1)%10+(p i+carry p (V-(i+1)))%10 := by
    simpa only [hpi, hout, hpLow] using
      folded_emission_no_overflow p V i hip hp.2.2.2.1 hpNG

  have hqNext : carry q (i+1) = (q i+1)/10 := by
    simpa only [hqLow] using
      (folded_carry_transition q L i hi hq.2.2.2.1).1
  have hrNext : carry r (i+1) = (r i)/10 := by
    simpa only [hrLow, Nat.add_zero] using
      (folded_carry_transition r W i hir hr.2.2.2.1).1
  have hpNext : carry p (i+1) = (p i+1)/10 := by
    simpa only [hpLow] using
      (folded_carry_transition p V i hip hp.2.2.2.1).1
  have hz : carry q (L-(i+1)) ≤ 1 := hqbound _ (by omega)
  obtain ⟨hx, hB10, hP1, hu1, hv1, hql, hrl, hpl⟩ :=
    four_marker_scalar (q i) (carry q (L-(i+1))) (carry r (W-(i+1)))
      (carry p (V-(i+1))) (r i) (p i)
      (hq.2.2.1 i hi) hz (hrbound _ (by omega)) (hpbound _ (by omega))
      hqHighEq hB hrHighEq hP hpHighEq heOut
  exact ⟨hx, hB10, hP1, hqNext.trans hql, hz,
    hrNext.trans hrl, hu1, hpNext.trans hpl, hv1⟩

private theorem no_two_exit_four_scalar
    (B P u v : Nat)
    (_hB : 2 ≤ B) (_hu : u ≤ 1) (_hv : v ≤ 1)
    (_hr : 0 = (B+u)/10)
    (_hP : P = (B+1)%10+(B+u)%10)
    (_hp : 0 = (P+v)/10)
    (_hout : 4 = P%10+(P+v)%10) : False := by
  have huCases : u = 0 ∨ u = 1 := by omega
  have hvCases : v = 0 ∨ v = 1 := by omega
  rcases huCases with rfl | rfl <;>
    rcases hvCases with rfl | rfl <;> omega

/-- A2/12/4 exit cannot be followed by an actual output4. This is
the marker counterpart of the output9 obstruction, with the same physical
rows, finite joins and carry ports. -/
theorem growth_two_nongrowth_no_four_after_two_exit
    (q r p : Nat → Nat) (L W V i : Nat)
    (hq : Admissible L q) (hr : Admissible W r) (hp : Admissible V p)
    (hi0 : 1 ≤ i) (hi : i < L)
    (hqG : carry q L = 1) (hrNG : carry r W = 0) (hpNG : carry p V = 0)
    (hW : nextWidth q L = W)
    (hqr : ∀ j, j < W → nextColumns q L j = r j)
    (hV : nextWidth r W = V)
    (hrp : ∀ j, j < V → nextColumns r W j = p j)
    (hprev : q (i-1) = 2) (hqLow : carry q i = 0)
    (hrLow : carry r i = 1) (hrHigh : carry r (W-i) = 0)
    (hpLow : carry p i = 0) (hpHigh : carry p (V-i) = 0)
    (hout : nextColumns p V i = 4) : False := by
  have hWeq : W = L+1 := by
    simpa [nextWidth, hqG] using hW.symm
  have hVeq : V = W := by
    simpa [nextWidth, hrNG] using hV.symm
  have hir : i < W := by omega
  have hip : i < V := by omega
  have hri : W-1-i = W-(i+1) := by omega
  have hpi : V-1-i = V-(i+1) := by omega
  have hsymidx : L-1-(i-1) = L-i := by omega
  have hsym : q (L-i) = q (i-1) := by
    rw [← hsymidx]
    exact (hq.2.2.2.1 (i-1) (by omega)).symm
  have hidx : L-i < L := by omega
  have hqbit : carry q (L-i) ≤ 1 :=
    carry_bounded q L hq.2.2.1 (L-i) (by omega)
  have hB : r i = (q i)%10+(2+carry q (L-i))%10 := by
    have he := (hqr i hir).symm.trans
      (folded_emission_overflow q L i hi hqG)
    simpa only [extended, if_pos hidx, output, hsym, hprev,
      hqLow, Nat.add_zero] using he
  have hB2 : 2 ≤ r i := by omega
  have hrHighEq : 0 = (r i+carry r (W-(i+1)))/10 := by
    simpa only [hri, hrHigh] using
      (folded_carry_transition r W i hir hr.2.2.2.1).2
  have hP : p i = (r i+1)%10+(r i+carry r (W-(i+1)))%10 := by
    have he := (hrp i hip).symm.trans
      (folded_emission_no_overflow r W i hir hr.2.2.2.1 hrNG)
    simpa only [hri, hrLow] using he
  have hpHighEq : 0 = (p i+carry p (V-(i+1)))/10 := by
    simpa only [hpi, hpHigh] using
      (folded_carry_transition p V i hip hp.2.2.2.1).2
  have heOut : 4 = (p i)%10+(p i+carry p (V-(i+1)))%10 := by
    simpa only [hpi, hout, hpLow, Nat.add_zero] using
      folded_emission_no_overflow p V i hip hp.2.2.2.1 hpNG
  exact no_two_exit_four_scalar (r i) (p i)
    (carry r (W-(i+1))) (carry p (V-(i+1))) hB2
    (carry_bounded r W hr.2.2.1 _ (by omega))
    (carry_bounded p V hp.2.2.1 _ (by omega))
    hrHighEq hP hpHighEq heOut

#print axioms growth_two_nongrowth_nine_strip_four_marker
#print axioms growth_two_nongrowth_no_four_after_two_exit

end P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFourMarkerTransport
