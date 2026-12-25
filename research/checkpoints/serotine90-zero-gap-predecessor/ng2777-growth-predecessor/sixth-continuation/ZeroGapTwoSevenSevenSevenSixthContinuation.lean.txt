import P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenNineContinuation

/-!
SOURCE_ONLY_NATIVE_PENDING.

One next-cell propagation after the coupled2777 fifth entry.
All three physical outcomes remain: a stable nine cell and two exits.
This is not an orbit census, an exclusion, or indefinite nine propagation.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenSixthContinuation

open DecimalDigits FoldedDecimal
open P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor
open P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenNineContinuation

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def NineStripNextCases
    (q r p : Nat → Nat) (L W V i : Nat) : Prop :=
  (q i = 9 ∧ r i = 9 ∧ p i = 9 ∧
    carry q (i+1) = 1 ∧ carry q (L-(i+1)) = 0 ∧
    carry r (i+1) = 0 ∧ carry r (W-(i+1)) = 1 ∧
    carry p (i+1) = 1 ∧ carry p (V-(i+1)) = 0) ∨
  (q i = 2 ∧ r i = 12 ∧ p i = 4 ∧
    carry q (i+1) = 0 ∧ carry q (L-(i+1)) ≤ 1 ∧
    carry r (i+1) = 1 ∧ carry r (W-(i+1)) = 0 ∧
    carry p (i+1) = 0 ∧ carry p (V-(i+1)) = 0) ∨
  (q i = 4 ∧ r i = 14 ∧ p i = 9 ∧
    carry q (i+1) = 0 ∧ carry q (L-(i+1)) ≤ 1 ∧
    carry r (i+1) = 1 ∧ carry r (W-(i+1)) = 1 ∧
    carry p (i+1) = 1 ∧ carry p (V-(i+1)) = 0)

private theorem strip_scalar
    (x z u v B P : Nat)
    (_hx : x ≤ 18) (_hz : z ≤ 1) (_hu : u ≤ 1) (_hv : v ≤ 1)
    (_hq : 0 = (x+z)/10)
    (_hB : B = (x+1)%10+9)
    (_hr : 1 = (B+u)/10)
    (_hP : P = B%10+(B+u)%10)
    (_hp : 0 = (P+v)/10)
    (_hout : 9 = (P+1)%10+(P+v)%10) :
    (x = 9 ∧ B = 9 ∧ P = 9 ∧ z = 0 ∧ u = 1 ∧ v = 0 ∧
      (x+1)/10 = 1 ∧ B/10 = 0 ∧ (P+1)/10 = 1) ∨
    (x = 2 ∧ B = 12 ∧ P = 4 ∧ u = 0 ∧ v = 0 ∧
      (x+1)/10 = 0 ∧ B/10 = 1 ∧ (P+1)/10 = 0) ∨
    (x = 4 ∧ B = 14 ∧ P = 9 ∧ u = 1 ∧ v = 0 ∧
      (x+1)/10 = 0 ∧ B/10 = 1 ∧ (P+1)/10 = 1) := by
  have hzCases : z = 0 ∨ z = 1 := by omega
  have huCases : u = 0 ∨ u = 1 := by omega
  have hvCases : v = 0 ∨ v = 1 := by omega
  rcases hzCases with rfl | rfl <;>
    rcases huCases with rfl | rfl <;>
    rcases hvCases with rfl | rfl <;> omega

/-- With a previous9 in the growing source and the actual entry cuts
q1/0,r0/1,p1/0, one output9 permits exactly three correlated next cells.
The q-high cut stays explicitly free in the two exit cases. -/
theorem growth_two_nongrowth_nine_strip_step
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
    (hout : nextColumns p V i = 9) :
    NineStripNextCases q r p L W V i := by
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
  have heOut : 9 = (p i+1)%10+(p i+carry p (V-(i+1)))%10 := by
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
  have hs := strip_scalar
    (q i) (carry q (L-(i+1))) (carry r (W-(i+1)))
    (carry p (V-(i+1))) (r i) (p i)
    (hq.2.2.1 i hi) hz (hrbound _ (by omega)) (hpbound _ (by omega))
    hqHighEq hB hrHighEq hP hpHighEq heOut
  rcases hs with ⟨hx, hB9, hP9, hz0, hu1, hv0, hql, hrl, hpl⟩ |
    ⟨hx, hB12, hP4, hu0, hv0, hql, hrl, hpl⟩ |
    ⟨hx, hB14, hP9, hu1, hv0, hql, hrl, hpl⟩
  · exact Or.inl ⟨hx, hB9, hP9, hqNext.trans hql, hz0,
      hrNext.trans hrl, hu1, hpNext.trans hpl, hv0⟩
  · exact Or.inr (Or.inl ⟨hx, hB12, hP4, hqNext.trans hql, hz,
      hrNext.trans hrl, hu0, hpNext.trans hpl, hv0⟩)
  · exact Or.inr (Or.inr ⟨hx, hB14, hP9, hqNext.trans hql, hz,
      hrNext.trans hrl, hu1, hpNext.trans hpl, hv0⟩)

/-- Reuse the entire fifth-entry endpoint, then apply the physical strip
step at column5. Every original fifth fact remains in the conclusion. -/
theorem growth_two_nongrowth_two_nines_sixth_cases
    (q r p : Nat → Nat) (L W V : Nat)
    (hq : Admissible L q) (hr : Admissible W r) (hp : Admissible V p)
    (hL : 6 ≤ L)
    (hqG : carry q L = 1) (hrNG : carry r W = 0) (hpNG : carry p V = 0)
    (hW : nextWidth q L = W)
    (hqr : ∀ i, i < W → nextColumns q L i = r i)
    (hV : nextWidth r W = V)
    (hrp : ∀ i, i < V → nextColumns r W i = p i)
    (hrprofile : PrefixCarryProfile r W 2 7 7 7 0 0 0 0 0 0 0 0)
    (hpLow4 : carry p 4 = 1) (hpHigh4 : carry p (V-4) = 0)
    (hout4 : nextColumns p V 4 = 9) (hout5 : nextColumns p V 5 = 9) :
    (q 3 = 14 ∧ q 4 = 9 ∧ r 4 = 4 ∧ p 4 = 9 ∧
      carry q 4 = 1 ∧ carry q 5 = 1 ∧
      carry q (L-3) = 1 ∧ carry q (L-4) = 0 ∧ carry q (L-5) = 0 ∧
      carry r 5 = 0 ∧ carry r (W-5) = 1 ∧
      carry p 5 = 1 ∧ carry p (V-5) = 0) ∧
      NineStripNextCases q r p L W V 5 := by
  have hf := growth_two_nongrowth_nine_fifth_entry
    q r p L W V hq hr hp (by omega) hqG hrNG hpNG hW hqr hV hrp
    hrprofile hpLow4 hpHigh4 hout4
  refine ⟨hf, ?_⟩
  rcases hf with ⟨_, hq4, _, _, _, hql5, _, _, hqh5,
    hrl5, hrh5, hpl5, hph5⟩
  exact growth_two_nongrowth_nine_strip_step
    q r p L W V 5 hq hr hp (by decide) (by omega) hqG hrNG hpNG
    hW hqr hV hrp hq4 hql5 hqh5 hrl5 hrh5 hpl5 hph5 hout5


private theorem no_two_exit_scalar
    (B P u v : Nat)
    (_hB : 2 ≤ B) (_hu : u ≤ 1) (_hv : v ≤ 1)
    (_hr : 0 = (B+u)/10)
    (_hP : P = (B+1)%10+(B+u)%10)
    (_hp : 0 = (P+v)/10)
    (_hout : 9 = P%10+(P+v)%10) : False := by
  have huCases : u = 0 ∨ u = 1 := by omega
  have hvCases : v = 0 ∨ v = 1 := by omega
  rcases huCases with rfl | rfl <;>
    rcases hvCases with rfl | rfl <;> omega

private theorem no_nine_after_two_exit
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
    (hout : nextColumns p V i = 9) : False := by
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
  have heOut : 9 = (p i)%10+(p i+carry p (V-(i+1)))%10 := by
    simpa only [hpi, hout, hpLow, Nat.add_zero] using
      folded_emission_no_overflow p V i hip hp.2.2.2.1 hpNG
  exact no_two_exit_scalar (r i) (p i)
    (carry r (W-(i+1))) (carry p (V-(i+1))) hB2
    (carry_bounded r W hr.2.2.1 _ (by omega))
    (carry_bounded p V hp.2.2.1 _ (by omega))
    hrHighEq hP hpHighEq heOut

/-- One additional actual output9 excludes only the2/12/4 case of the
previous step. The stable999 and4/14/9 cases remain explicitly possible. -/
theorem growth_two_nongrowth_nine_strip_lookahead
    (q r p : Nat → Nat) (L W V i : Nat)
    (hq : Admissible L q) (hr : Admissible W r) (hp : Admissible V p)
    (hi : i+1 < L)
    (hqG : carry q L = 1) (hrNG : carry r W = 0) (hpNG : carry p V = 0)
    (hW : nextWidth q L = W)
    (hqr : ∀ j, j < W → nextColumns q L j = r j)
    (hV : nextWidth r W = V)
    (hrp : ∀ j, j < V → nextColumns r W j = p j)
    (hcases : NineStripNextCases q r p L W V i)
    (hout : nextColumns p V (i+1) = 9) :
    (q i = 9 ∧ r i = 9 ∧ p i = 9 ∧
      carry q (i+1) = 1 ∧ carry q (L-(i+1)) = 0 ∧
      carry r (i+1) = 0 ∧ carry r (W-(i+1)) = 1 ∧
      carry p (i+1) = 1 ∧ carry p (V-(i+1)) = 0) ∨
    (q i = 4 ∧ r i = 14 ∧ p i = 9 ∧
      carry q (i+1) = 0 ∧ carry q (L-(i+1)) ≤ 1 ∧
      carry r (i+1) = 1 ∧ carry r (W-(i+1)) = 1 ∧
      carry p (i+1) = 1 ∧ carry p (V-(i+1)) = 0) := by
  rcases hcases with hstable | htwo | hfour
  · exact Or.inl hstable
  · rcases htwo with ⟨hq2, _, _, hql, _, hrl, hrh, hpl, hph⟩
    have hprev : q ((i+1)-1) = 2 := by
      simpa only [Nat.add_sub_cancel] using hq2
    exact False.elim (no_nine_after_two_exit
      q r p L W V (i+1) hq hr hp (by omega) hi hqG hrNG hpNG
      hW hqr hV hrp hprev hql hrl hrh hpl hph hout)
  · exact Or.inr hfour

#print axioms growth_two_nongrowth_nine_strip_step
#print axioms growth_two_nongrowth_two_nines_sixth_cases
#print axioms growth_two_nongrowth_nine_strip_lookahead

end P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenSixthContinuation
