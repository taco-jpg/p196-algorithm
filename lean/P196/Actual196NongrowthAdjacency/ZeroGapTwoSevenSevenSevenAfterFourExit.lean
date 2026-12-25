import P196.Foundations.LychrelDigitSums

/-!
SOURCE_ONLY_NATIVE_PENDING.

One actual column after a4/14/9 exit. The previous growing-source
low carry remains an explicit hypothesis. The two output-nine cases and
the output-four case retain the same three rows and all outgoing cuts.
No predecessor existence, whole-branch exclusion or orbit claim follows.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenAfterFourExit

open DecimalDigits FoldedDecimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

def AfterFourExitNineCases (q r p : Nat → Nat) (L W V i : Nat) : Prop :=
  (q i = 7+9*carry q (L-i) ∧ r i = 11 ∧ p i = 4 ∧
    carry q (i+1) = carry q (L-i) ∧ carry q (L-(i+1)) ≤ 1 ∧
    carry r (i+1) = 1 ∧ carry r (W-(i+1)) = 1 ∧
    carry p (i+1) = 0 ∧ carry p (V-(i+1)) = 0) ∨
  (q i = 9 ∧ r i = 14 ∧ p i = 9 ∧ carry q (L-i) = 1 ∧
    carry q (i+1) = 0 ∧ carry q (L-(i+1)) = 1 ∧
    carry r (i+1) = 1 ∧ carry r (W-(i+1)) = 0 ∧
    carry p (i+1) = 1 ∧ carry p (V-(i+1)) = 0)

def AfterFourExitFourCase (q r p : Nat → Nat) (L W V i : Nat) : Prop :=
  q i = 6+9*carry q (L-i) ∧ r i = 10 ∧ p i = 1 ∧
  carry q (i+1) = carry q (L-i) ∧ carry q (L-(i+1)) ≤ 1 ∧
  carry r (i+1) = 1 ∧ carry r (W-(i+1)) = 0 ∧
  carry p (i+1) = 0 ∧ carry p (V-(i+1)) = 1

private theorem final_nine
    (P v : Nat) (hv : v ≤ 1)
    (hp : 0 = (P+v)/10)
    (hout : 9 = (P+1)%10+(P+v)%10) :
    (P = 4 ∧ v = 0) ∨ (P = 9 ∧ v = 0) := by
  have hvcases : v = 0 ∨ v = 1 := by omega
  rcases hvcases with hv0 | hv1
  · subst hv0
    simp only [Nat.add_zero] at hp hout
    omega
  · subst hv1
    omega

private theorem final_four
    (P v : Nat) (hv : v ≤ 1)
    (hp : 0 = (P+v)/10)
    (hout : 4 = (P+1)%10+(P+v)%10) :
    P = 1 ∧ v = 1 := by
  have hvcases : v = 0 ∨ v = 1 := by omega
  rcases hvcases with hv0 | hv1
  · subst hv0
    simp only [Nat.add_zero] at hp hout
    omega
  · subst hv1
    omega

private theorem middle_four
    (B u : Nat) (hB : B ≤ 18) (hu : u ≤ 1)
    (hr : 1 = (B+u)/10)
    (hout : 4 = (B+1)%10+(B+u)%10) :
    B = 11 ∧ u = 1 := by
  have hucases : u = 0 ∨ u = 1 := by omega
  rcases hucases with hu0 | hu1
  · subst hu0
    simp only [Nat.add_zero] at hr hout
    omega
  · subst hu1
    omega

private theorem middle_nine
    (B u : Nat) (hB : B ≤ 18) (hu : u ≤ 1)
    (hr : 1 = (B+u)/10)
    (hout : 9 = (B+1)%10+(B+u)%10) :
    B = 14 ∧ u = 0 := by
  have hucases : u = 0 ∨ u = 1 := by omega
  rcases hucases with hu0 | hu1
  · subst hu0
    simp only [Nat.add_zero] at hr hout
    omega
  · subst hu1
    omega

private theorem middle_one
    (B u : Nat) (hB : B ≤ 18) (hu : u ≤ 1)
    (hr : 1 = (B+u)/10)
    (hout : 1 = (B+1)%10+(B+u)%10) :
    B = 10 ∧ u = 0 := by
  have hucases : u = 0 ∨ u = 1 := by omega
  rcases hucases with hu0 | hu1
  · subst hu0
    simp only [Nat.add_zero] at hr hout
    omega
  · subst hu1
    omega

private theorem selected_growth
    (x a z k : Nat) (hx : x ≤ 18) (ha : a ≤ 1) (hz : z ≤ 1)
    (hk0 : 1 ≤ k) (hk1 : k ≤ 8)
    (hq : a = (x+z)/10)
    (hcell : x%10+4+a = k+4) :
    x = k+9*a ∧ x/10 = a := by
  have hacases : a = 0 ∨ a = 1 := by omega
  rcases hacases with ha0 | ha1
  · subst ha0
    omega
  · subst ha1
    omega

private theorem growing_fourteen
    (x a z : Nat) (hx : x ≤ 18) (ha : a ≤ 1) (hz : z ≤ 1)
    (hq : a = (x+z)/10)
    (hcell : x%10+4+a = 14) :
    x = 9 ∧ a = 1 ∧ z = 1 ∧ x/10 = 0 := by
  have ha1 : a = 1 := by omega
  subst ha1
  have hx9 : x = 9 := by omega
  subst hx9
  have hz1 : z = 1 := by omega
  exact ⟨rfl, rfl, hz1, rfl⟩

private theorem after_four_nine_scalar
    (x a z u v B P : Nat)
    (hx : x ≤ 18) (ha : a ≤ 1) (hz : z ≤ 1)
    (hu : u ≤ 1) (hv : v ≤ 1) (hBbound : B ≤ 18)
    (hq : a = (x+z)/10)
    (hB : B = x%10+4+a)
    (hr : 1 = (B+u)/10)
    (hP : P = (B+1)%10+(B+u)%10)
    (hp : 0 = (P+v)/10)
    (hout : 9 = (P+1)%10+(P+v)%10) :
    (x = 7+9*a ∧ B = 11 ∧ P = 4 ∧ u = 1 ∧ v = 0 ∧ x/10 = a) ∨
    (x = 9 ∧ a = 1 ∧ B = 14 ∧ P = 9 ∧ z = 1 ∧
      u = 0 ∧ v = 0 ∧ x/10 = 0) := by
  rcases final_nine P v hv hp hout with ⟨hP4, hv0⟩ | ⟨hP9, hv0⟩
  · obtain ⟨hB11, hu1⟩ := middle_four B u hBbound hu hr
      (by simpa only [hP4] using hP)
    obtain ⟨hx7, hxdiv⟩ := selected_growth x a z 7 hx ha hz
      (by decide) (by decide) hq (by simpa only [hB11] using hB.symm)
    exact Or.inl ⟨hx7, hB11, hP4, hu1, hv0, hxdiv⟩
  · obtain ⟨hB14, hu0⟩ := middle_nine B u hBbound hu hr
      (by simpa only [hP9] using hP)
    obtain ⟨hx9, ha1, hz1, hxdiv⟩ := growing_fourteen x a z hx ha hz
      hq (by simpa only [hB14] using hB.symm)
    exact Or.inr ⟨hx9, ha1, hB14, hP9, hz1, hu0, hv0, hxdiv⟩

private theorem after_four_four_scalar
    (x a z u v B P : Nat)
    (hx : x ≤ 18) (ha : a ≤ 1) (hz : z ≤ 1)
    (hu : u ≤ 1) (hv : v ≤ 1) (hBbound : B ≤ 18)
    (hq : a = (x+z)/10)
    (hB : B = x%10+4+a)
    (hr : 1 = (B+u)/10)
    (hP : P = (B+1)%10+(B+u)%10)
    (hp : 0 = (P+v)/10)
    (hout : 4 = (P+1)%10+(P+v)%10) :
    x = 6+9*a ∧ B = 10 ∧ P = 1 ∧ u = 0 ∧ v = 1 ∧ x/10 = a := by
  obtain ⟨hP1, hv1⟩ := final_four P v hv hp hout
  obtain ⟨hB10, hu0⟩ := middle_one B u hBbound hu hr
    (by simpa only [hP1] using hP)
  obtain ⟨hx6, hxdiv⟩ := selected_growth x a z 6 hx ha hz
    (by decide) (by decide) hq (by simpa only [hB10] using hB.symm)
  exact ⟨hx6, hB10, hP1, hu0, hv1, hxdiv⟩

/-- The actual column immediately after the4/14/9 exit. The explicit
previous low carry1 derives the current low carry0; q(i-1)=4 alone is
not used as a replacement for that carry fact. All next cuts stay actual. -/
theorem growth_two_nongrowth_after_four_exit_cases
    (q r p : Nat → Nat) (L W V i : Nat)
    (hq : Admissible L q) (hr : Admissible W r) (hp : Admissible V p)
    (hi0 : 1 ≤ i) (hi : i < L)
    (hqG : carry q L = 1) (hrNG : carry r W = 0) (hpNG : carry p V = 0)
    (hW : nextWidth q L = W)
    (hqr : ∀ j, j < W → nextColumns q L j = r j)
    (hV : nextWidth r W = V)
    (hrp : ∀ j, j < V → nextColumns r W j = p j)
    (hprev : q (i-1) = 4)
    (hqPreviousLow : carry q (i-1) = 1)
    (hrLow : carry r i = 1) (hrHigh : carry r (W-i) = 1)
    (hpLow : carry p i = 1) (hpHigh : carry p (V-i) = 0)
    (hout : nextColumns p V i = 9 ∨ nextColumns p V i = 4) :
    carry q i = 0 ∧
      ((nextColumns p V i = 9 ∧ AfterFourExitNineCases q r p L W V i) ∨
       (nextColumns p V i = 4 ∧ AfterFourExitFourCase q r p L W V i)) := by
  have hWeq : W = L+1 := by
    simpa [nextWidth, hqG] using hW.symm
  have hVeq : V = W := by
    simpa [nextWidth, hrNG] using hV.symm
  have hir : i < W := by omega
  have hip : i < V := by omega
  have hqLow : carry q i = 0 := by
    have hk := (folded_carry_transition q L (i-1) (by omega) hq.2.2.2.1).1
    have hind : (i-1)+1 = i := by omega
    simpa only [hind, hprev, hqPreviousLow] using hk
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
  have ha : carry q (L-i) ≤ 1 := hqbound _ (by omega)
  have hz : carry q (L-(i+1)) ≤ 1 := hqbound _ (by omega)
  have hu : carry r (W-(i+1)) ≤ 1 := hrbound _ (by omega)
  have hv : carry p (V-(i+1)) ≤ 1 := hpbound _ (by omega)

  have hqHighEq :
      carry q (L-i) = (q i+carry q (L-(i+1)))/10 := by
    simpa only [hqi] using
      (folded_carry_transition q L i hi hq.2.2.2.1).2
  have hdelay : (4+carry q (L-i))%10 = 4+carry q (L-i) :=
    Nat.mod_eq_of_lt (by omega)
  have hB : r i = (q i)%10+4+carry q (L-i) := by
    have he := (hqr i hir).symm.trans
      (folded_emission_overflow q L i hi hqG)
    simpa only [extended, if_pos hidx, output, hsym, hprev,
      hqLow, Nat.add_zero, hdelay, Nat.add_assoc] using he
  have hrHighEq : 1 = (r i+carry r (W-(i+1)))/10 := by
    simpa only [hri, hrHigh] using
      (folded_carry_transition r W i hir hr.2.2.2.1).2
  have hP : p i = (r i+1)%10+(r i+carry r (W-(i+1)))%10 := by
    have he := (hrp i hip).symm.trans
      (folded_emission_no_overflow r W i hir hr.2.2.2.1 hrNG)
    simpa only [hri, hrLow] using he
  have hpHighEq : 0 = (p i+carry p (V-(i+1)))/10 := by
    simpa only [hpi, hpHigh] using
      (folded_carry_transition p V i hip hp.2.2.2.1).2
  have hOutput : nextColumns p V i =
      (p i+1)%10+(p i+carry p (V-(i+1)))%10 := by
    simpa only [hpi, hpLow] using
      folded_emission_no_overflow p V i hip hp.2.2.2.1 hpNG
  have hqNext : carry q (i+1) = (q i)/10 := by
    simpa only [hqLow, Nat.add_zero] using
      (folded_carry_transition q L i hi hq.2.2.2.1).1
  have hrNext : carry r (i+1) = (r i+1)/10 := by
    simpa only [hrLow] using
      (folded_carry_transition r W i hir hr.2.2.2.1).1
  have hpNext : carry p (i+1) = (p i+1)/10 := by
    simpa only [hpLow] using
      (folded_carry_transition p V i hip hp.2.2.2.1).1

  refine ⟨hqLow, ?_⟩
  rcases hout with hout9 | hout4
  · refine Or.inl ⟨hout9, ?_⟩
    have hs := after_four_nine_scalar
      (q i) (carry q (L-i)) (carry q (L-(i+1)))
      (carry r (W-(i+1))) (carry p (V-(i+1))) (r i) (p i)
      (hq.2.2.1 i hi) ha hz hu hv (hr.2.2.1 i hir)
      hqHighEq hB hrHighEq hP hpHighEq (hout9.symm.trans hOutput)
    rcases hs with ⟨hx, hB11, hP4, hu1, hv0, hxdiv⟩ |
      ⟨hx, ha1, hB14, hP9, hz1, hu0, hv0, hxdiv⟩
    · refine Or.inl ⟨hx, hB11, hP4, hqNext.trans hxdiv, hz, ?_, hu1, ?_, hv0⟩
      · rw [hrNext, hB11]
      · rw [hpNext, hP4]
    · refine Or.inr ⟨hx, hB14, hP9, ha1, hqNext.trans hxdiv, hz1,
        ?_, hu0, ?_, hv0⟩
      · rw [hrNext, hB14]
      · rw [hpNext, hP9]
  · refine Or.inr ⟨hout4, ?_⟩
    obtain ⟨hx, hB10, hP1, hu0, hv1, hxdiv⟩ := after_four_four_scalar
      (q i) (carry q (L-i)) (carry q (L-(i+1)))
      (carry r (W-(i+1))) (carry p (V-(i+1))) (r i) (p i)
      (hq.2.2.1 i hi) ha hz hu hv (hr.2.2.1 i hir)
      hqHighEq hB hrHighEq hP hpHighEq (hout4.symm.trans hOutput)
    refine ⟨hx, hB10, hP1, hqNext.trans hxdiv, hz, ?_, hu0, ?_, hv1⟩
    · rw [hrNext, hB10]
    · rw [hpNext, hP1]

#print axioms growth_two_nongrowth_after_four_exit_cases

end P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenAfterFourExit
