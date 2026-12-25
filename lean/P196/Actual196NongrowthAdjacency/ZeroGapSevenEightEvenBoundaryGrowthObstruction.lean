import P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryControl

/-!
A direct obstruction to an odd-width growth predecessor with the inner
successor suffix 7,5,9,13,2. All inlet quantities in the physical theorem
are actual carries of one admissible source. No inverse-search completeness
or independent transducer path is assumed.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryGrowthObstruction

open DecimalDigits FoldedDecimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

private theorem centre_delay_cases (C b z : Nat)
    (hC : C%2 = 0) (hb : b ≤ 1)
    (h : (C+b)%10+z = 2) :
    z+b = 0 ∨ z+b = 2 := by
  have hbCases : b = 0 ∨ b = 1 := by omega
  rcases hbCases with hb0 | hb1 <;> omega

private theorem thirteen_to_centre (x a b c z : Nat)
    (hx : x ≤ 18) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hz : z ≤ 9)
    (hlo : b = (x+a)/10)
    (he : (x+a)%10+z = 13)
    (hend : (x+c)%10+b = 0 ∨ (x+c)%10+b = 2) :
    x = 9 ∧ a = 0 ∧ b = 0 ∧ c = 1 ∧ z = 4 := by
  have haCases : a = 0 ∨ a = 1 := by omega
  have hbCases : b = 0 ∨ b = 1 := by omega
  have hcCases : c = 0 ∨ c = 1 := by omega
  rcases haCases with ha0 | ha1 <;>
    rcases hbCases with hb0 | hb1 <;>
    rcases hcCases with hc0 | hc1 <;>
    rcases hend with hend0 | hend2 <;> omega

private theorem nine_to_previous (x a z : Nat)
    (hx : x ≤ 18) (ha : a ≤ 1)
    (hlo : (x+a)/10 = 0)
    (hhigh : (x+1)%10 = 4)
    (he : (x+a)%10+z = 9) :
    x = 3 ∧ z+a = 6 := by
  have haCases : a = 0 ∨ a = 1 := by omega
  rcases haCases with ha0 | ha1 <;> omega

private theorem five_to_previous (x a b z : Nat)
    (hx : x ≤ 18) (ha : a ≤ 1) (hb : b ≤ 1)
    (hlo : b = (x+a)/10)
    (hhigh : x%10+b = 6)
    (he : (x+a)%10+z = 5) :
    x = 15 ∧ a = 0 ∧ b = 1 ∧ z = 0 := by
  have haCases : a = 0 ∨ a = 1 := by omega
  have hbCases : b = 0 ∨ b = 1 := by omega
  rcases haCases with ha0 | ha1 <;>
    rcases hbCases with hb0 | hb1 <;> omega

private theorem seven_contradiction (x a z : Nat)
    (hx : x ≤ 18) (ha : a ≤ 1)
    (hlo : (x+a)/10 = 0)
    (hhigh : (x+1)%10 = 0)
    (he : (x+a)%10+z = 7) : False := by
  have haCases : a = 0 ∨ a = 1 := by omega
  rcases haCases with ha0 | ha1 <;> omega

private theorem window_bound (s i : Nat) (hi : i ≤ 8) :
    s+i < 2*s+9 := by
  omega

private theorem window_high_indices (s i : Nat) (hi : i ≤ 8) :
    2*s+9-(s+i) = s+(9-i) ∧
      2*s+9-1-(s+i) = s+(8-i) := by
  omega

private theorem window_emission_indices (s i : Nat)
    (hi0 : 1 ≤ i) (hi : i ≤ 4) :
    s+i < 2*s+9 ∧ s+(9-i) < 2*s+9 ∧
      2*s+9-(s+i) = s+(9-i) ∧
      2*s+9-1-(s+(9-i)) = s+(i-1) := by
  omega

private theorem window_middle (s : Nat) :
    s+4 = 2*s+9-1-(s+4) := by
  omega

private theorem window_emission
    (p : Nat → Nat) (s i : Nat)
    (hi0 : 1 ≤ i) (hi : i ≤ 4)
    (hs : ∀ n, n < 2*s+9 → p n = p (2*s+9-1-n))
    (hc : carry p (2*s+9) = 1) :
    nextColumns p (2*s+9) (s+i) =
      (p (s+i)+carry p (s+i))%10+
        (p (s+(i-1))+carry p (s+(9-i)))%10 := by
  obtain ⟨hlo, hhi, hdelay, hreflect⟩ :=
    window_emission_indices s i hi0 hi
  have hsym := hs (s+(9-i)) hhi
  rw [hreflect] at hsym
  have h := folded_emission_overflow p (2*s+9) (s+i) hlo hc
  rw [hdelay] at h
  simpa only [extended, hhi, if_pos, DecimalDigits.output, hsym] using h

private theorem window_backward_carry
    (p : Nat → Nat) (s i : Nat) (hi : i ≤ 8)
    (hs : ∀ n, n < 2*s+9 → p n = p (2*s+9-1-n)) :
    carry p (s+(9-i)) =
      (p (s+i)+carry p (s+(8-i)))/10 := by
  obtain ⟨houter, hinner⟩ := window_high_indices s i hi
  have h := (folded_carry_transition p (2*s+9) (s+i)
    (window_bound s i hi) hs).2
  simpa only [houter, hinner] using h


private theorem physical_window_impossible
    (p : Nat → Nat) (s : Nat) (ha : Admissible (2*s+9) p)
    (hc : carry p (2*s+9) = 1)
    (h7 : nextColumns p (2*s+9) s = 7)
    (h5 : nextColumns p (2*s+9) (s+1) = 5)
    (h9 : nextColumns p (2*s+9) (s+2) = 9)
    (h13 : nextColumns p (2*s+9) (s+3) = 13)
    (h2 : nextColumns p (2*s+9) (s+4) = 2) : False := by
  have hs := ha.2.2.2.1
  have hbound : ∀ i, i ≤ 8 → p (s+i) ≤ 18 :=
    fun i hi => ha.2.2.1 (s+i) (window_bound s i hi)
  have hbit : ∀ i, i ≤ 8 → carry p (s+i) ≤ 1 :=
    fun i hi => carry_bounded p (2*s+9) ha.2.2.1
      (s+i) (Nat.le_of_lt (window_bound s i hi))
  have hmidEven : p (s+4)%2 = 0 :=
    ha.2.2.2.2 (s+4) (window_bound s 4 (by decide)) (window_middle s)
  have h2raw := window_emission p s 4 (by decide) (by decide) hs hc
  have h2sum :
      (p (s+4)+carry p (s+4))%10+
        (p (s+3)+carry p (s+5))%10 = 2 :=
    h2raw.symm.trans h2
  have hend := centre_delay_cases
    (p (s+4)) (carry p (s+4)) ((p (s+3)+carry p (s+5))%10)
    hmidEven (hbit 4 (by decide)) h2sum
  have h13raw := window_emission p s 3 (by decide) (by decide) hs hc
  have h13sum :
      (p (s+3)+carry p (s+3))%10+
        (p (s+2)+carry p (s+6))%10 = 13 :=
    h13raw.symm.trans h13
  have hlo3 : carry p (s+4) =
      (p (s+3)+carry p (s+3))/10 := by
    rfl
  obtain ⟨hp3, hc3, hc4, hc5, hz6⟩ :=
    thirteen_to_centre
      (p (s+3)) (carry p (s+3)) (carry p (s+4)) (carry p (s+5))
      ((p (s+2)+carry p (s+6))%10)
      (hbound 3 (by decide)) (hbit 3 (by decide))
      (hbit 4 (by decide)) (hbit 5 (by decide))
      (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 10)))
      hlo3 h13sum hend
  have hc6raw := window_backward_carry p s 3 (by decide) hs
  have hc6 : carry p (s+6) = 1 := by
    simpa only [hp3, hc5] using hc6raw
  have hlo2 : (p (s+2)+carry p (s+2))/10 = 0 :=
    (show carry p (s+3) =
      (p (s+2)+carry p (s+2))/10 from rfl).symm.trans hc3
  have hhigh2 : (p (s+2)+1)%10 = 4 := by
    simpa only [hc6] using hz6
  have h9raw := window_emission p s 2 (by decide) (by decide) hs hc
  have h9sum :
      (p (s+2)+carry p (s+2))%10+
        (p (s+1)+carry p (s+7))%10 = 9 :=
    h9raw.symm.trans h9
  obtain ⟨hp2, hz7⟩ := nine_to_previous
    (p (s+2)) (carry p (s+2)) ((p (s+1)+carry p (s+7))%10)
    (hbound 2 (by decide)) (hbit 2 (by decide)) hlo2 hhigh2 h9sum
  have hc7raw := window_backward_carry p s 2 (by decide) hs
  have hc7 : carry p (s+7) = 0 := by
    simpa only [hp2, hc6] using hc7raw
  have hhigh1 : p (s+1)%10+carry p (s+2) = 6 := by
    simpa only [hc7, Nat.add_zero] using hz7
  have hlo1 : carry p (s+2) =
      (p (s+1)+carry p (s+1))/10 := by
    rfl
  have h5raw := window_emission p s 1 (by decide) (by decide) hs hc
  have h5sum :
      (p (s+1)+carry p (s+1))%10+
        (p s+carry p (s+8))%10 = 5 :=
    h5raw.symm.trans h5
  obtain ⟨hp1, hc1, hc2, hz8⟩ := five_to_previous
    (p (s+1)) (carry p (s+1)) (carry p (s+2))
    ((p s+carry p (s+8))%10)
    (hbound 1 (by decide)) (hbit 1 (by decide))
    (hbit 2 (by decide)) hlo1 hhigh1 h5sum
  have hc8raw := window_backward_carry p s 1 (by decide) hs
  have hc8 : carry p (s+8) = 1 := by
    simpa only [hp1, hc7] using hc8raw
  have hlo0 : (p s+carry p s)/10 = 0 :=
    (show carry p (s+1) = (p s+carry p s)/10 from rfl).symm.trans hc1
  have hhigh0 : (p s+1)%10 = 0 := by
    simpa only [hc8] using hz8
  have h7raw := folded_emission_overflow p (2*s+9) s
    (window_bound s 0 (by decide)) hc
  have h7sum : (p s+carry p s)%10+
      extended p (2*s+9) (2*s+9-s) = 7 :=
    h7raw.symm.trans h7
  exact seven_contradiction (p s) (carry p s)
    (extended p (2*s+9) (2*s+9-s))
    (hbound 0 (by decide)) (hbit 0 (by decide)) hlo0 hhigh0 h7sum

private theorem window_reindex (k : Nat) (hk : 4 ≤ k) :
    2*(k-4)+9 = 2*k+1 ∧
    (k-4)+1 = k-3 ∧ (k-4)+2 = k-2 ∧
    (k-4)+3 = k-1 ∧ (k-4)+4 = k := by
  omega

/-- An admissible odd-width source with actual carry1 cannot emit the
complete inner suffix7,5,9,13,2. The successor has growth width2*k+2;
all reflected emissions use that successor width. -/
theorem odd_growth_inner_suffix_impossible
    (p : Nat → Nat) (k : Nat) (hk : 4 ≤ k)
    (ha : Admissible (2*k+1) p)
    (hc : carry p (2*k+1) = 1)
    (h7 : nextColumns p (2*k+1) (k-4) = 7)
    (h5 : nextColumns p (2*k+1) (k-3) = 5)
    (h9 : nextColumns p (2*k+1) (k-2) = 9)
    (h13 : nextColumns p (2*k+1) (k-1) = 13)
    (h2 : nextColumns p (2*k+1) k = 2) : False := by
  obtain ⟨hwidth, hi1, hi2, hi3, hi4⟩ := window_reindex k hk
  have ha' : Admissible (2*(k-4)+9) p := by
    simpa only [hwidth] using ha
  have hc' : carry p (2*(k-4)+9) = 1 := by
    simpa only [hwidth] using hc
  exact physical_window_impossible p (k-4) ha' hc'
    (by simpa only [hwidth] using h7)
    (by simpa only [hwidth, hi1] using h5)
    (by simpa only [hwidth, hi2] using h9)
    (by simpa only [hwidth, hi3] using h13)
    (by simpa only [hwidth, hi4] using h2)

private theorem checked_target_suffix :
    _root_.P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryControl.controlRow 0 10 = 7 ∧
    _root_.P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryControl.controlRow 0 11 = 5 ∧
    _root_.P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryControl.controlRow 0 12 = 9 ∧
    _root_.P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryControl.controlRow 0 13 = 13 ∧
    _root_.P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryControl.controlRow 0 14 = 2 := by
  decide

/-- The exact accepted width30 control has no admissible width29 growth
predecessor. Equality is required on all30 successor coefficients. -/
theorem even_boundary_control_has_no_growth_predecessor :
    ¬ ∃ p : Nat → Nat,
      Admissible 29 p ∧ carry p 29 = 1 ∧
      ∀ i, i < 30 →
        nextColumns p 29 i =
          _root_.P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryControl.controlRow 0 i := by
  intro hex
  obtain ⟨p, ha, hc, hnext⟩ := hex
  obtain ⟨hq10, hq11, hq12, hq13, hq14⟩ := checked_target_suffix
  exact odd_growth_inner_suffix_impossible p 14 (by decide) ha hc
    ((hnext 10 (by decide)).trans hq10)
    ((hnext 11 (by decide)).trans hq11)
    ((hnext 12 (by decide)).trans hq12)
    ((hnext 13 (by decide)).trans hq13)
    ((hnext 14 (by decide)).trans hq14)

#print axioms odd_growth_inner_suffix_impossible
#print axioms even_boundary_control_has_no_growth_predecessor

end P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryGrowthObstruction
