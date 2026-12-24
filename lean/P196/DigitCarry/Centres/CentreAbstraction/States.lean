import P196.DigitCarry.Centres.LowCenters.Step

/-! REPORT_216 Theorems 2--3. The 29 states retain exactly width parity and
the central folded coefficient. Indices 0,...,9 are O_(2i); indices
10,...,28 are E_(i-10). No exterior or carry data are retained. -/

namespace PaperCentreAbstraction

open DecimalDigits FoldedDecimal PaperLowCenters

abbrev State := Fin 29

def parity (s : State) : Nat := if s.val < 10 then 1 else 0
def coeff (s : State) : Nat := if s.val < 10 then 2*s.val else s.val-10

def Matches (s : State) (L : Nat) (q : Nat → Nat) : Prop :=
  L % 2 = parity s ∧ center q L = coeff s

instance (s : State) (L : Nat) (q : Nat → Nat) : Decidable (Matches s L q) :=
  inferInstanceAs (Decidable (_ ∧ _))

def OO (r z : Nat) : Prop :=
  if r ≤ 8 then z = 2*r ∨ z = 2*r+2
  else z = 2*r-20 ∨ z = 2*r-18

def OE (r z : Nat) : Prop :=
  if r ≤ 8 then r ≤ z ∧ z ≤ r+10
  else r-10 ≤ z ∧ z ≤ r

def EO (r z : Nat) : Prop :=
  if r ≤ 8 then z = 2*r
  else if r = 9 then z = 0 ∨ z = 18
  else z = 2*r-18

def EE (r z : Nat) : Prop :=
  if r ≤ 8 then z = 2*r ∨ z = 2*r+1
  else if r = 9 then z = 0 ∨ z = 18
  else z = 2*r-19 ∨ z = 2*r-18

instance (r z : Nat) : Decidable (OO r z) := by unfold OO; infer_instance
instance (r z : Nat) : Decidable (OE r z) := by unfold OE; infer_instance
instance (r z : Nat) : Decidable (EO r z) := by unfold EO; infer_instance
instance (r z : Nat) : Decidable (EE r z) := by unfold EE; infer_instance

def Edge (s t : State) : Prop :=
  if parity s = 1 then
    if parity t = 1 then OO (coeff s) (coeff t) else OE (coeff s) (coeff t)
  else if parity t = 1 then EO (coeff s) (coeff t) else EE (coeff s) (coeff t)

instance (s t : State) : Decidable (Edge s t) := by unfold Edge; infer_instance

theorem coeff_bound (s : State) : coeff s ≤ 18 := by
  have := s.isLt
  unfold coeff
  split <;> omega

theorem matches_congr (s : State) (L : Nat) (q r : Nat → Nat)
    (hL : 0 < L) (h : ∀ i, i < L → q i = r i) :
    Matches s L q ↔ Matches s L r := by
  simp only [Matches, center, h _ (center_index L hL)]

theorem state_exists (L : Nat) (q : Nat → Nat) (ha : Admissible L q) :
    ∃ s : State, Matches s L q := by
  let r := center q L
  have hr : r ≤ 18 := center_bound q L ha
  by_cases ho : L % 2 = 1
  · have he : r % 2 = 0 := ha.2.2.2.2 _ (center_index L ha.1)
      (by omega)
    refine ⟨⟨r/2, by omega⟩, ?_⟩
    have hi : r/2 < 10 := by omega
    simp only [Matches, parity, coeff, hi, if_true]
    exact ⟨ho, by change r = 2*(r/2); omega⟩
  · refine ⟨⟨r+10, by omega⟩, ?_⟩
    have hi : ¬ r+10 < 10 := by omega
    simp only [Matches, parity, coeff, hi, if_false]
    exact ⟨by omega, by change r = r+10-10; omega⟩

theorem state_unique (s t : State) (L : Nat) (q : Nat → Nat)
    (hs : Matches s L q) (ht : Matches t L q) : s = t := by
  apply Fin.ext
  have hp : parity s = parity t := hs.1.symm.trans ht.1
  have hc : coeff s = coeff t := hs.2.symm.trans ht.2
  unfold parity coeff at *
  split at hp <;> split at hp <;> simp_all <;> omega

theorem odd_no_arithmetic (r c : Nat) (hr : r ≤ 18)
    (he : r % 2 = 0) (hc : c ≤ 1) : OO r (2*((r+c)%10)) := by
  unfold OO
  split <;> omega

theorem odd_over_arithmetic (r s a : Nat) (hr : r ≤ 18)
    (he : r % 2 = 0) (hs : s ≤ 18) (ha : a ≤ 1) :
    OE r ((r+(s+a)/10)%10 + (s+(r+(s+a)/10)/10)%10) := by
  have hb : (s+a)/10 ≤ 1 := by omega
  unfold OE
  split
  · have hd : (r+(s+a)/10)/10 = 0 := by omega
    rw [hd]
    by_cases hl : s ≤ 8
    · have h : (s+a)/10 = 0 := by omega
      rw [h]; omega
    · by_cases hn : s = 9
      · subst s; omega
      · have h : (s+a)/10 = 1 := by omega
        rw [h]; omega
  · have hd : (r+(s+a)/10)/10 = 1 := by omega
    rw [hd]
    by_cases hl : s ≤ 8
    · have h : (s+a)/10 = 0 := by omega
      rw [h]; omega
    · by_cases hn : s = 9
      · subst s; omega
      · have h : (s+a)/10 = 1 := by omega
        rw [h]; omega

theorem odd_single_arithmetic (r : Nat) (hr : r ≤ 18) (hc : r/10 = 1) :
    OE r (r%10+1) := by
  unfold OE
  split <;> omega

theorem even_no_arithmetic (r a : Nat) (hr : r ≤ 18) (ha : a ≤ 1) :
    EE r ((r+a)%10 + (r+(r+a)/10)%10) := by
  unfold EE
  split
  · have h : (r+a)/10 = 0 := by omega
    rw [h]; omega
  · split
    · subst r
      by_cases ha0 : a = 0
      · subst a; decide
      · have : a = 1 := by omega
        subst a; decide
    · have h : (r+a)/10 = 1 := by omega
      rw [h]; omega

theorem even_over_arithmetic (r a : Nat) (hr : r ≤ 18) (ha : a ≤ 1) :
    EO r (2*((r+(r+a)/10)%10)) := by
  unfold EO
  split
  · have h : (r+a)/10 = 0 := by omega
    rw [h]; omega
  · split
    · subst r
      by_cases ha0 : a = 0
      · subst a; decide
      · have : a = 1 := by omega
        subst a; decide
    · have h : (r+a)/10 = 1 := by omega
      rw [h]; omega

end PaperCentreAbstraction
