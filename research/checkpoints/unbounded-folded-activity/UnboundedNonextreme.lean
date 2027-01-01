import P196.Foundations.LychrelDigitSums

namespace Fusion196.UnboundedNonextreme
open DecimalDigits FoldedDecimal DecimalMass DecimalZeroGap DecimalUnboundedMass CarryHistory OverflowCarryNormalization
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000

def active (q : Nat → Nat) (i : Nat) : Nat :=
  if q i = 0 ∨ q i = 18 then 0 else 1

def HighBound (q : Nat → Nat) (L K : Nat) : Prop :=
  ∀ a k, 0 < k → a + k ≤ L →
    (∀ i, a ≤ i → i < a + k → q i = 18) → k ≤ K

theorem simultaneous_nine_carries (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L)
    (hr : output q i = 9) (hu : backOutput q L i = 9) :
    carry q (i + 1) = backCarry q L i ∧
      carry q i = backCarry q L (i + 1) := by
  have hf := column_equation q i
  have hb := back_column_equation q L i ha.2.2.2.1 hi
  have hci := carry_bounded q L ha.2.2.1 i (by omega)
  have hcn := carry_bounded q L ha.2.2.1 (i + 1) (by omega)
  have hbi := backCarry_bounded q L i ha.2.2.1
  have hbn := backCarry_bounded q L (i + 1) ha.2.2.1
  omega

theorem adjacent_nine_columns (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i + 1 < L)
    (hr : output q i = 9) (hu : backOutput q L i = 9)
    (hrn : output q (i + 1) = 9) (hun : backOutput q L (i + 1) = 9) :
    q i = q (i + 1) ∧ (q i = 9 ∨ q i = 18) := by
  have h₁ := simultaneous_nine_carries q L i ha (by omega) hr hu
  have h₂ := simultaneous_nine_carries q L (i + 1) ha hi hrn hun
  have he₁ := column_equation q i
  have he₂ := column_equation q (i + 1)
  have hci := carry_bounded q L ha.2.2.1 i (by omega)
  have hcn := carry_bounded q L ha.2.2.1 (i + 1) (by omega)
  have hqi := ha.2.2.1 i (by omega)
  have hqn := ha.2.2.1 (i + 1) hi
  have hcn2 := carry_bounded q L ha.2.2.1 (i + 1 + 1) (by omega)
  have hbn2 := backCarry_bounded q L (i + 1 + 1) ha.2.2.1
  rw [hr] at he₁
  rw [hrn] at he₂
  have hce : carry q (i + 1 + 1) = carry q i := h₂.1.trans h₁.2.symm
  rw [hce] at he₂
  have hsame : carry q i = carry q (i + 1) := by omega
  constructor
  · omega
  · have hbit : carry q i = 0 ∨ carry q i = 1 := by omega
    rcases hbit with hz | ho
    · left; omega
    · right; omega

theorem simultaneous_nine_interval (q : Nat → Nat) (L a k : Nat)
    (ha : Admissible L q) (hk : 2 ≤ k) (hbound : a + k ≤ L)
    (hz : ∀ i, a ≤ i → i < a + k → output q i = 9 ∧ backOutput q L i = 9) :
    (∀ i, a ≤ i → i < a + k → q i = 18) ∨
      (∀ i, a ≤ i → i < a + k → q i = 9) := by
  have hadj : ∀ i, a ≤ i → i + 1 < a + k →
      q i = q (i + 1) ∧ (q i = 9 ∨ q i = 18) := by
    intro i hia hik
    have h₁ := hz i hia (by omega)
    have h₂ := hz (i + 1) (by omega) hik
    exact adjacent_nine_columns q L i ha (by omega) h₁.1 h₁.2 h₂.1 h₂.2
  have heq : ∀ j, j < k → q (a + j) = q a := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have he := (hadj (a + j) (by omega) (by omega)).1
      have hp := ih (by omega)
      simpa only [Nat.add_assoc] using he.symm.trans hp
  rcases (hadj a (by omega) (by omega)).2 with hn | hh
  · right
    intro i hia hik
    have he := heq (i - a) (by omega)
    rw [show a + (i - a) = i by omega] at he
    exact he.trans hn
  · left
    intro i hia hik
    have he := heq (i - a) (by omega)
    rw [show a + (i - a) = i by omega] at he
    exact he.trans hh

theorem high_column_carries (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L)
    (hq : q i = 18) (hr : output q i = 9) (hu : backOutput q L i = 9) :
    carry q i = 1 ∧ carry q (i + 1) = 1 ∧
      backCarry q L i = 1 ∧ backCarry q L (i + 1) = 1 := by
  have hs := simultaneous_nine_carries q L i ha hi hr hu
  have he := column_equation q i
  have hb := carry_bounded q L ha.2.2.1 i (by omega)
  omega

theorem high_core_extends (q : Nat → Nat) (L a k : Nat)
    (ha : Admissible L q) (ha0 : 0 < a) (hk : 0 < k) (hbound : a + k < L)
    (hcore : ∀ i, a ≤ i → i < a + k → q i = 18)
    (hz : ∀ i, a ≤ i → i < a + k → output q i = 9 ∧ backOutput q L i = 9)
    (hleft : backOutput q L (a - 1) = 9) (hright : output q (a + k) = 9) :
    ∀ i, a - 1 ≤ i → i < a + k + 1 → q i = 18 := by
  have hca := high_column_carries q L a ha (by omega)
    (hcore a (by omega) (by omega))
    (hz a (by omega) (by omega)).1 (hz a (by omega) (by omega)).2
  have hcb := high_column_carries q L (a + k - 1) ha (by omega)
    (hcore (a + k - 1) (by omega) (by omega))
    (hz (a + k - 1) (by omega) (by omega)).1
    (hz (a + k - 1) (by omega) (by omega)).2
  have hlind : a - 1 + 1 = a := by omega
  have hrind : a + k - 1 + 1 = a + k := by omega
  rw [hrind] at hcb
  have hql : q (a - 1) = 18 := by
    have hf := column_equation q (a - 1)
    have hb := back_column_equation q L (a - 1) ha.2.2.2.1 (by omega)
    have hd := output_bounded q (a - 1)
    have hq := ha.2.2.1 (a - 1) (by omega)
    have hi := carry_bounded q L ha.2.2.1 (a - 1) (by omega)
    rw [hlind] at hf hb
    omega
  have hqr : q (a + k) = 18 := by
    have hf := column_equation q (a + k)
    have hb := back_column_equation q L (a + k) ha.2.2.2.1 hbound
    have hd : backOutput q L (a + k) ≤ 9 := output_bounded q _
    have hq := ha.2.2.1 (a + k) hbound
    have hi := backCarry_bounded q L (a + k + 1) ha.2.2.1
    omega
  intro i hia hik
  by_cases hi₁ : i = a - 1
  · exact hi₁ ▸ hql
  by_cases hi₂ : i = a + k
  · exact hi₂ ▸ hqr
  exact hcore i (by omega) (by omega)

theorem next_high_no_overflow (q : Nat → Nat) (L i : Nat)
    (hc : carry q L = 0) (hz : nextColumns q L i = 18) :
    output q i = 9 ∧ backOutput q L i = 9 := by
  have h₁ := output_bounded q i
  have h₂ : backOutput q L i ≤ 9 := output_bounded q _
  simp only [nextColumns, hc, if_true, columnSum, reflected] at hz
  change output q i + backOutput q L i = 18 at hz
  omega

theorem next_high_overflow (q : Nat → Nat) (L i : Nat)
    (hL : 0 < L) (hc : carry q L = 1) (hi : i < L + 1)
    (hz : nextColumns q L i = 18) :
    0 < i ∧ i < L ∧ output q i = 9 ∧ backOutput q L (i - 1) = 9 := by
  have hD := output_bounded q 0
  have hzero : i ≠ 0 := by
    intro he
    subst i
    simp [nextColumns, hc, columnSum, reflected, extended, hL] at hz
    omega
  have hlast : i ≠ L := by
    intro he
    subst i
    simp [nextColumns, hc, columnSum, reflected, extended, hL] at hz
    omega
  have hil : i < L := by omega
  have hmir : L - i < L := by omega
  have hind : L - 1 - (i - 1) = L - i := by omega
  simp only [nextColumns, hc, Nat.one_ne_zero, if_false, columnSum,
    reflected, Nat.add_sub_cancel, extended, hil, hmir, if_true] at hz
  have h₁ := output_bounded q i
  have h₂ := output_bounded q (L-i)
  refine ⟨by omega, hil, by omega, ?_⟩
  simp only [backOutput, hind]
  omega

theorem zeroBound_next_active (q : Nat → Nat) (L M K : Nat)
    (ha : Admissible L q) (hm : wordSum (active q) L ≤ M)
    (hz : ZeroBound q L K) (hK : M + 2 ≤ K) :
    ZeroBound (nextColumns q L) (nextWidth q L) K := by
  intro a k hk hbound hzero
  by_cases hshort : k ≤ K
  · exact hshort
  by_cases hc : carry q L = 0
  · have hb : a + k ≤ L := by simpa only [nextWidth, hc, if_true] using hbound
    have hboth : ∀ i, a ≤ i → i < a + k →
        output q i = 0 ∧ backOutput q L i = 0 := by
      intro i hia hik
      exact next_zero_no_overflow q L i hc (hzero i hia hik)
    rcases simultaneous_zero_interval q L a k ha (by omega) hb hboth with ho | hn
    · exact hz a k hk hb ho
    · have hmass := interval_length_le_mass (active q) L a k hb
        (fun i hia hik => by simp [active, hn i hia hik])
      omega
  · have hcb := carry_bounded q L ha.2.2.1 L (by omega)
    have hc1 : carry q L = 1 := by omega
    have hb : a + k ≤ L + 1 := by
      simpa only [nextWidth, hc, if_false] using hbound
    have hout : ∀ i, a ≤ i → i < a + k →
        0 < i ∧ i < L ∧ output q i = 0 ∧ backOutput q L (i - 1) = 0 := by
      intro i hia hik
      exact next_zero_overflow q L i ha.1 hc1 (by omega) (hzero i hia hik)
    have hfirst := hout a (by omega) (by omega)
    have hlast := hout (a + k - 1) (by omega) (by omega)
    have ha0 : 0 < a := hfirst.1
    have hbk : a + k ≤ L := by omega
    have hcore : ∀ i, a ≤ i → i < a + (k - 1) →
        output q i = 0 ∧ backOutput q L i = 0 := by
      intro i hia hik
      have hr := (hout i hia (by omega)).2.2.1
      have hu := (hout (i + 1) (by omega) (by omega)).2.2.2
      exact ⟨hr, by simpa only [Nat.add_sub_cancel] using hu⟩
    rcases simultaneous_zero_interval q L a (k - 1) ha (by omega) (by omega) hcore
      with ho | hn
    · have hright : output q (a + (k - 1)) = 0 :=
        (hout (a + (k - 1)) (by omega) (by omega)).2.2.1
      have hext := zero_core_extends q L a (k - 1) ha ha0 (by omega)
        (by omega) ho hcore hfirst.2.2.2 hright
      have hold : k + 1 ≤ K := hz (a - 1) (k + 1) (by omega) (by omega)
        (fun i hia hik => hext i hia (by omega))
      omega
    · have hmass := interval_length_le_mass (active q) L a (k - 1) (by omega)
        (fun i hia hik => by simp [active, hn i hia hik])
      omega

theorem highBound_next_active (q : Nat → Nat) (L M K : Nat)
    (ha : Admissible L q) (hm : wordSum (active q) L ≤ M)
    (hz : HighBound q L K) (hK : M + 2 ≤ K) :
    HighBound (nextColumns q L) (nextWidth q L) K := by
  intro a k hk hbound hzero
  by_cases hshort : k ≤ K
  · exact hshort
  by_cases hc : carry q L = 0
  · have hb : a + k ≤ L := by simpa only [nextWidth, hc, if_true] using hbound
    have hboth : ∀ i, a ≤ i → i < a + k →
        output q i = 9 ∧ backOutput q L i = 9 := by
      intro i hia hik
      exact next_high_no_overflow q L i hc (hzero i hia hik)
    rcases simultaneous_nine_interval q L a k ha (by omega) hb hboth with ho | hn
    · exact hz a k hk hb ho
    · have hmass := interval_length_le_mass (active q) L a k hb
        (fun i hia hik => by simp [active, hn i hia hik])
      omega
  · have hcb := carry_bounded q L ha.2.2.1 L (by omega)
    have hc1 : carry q L = 1 := by omega
    have hb : a + k ≤ L + 1 := by
      simpa only [nextWidth, hc, if_false] using hbound
    have hout : ∀ i, a ≤ i → i < a + k →
        0 < i ∧ i < L ∧ output q i = 9 ∧ backOutput q L (i - 1) = 9 := by
      intro i hia hik
      exact next_high_overflow q L i ha.1 hc1 (by omega) (hzero i hia hik)
    have hfirst := hout a (by omega) (by omega)
    have hlast := hout (a + k - 1) (by omega) (by omega)
    have ha0 : 0 < a := hfirst.1
    have hbk : a + k ≤ L := by omega
    have hcore : ∀ i, a ≤ i → i < a + (k - 1) →
        output q i = 9 ∧ backOutput q L i = 9 := by
      intro i hia hik
      have hr := (hout i hia (by omega)).2.2.1
      have hu := (hout (i + 1) (by omega) (by omega)).2.2.2
      exact ⟨hr, by simpa only [Nat.add_sub_cancel] using hu⟩
    rcases simultaneous_nine_interval q L a (k - 1) ha (by omega) (by omega) hcore
      with ho | hn
    · have hright : output q (a + (k - 1)) = 9 :=
        (hout (a + (k - 1)) (by omega) (by omega)).2.2.1
      have hext := high_core_extends q L a (k - 1) ha ha0 (by omega)
        (by omega) ho hcore hfirst.2.2.2 hright
      have hold : k + 1 ≤ K := hz (a - 1) (k + 1) (by omega) (by omega)
        (fun i hia hik => hext i hia (by omega))
      omega
    · have hmass := interval_length_le_mass (active q) L a (k - 1) (by omega)
        (fun i hia hik => by simp [active, hn i hia hik])
      omega


def switches (q : Nat → Nat) (i : Nat) : Nat :=
  if q i = q (i+1) then 0 else 1

def extremeBoundary (q : Nat → Nat) (i : Nat) : Nat :=
  if (q i = 0 ∧ q (i+1) = 18) ∨ (q i = 18 ∧ q (i+1) = 0) then 1 else 0

theorem port_zero (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) (hz : q i = 0) :
    carry q (i+1) = 0 ∧ backCarry q L i = 0 := by
  have h := folded_carry_transition q L i hi ha.2.2.2.1
  have h₁ := carry_bounded q L ha.2.2.1 i (by omega)
  have h₂ := carry_bounded q L ha.2.2.1 (L-1-i) (by omega)
  unfold backCarry
  rw [hz] at h
  omega

theorem port_high (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) (hz : q i = 18) :
    carry q (i+1) = 1 ∧ backCarry q L i = 1 := by
  have h := folded_carry_transition q L i hi ha.2.2.2.1
  have h₁ := carry_bounded q L ha.2.2.1 i (by omega)
  have h₂ := carry_bounded q L ha.2.2.1 (L-1-i) (by omega)
  unfold backCarry
  rw [hz] at h
  omega

theorem flat_formula (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) (hc : carry q L = 0) :
    nextColumns q L i + 10 * (carry q (i+1) + backCarry q L i) =
      2*q i + carry q i + backCarry q L (i+1) := by
  simpa only [backCarry, show L-(i+1)=L-1-i by omega] using
    next_column_no_overflow q L i hi ha.2.2.2.1 hc

theorem growth_formula (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i+1 < L) (hc : carry q L = 1) :
    nextColumns q L (i+1) + 10 * (carry q (i+1+1) + backCarry q L i) =
      q (i+1) + q i + carry q (i+1) + backCarry q L (i+1) := by
  simpa only [backCarry, Nat.add_sub_cancel, show L-(i+1)+1=L-i by omega] using
    next_column_overflow_interior q L (i+1) (by omega) hi ha.2.2.2.1 hc

theorem extreme_boundary_cost (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i+1 < L) :
    extremeBoundary q i ≤ active (nextColumns q L) i + active (nextColumns q L) (i+1) := by
  unfold extremeBoundary
  split
  next he =>
    rcases he with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩
    · have p₀ := port_zero q L i ha (by omega) h₀
      have p₁ := port_high q L (i+1) ha hi h₁
      by_cases hc : carry q L = 0
      · have hf := flat_formula q L i ha (by omega) hc
        have hB := carry_bounded q L ha.2.2.1 i (by omega)
        have he : active (nextColumns q L) i = 1 := by
          unfold active
          split <;> omega
        omega
      · have hB := carry_bounded q L ha.2.2.1 L (by omega)
        have hc1 : carry q L = 1 := by omega
        have hf := growth_formula q L i ha hi hc1
        have he : active (nextColumns q L) (i+1) = 1 := by
          unfold active
          split <;> omega
        omega
    · have p₀ := port_high q L i ha (by omega) h₀
      have p₁ := port_zero q L (i+1) ha hi h₁
      by_cases hc : carry q L = 0
      · have hf := flat_formula q L (i+1) ha hi hc
        have hB := backCarry_bounded q L (i+1+1) ha.2.2.1
        have he : active (nextColumns q L) (i+1) = 1 := by
          unfold active
          split <;> omega
        omega
      · have hB := carry_bounded q L ha.2.2.1 L (by omega)
        have hc1 : carry q L = 1 := by omega
        have hf := growth_formula q L i ha hi hc1
        have he : active (nextColumns q L) (i+1) = 1 := by
          unfold active
          split <;> omega
        omega
  next => omega

theorem switches_cost (q : Nat → Nat) (i : Nat) :
    switches q i ≤ extremeBoundary q i + active q i + active q (i+1) := by
  unfold switches extremeBoundary active
  split <;> split <;> split <;> split <;> omega

theorem wordSum_mono_pointwise (a b : Nat → Nat) (L : Nat)
    (h : ∀ i, i < L → a i ≤ b i) : wordSum a L ≤ wordSum b L := by
  induction L with
  | zero => simp [wordSum]
  | succ L ih =>
    have hh := ih (fun i hi => h i (by omega))
    have hl := h L (by omega)
    simp only [wordSum]
    omega

theorem boundary_sum (q : Nat → Nat) (L : Nat) (ha : Admissible L q) :
    wordSum (extremeBoundary q) (L-1) ≤
      2 * wordSum (active (nextColumns q L)) (nextWidth q L) := by
  let a := active (nextColumns q L)
  have h := wordSum_mono_pointwise (extremeBoundary q)
    (fun i => a i + a (i+1)) (L-1) (fun i hi => extreme_boundary_cost q L i ha (by omega))
  rw [wordSum_add] at h
  have hW : L ≤ nextWidth q L := by unfold nextWidth; split <;> omega
  have h₁ := wordSum_mono_length a (L-1) (nextWidth q L) (by omega)
  have h₂ := wordSum_mono_length a L (nextWidth q L) hW
  have he := wordSum_shift a (L-1)
  have hL := ha.1
  rw [show L-1+1=L by omega] at he
  change wordSum (extremeBoundary q) (L-1) ≤ 2 * wordSum a (nextWidth q L)
  omega

theorem switches_sum (q : Nat → Nat) (L : Nat) (ha : Admissible L q) :
    wordSum (switches q) (L-1) ≤
      2 * wordSum (active q) L + 2 * wordSum (active (nextColumns q L)) (nextWidth q L) := by
  have h := wordSum_mono_pointwise (switches q)
    (fun i => extremeBoundary q i + active q i + active q (i+1)) (L-1)
    (fun i _ => switches_cost q i)
  rw [wordSum_add, wordSum_add] at h
  have hb := boundary_sum q L ha
  have h₁ := wordSum_mono_length (active q) (L-1) L (by omega)
  have he := wordSum_shift (active q) (L-1)
  have hL := ha.1
  rw [show L-1+1=L by omega] at he
  omega

theorem switchZeroBound (q : Nat → Nat) (L M K : Nat)
    (hm : wordSum (active q) L ≤ M) (hz : ZeroBound q L K)
    (hh : HighBound q L K) (hK : M ≤ K) :
    ZeroBound (switches q) (L-1) K := by
  intro a k hk hbound hs
  have hEq : ∀ j, j ≤ k → q (a+j) = q a := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      have h := hs (a+j) (by omega) (by omega)
      have hsame : q (a+j) = q (a+j+1) := by
        unfold switches at h
        split at h <;> simp_all
      have hp := ih (by omega)
      simpa only [Nat.add_assoc] using hsame.symm.trans hp
  have hsame : ∀ i, a ≤ i → i < a+(k+1) → q i = q a := by
    intro i hi hj
    have h := hEq (i-a) (by omega)
    rwa [show a+(i-a)=i by omega] at h
  by_cases h₀ : q a = 0
  · have h := hz a (k+1) (by omega) (by omega)
      (fun i hi hj => (hsame i hi hj).trans h₀)
    omega
  · by_cases h₁ : q a = 18
    · have h := hh a (k+1) (by omega) (by omega)
        (fun i hi hj => (hsame i hi hj).trans h₁)
      omega
    · have h := interval_length_le_mass (active q) L a (k+1) (by omega)
        (fun i hi hj => by simp [active, hsame i hi hj, h₀, h₁])
      omega

theorem iterPairs_active_unbounded (q : Nat → Nat) (L M : Nat)
    (ha : Admissible L q) : ∃ t, M < wordSum (active (iterPairs q L t).2) (iterPairs q L t).1 := by
  apply Classical.byContradiction
  intro hn
  have hm : ∀ t, wordSum (active (iterPairs q L t).2) (iterPairs q L t).1 ≤ M := by
    intro t
    exact Nat.le_of_not_gt (fun ht => hn ⟨t, ht⟩)
  let K := max L (M+2)
  have hK : M+2 ≤ K := Nat.le_max_right _ _
  have hLK : L ≤ K := Nat.le_max_left _ _
  have h0 : ∀ t, ZeroBound (iterPairs q L t).2 (iterPairs q L t).1 K := by
    intro t
    induction t with
    | zero =>
      intro a k hk hb _
      change a+k ≤ L at hb
      omega
    | succ t ih =>
      exact zeroBound_next_active (iterPairs q L t).2 (iterPairs q L t).1 M K
        (iterPairs_admissible q L t ha) (hm t) ih hK
  have h18 : ∀ t, HighBound (iterPairs q L t).2 (iterPairs q L t).1 K := by
    intro t
    induction t with
    | zero =>
      intro a k hk hb _
      change a+k ≤ L at hb
      omega
    | succ t ih =>
      exact highBound_next_active (iterPairs q L t).2 (iterPairs q L t).1 M K
        (iterPairs_admissible q L t ha) (hm t) ih hK
  let H := (4*M+1)*(K+1)+1
  have hw : ∀ t, (iterPairs q L t).1 ≤ H := by
    intro t
    have hs := switches_sum (iterPairs q L t).2 (iterPairs q L t).1
      (iterPairs_admissible q L t ha)
    have ht := hm (t+1)
    change wordSum (active (nextColumns (iterPairs q L t).2 (iterPairs q L t).1))
      (nextWidth (iterPairs q L t).2 (iterPairs q L t).1) ≤ M at ht
    have hsw : wordSum (switches (iterPairs q L t).2) ((iterPairs q L t).1-1) ≤ 4*M := by
      have hh := hm t
      omega
    have hz := switchZeroBound (iterPairs q L t).2 (iterPairs q L t).1 M K
      (hm t) (h0 t) (h18 t) (by omega)
    have hb := length_le_of_mass_zero_runs (switches (iterPairs q L t).2)
      ((iterPairs q L t).1-1) (4*M) K hsw hz
    dsimp [H]
    omega
  obtain ⟨t, ht⟩ := iterPairs_width_unbounded q L H ha
  exact (Nat.not_lt_of_ge (hw t)) ht

#print axioms adjacent_nine_columns
#print axioms high_core_extends
#print axioms zeroBound_next_active
#print axioms highBound_next_active
#print axioms extreme_boundary_cost
#print axioms iterPairs_active_unbounded

/-- The full symmetric column word counts every ordinary folded pair
twice and the genuine odd center at most once. -/
theorem active_half_bound (q : Nat → Nat) (L : Nat)
    (hs : ∀ i, i < L → q i = q (L-1-i)) :
    wordSum (active q) L ≤ 2*wordSum (active q) (L/2)+1 := by
  let m := L/2
  have hL : L = m+m ∨ L = m+1+m := by dsimp [m]; omega
  rcases hL with he | ho
  · have htail : wordSum (fun i => active q (m+i)) m = wordSum (active q) m := by
      calc
        wordSum (fun i => active q (m+i)) m = wordSum (reflected (active q) m) m := by
          apply wordSum_congr
          intro i hi
          have hq := hs (m+i) (by omega)
          rw [show L-1-(m+i)=m-1-i by omega] at hq
          simp only [active, reflected, hq]
        _ = _ := wordSum_reflected _ _
    have hsplit := wordSum_split (active q) m m
    rw [←he, htail] at hsplit
    change wordSum (active q) L ≤ 2*wordSum (active q) m+1
    omega
  · have htail : wordSum (fun i => active q (m+1+i)) m = wordSum (active q) m := by
      calc
        wordSum (fun i => active q (m+1+i)) m = wordSum (reflected (active q) m) m := by
          apply wordSum_congr
          intro i hi
          have hq := hs (m+1+i) (by omega)
          rw [show L-1-(m+1+i)=m-1-i by omega] at hq
          simp only [active, reflected, hq]
        _ = _ := wordSum_reflected _ _
    have hsplit := wordSum_split (active q) (m+1) m
    rw [←ho, htail] at hsplit
    have hc : active q m ≤ 1 := by unfold active; split <;> omega
    have he : wordSum (active q) (m+1) = wordSum (active q) m + active q m := rfl
    change wordSum (active q) L ≤ 2*wordSum (active q) m+1
    omega

/-- Actual ordinary folded nonextreme cells exceed every bound for any
positive seed, under the original numeric reverse-and-add operation. -/
theorem numeric_active_unbounded (n : Nat) (hn : 0 < n) (B : Nat) :
    ∃ t L d, Canonical (Lychrel196.orbit n t) d L ∧
      B < wordSum (active (columnSum d L)) (L/2) := by
  obtain ⟨d,L,hc⟩ := canonical_exists n hn
  let q := columnSum d L
  have ha : Admissible L q := NormalizationBridge.canonical_admissible n d L hc
  obtain ⟨t,ht⟩ := iterPairs_active_unbounded q L (2*B+1) ha
  obtain ⟨e,he,hrep⟩ := iterPairs_representation n d q L t hc (fun _ _ => rfl)
  have hadm := iterPairs_admissible q L t ha
  have hb := active_half_bound (iterPairs q L t).2 (iterPairs q L t).1 hadm.2.2.2.1
  refine ⟨t,(iterPairs q L t).1,e,he,?_⟩
  have hEq : wordSum (active (columnSum e (iterPairs q L t).1)) ((iterPairs q L t).1/2) =
      wordSum (active (iterPairs q L t).2) ((iterPairs q L t).1/2) := by
    apply wordSum_congr
    intro i hi
    simp only [active, hrep i (by omega)]
  rw [hEq]
  omega

theorem numeric_active_unbounded_after (n : Nat) (hn : 0 < n) (B start : Nat) :
    ∃ t L d, start ≤ t ∧ Canonical (Lychrel196.orbit n t) d L ∧
      B < wordSum (active (columnSum d L)) (L/2) := by
  obtain ⟨t,L,d,hc,hB⟩ := numeric_active_unbounded (Lychrel196.orbit n start)
    (DecimalDigits.orbit_positive n hn start) B
  refine ⟨start+t,L,d,by omega,?_,hB⟩
  rw [LychrelCertificates.orbit_add]
  exact hc

#print axioms active_half_bound
#print axioms numeric_active_unbounded
#print axioms numeric_active_unbounded_after

end Fusion196.UnboundedNonextreme

