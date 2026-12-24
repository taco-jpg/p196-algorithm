import P196.X07AdaptiveZeros.CoupledRegularR304.PaddingBarrier
import P196.X07AdaptiveZeros.CoupledRegularR304.BeforePalindrome
import P196.X07AdaptiveZeros.CoupledRegularR304.BeforePalindromeUniformInitial
import P196.X07AdaptiveZeros.ZeroPaddingPalindrome

/-! The padded regular-family obstruction occurs before any palindrome.
Both the old and padded rows are canonical representations of their actual
ordinary iterates. The saved r304 nonpalindromic prefix is transferred
through symmetric padding, including the target at original time506. -/
namespace X07AdaptiveZeros.CoupledRegularR304

open DecimalDigits FoldedDecimal OverflowCarryNormalization CarryHistory
open PaperBandBudgets Agent120.Neutral PaperRegularFamily PaperRegularNoReturn
open CoupledPhysicalScaleNecessity

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

attribute [local irreducible] row model paddedModel regularGap

private theorem padded_phase_orbit_eq_regular (d h : Nat) :
    Lychrel196.orbit (val 10 (phaseWord 16 (304+d))) h=
      Lychrel196.orbit (val 10 (W 10 (304+d))) (16+h) := by
  simp only [PaperX07Predecessors.decimal_orbit_eq]
  rw [orbit_add,sixteen_step_table (304+d) 16 (by omega) (by decide)]

private theorem padded_model_canonical (d h : Nat) :
    ∃ b, Canonical (Lychrel196.orbit (val 10 (phaseWord 16 (304+d))) h)
        b (paddedModel d h).1 ∧
      ∀ i, i<(paddedModel d h).1 →
        columnSum b (paddedModel d h).1 i=(paddedModel d h).2 i := by
  let D := phaseWord 16 (304+d)
  have hc : Canonical (val 10 D) (digitAt D) D.length :=
    (Agent422DecimalCompatibility.canonical_iff _ _ _).mp
      (phase_actual_canonical 16 (304+d) (by decide))
  have he : ∀ i, i<D.length →
      columnSum (digitAt D) D.length i=regularColumns (304+d) i := by
    intro i hi
    simpa only [regularColumns,Agent422DecimalCompatibility.columnSum_eq] using
      columnSum_list D i hi
  simpa only [paddedModel,D] using
    iterPairs_representation (val 10 D) (digitAt D)
      (regularColumns (304+d)) D.length h hc he

/-- The source row at relative time h proves nonpalindromicity of the
padded family's actual next ordinary row, at original time16+h+1. -/
theorem regular_padded_tail_nonpal (d h : Nat) (hh : h<490) :
    ¬Lychrel196.Palindrome
      (Lychrel196.orbit (val 10 (W 10 (304+d))) (16+h+1)) := by
  obtain ⟨hw,a,ha,hqa⟩ := recorded_model_representation h (by omega)
  rw [←hw] at ha hqa
  obtain ⟨b,hb,hqb⟩ := padded_model_canonical d h
  have hp := regular_model_padding d h (by omega)
  have hwidth := model_padding_width h (by omega)
  rw [hp.1] at hb hqb
  have hqpad : ∀ i, i<(model h).1+2*d →
      columnSum b ((model h).1+2*d) i=
        ZeroPadding.symmetricPad (model h).2 (model h).1 257 d i := by
    intro i hi
    exact (hqb i hi).trans (hp.2 i (by omega))
  have hold : ¬Lychrel196.Palindrome (Lychrel196.step (row h).n) := by
    have hn := regular_nonpal_prefix506 (16+(h+1)) (by omega)
    rw [recorded_regular_values (h+1) (by omega)] at hn
    rw [(trace_steps h hh).2.2.1]
    exact hn
  have hnext := ZeroPaddingPalindrome.step_nonpal_of_padding
    (row h).n (Lychrel196.orbit (val 10 (phaseWord 16 (304+d))) h)
    a b (model h).2 (model h).1 257 d (by decide) (by omega)
    ha hb hqa hqpad hold
  have hn : ¬Lychrel196.Palindrome
      (Lychrel196.orbit (val 10 (phaseWord 16 (304+d))) (h+1)) := hnext
  rw [padded_phase_orbit_eq_regular d (h+1)] at hn
  simpa only [Nat.add_assoc] using hn

/-- Inclusive ordinary nonpalindromicity through target time506. -/
theorem regular_padded_nonpal_prefix506 (d m : Nat) (hm : m≤506) :
    ¬Lychrel196.Palindrome
      (Lychrel196.orbit (val 10 (W 10 (304+d))) m) := by
  by_cases hearly : m≤16
  · exact regular_initial_nonpal_uniform (304+d) m (by omega) hearly
  have ht := regular_padded_tail_nonpal d (m-17) (by omega)
  have he : 16+(m-17)+1=m := by omega
  simpa only [he] using ht

theorem regular_nonpal_prefix506_uniform (r m : Nat)
    (hr : 304≤r) (hm : m≤506) :
    ¬Lychrel196.Palindrome
      (Lychrel196.orbit (val 10 (W 10 r)) m) := by
  have he : 304+(r-304)=r := by omega
  simpa only [he] using regular_padded_nonpal_prefix506 (r-304) m hm

/-- The existing before-palindrome live budget, required above an arbitrary
finite parameter threshold. The guard still covers the original orbit
through the TARGET time16+h+1, and every actual width and carry is retained. -/
def EventuallyBeforePalindromeRegularLiveBudget (threshold weight allowance : Nat)
    (F : Nat → Nat → Nat → Nat → Nat → Nat → Nat) : Prop :=
  ∀ r h, 20≤r → threshold≤r →
    (∀ m, m≤16+h+1 → ¬Lychrel196.Palindrome
      (Lychrel196.orbit (val 10 (W 10 r)) m)) →
    (regularGap r h).1<(regularGap r h).2 →
    (regularGap r (h+1)).1<(regularGap r (h+1)).2 →
    weight*(2*gapLength (regularGap r h))+
      liveFrontFourBoundaryPotential F
        (iterPairs (regularColumns r) (phaseWord 16 r).length (h+1)).2
        (regularGap r (h+1)) ≤
      weight*(2*gapLength (regularGap r (h+1)))+
        liveFrontFourBoundaryPotential F
          (iterPairs (regularColumns r) (phaseWord 16 r).length h).2
          (regularGap r h)+
        (allowance+allowance)*
          carry (iterPairs (regularColumns r) (phaseWord 16 r).length h).2
            (iterPairs (regularColumns r) (phaseWord 16 r).length h).1

theorem fixed_tables_eventual_before_palindrome_scale_lower_bound
    (K allowance threshold : Nat) (hallowance : allowance+2=7*K)
    (hbudget : EventuallyBeforePalindromeRegularLiveBudget threshold
      (3*K) allowance (scaledClockPotential K)) : 44≤K := by
  have hp := padded_point_widths_and_gaps threshold
  have hprefix : ∀ m, m≤16+489+1 →
      ¬Lychrel196.Palindrome
        (Lychrel196.orbit (val 10 (W 10 (304+threshold))) m) := by
    intro m hm
    exact regular_padded_nonpal_prefix506 threshold m (by omega)
  have hcurrent : (regularGap (304+threshold) 489).1<
      (regularGap (304+threshold) 489).2 := by
    rw [hp.2.2.1]
    simp only [Prod.fst,Prod.snd]
    omega
  have hnext : (regularGap (304+threshold) 490).1<
      (regularGap (304+threshold) 490).2 := by
    rw [hp.2.2.2]
    simp only [Prod.fst,Prod.snd]
    omega
  have h := hbudget (304+threshold) 489 (by omega) (by omega)
    hprefix hcurrent hnext
  apply fixed_tables_padded_point_scale_lower_bound K allowance threshold hallowance
  simpa only [PaddedPointBudget,paddedModel,Nat.reduceAdd] using h

theorem fixed_scale43_eventual_before_palindrome_budget_impossible
    (threshold : Nat) :
    ¬EventuallyBeforePalindromeRegularLiveBudget threshold
      (3*43) (7*43-2) (scaledClockPotential 43) := by
  intro h
  have hk := fixed_tables_eventual_before_palindrome_scale_lower_bound
    43 (7*43-2) threshold (by decide) h
  omega

#print axioms regular_padded_tail_nonpal
#print axioms regular_padded_nonpal_prefix506
#print axioms regular_nonpal_prefix506_uniform
#print axioms fixed_tables_eventual_before_palindrome_scale_lower_bound
#print axioms fixed_scale43_eventual_before_palindrome_budget_impossible

end X07AdaptiveZeros.CoupledRegularR304
