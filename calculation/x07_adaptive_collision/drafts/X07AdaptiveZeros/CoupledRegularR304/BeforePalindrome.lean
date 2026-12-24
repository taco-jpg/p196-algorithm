import P196.X07AdaptiveZeros.CoupledRegularR304.Barrier
import P196.X07AdaptiveZeros.CoupledRegularR304.BeforePalindromeInitial

/-! The fixed-table obstruction remains before a first palindrome.
Only comparisons of the saved490 consecutive numerals are checked here.
The ordinary steps, canonical rows, and tracked gaps are reused.
The finite nonpalindromic prefix includes target time506. -/
namespace X07AdaptiveZeros.CoupledRegularR304
open DecimalDigits FoldedDecimal OverflowCarryNormalization CarryHistory
open PaperBandBudgets Agent120.Neutral PaperRegularFamily PaperRegularNoReturn
open CoupledPhysicalScaleNecessity
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem trace_sources_nondoubling : ∀ t : Fin 490,
    (row (t.val+1)).n≠2*(row t.val).n := by
  decide +kernel

attribute [local irreducible] row model regularGap

theorem recorded_source_nonpal (t : Nat) (ht : t<490) :
    ¬Lychrel196.Palindrome (row t).n := by
  intro hp
  have hs := (trace_steps t ht).2.2.1
  change Lychrel196.reverse10 (row t).n=(row t).n at hp
  have he : (row t).n+(row t).n=(row (t+1)).n := by
    simpa only [Lychrel196.step,hp] using hs
  have hn := trace_sources_nondoubling ⟨t,ht⟩
  change (row (t+1)).n≠2*(row t).n at hn
  omega

theorem regular_nonpal_prefix505 (m : Nat) (hm : m≤505) :
    ¬Lychrel196.Palindrome
      (Lychrel196.orbit (val 10 (W 10 304)) m) := by
  by_cases hearly : m<16
  · exact regular_initial_nonpal m hearly
  · have ht : m-16<490 := by omega
    have hn := recorded_regular_values (m-16) (by omega)
    have he : 16+(m-16)=m := by omega
    rw [he] at hn
    rw [hn]
    exact recorded_source_nonpal (m-16) ht

/-- The final recorded row is also nonpalindromic: its actual outer
paired sum is5, so the two outer digits cannot be equal. -/
theorem recorded_target_nonpal : ¬Lychrel196.Palindrome (row 490).n := by
  intro hp
  have hc := target_canonical
  have hv : Lychrel196.Palindrome (value targetDigits 822) := by
    rw [hc.2.2.2]
    exact hp
  have hs := (palindrome_value_iff targetDigits 822 hc.2.1
    (Or.inr hc.2.2.1)).mp hv 0 (by decide)
  have houter := congrArg Prod.fst target_coordinates.1
  change targetDigits 0+targetDigits (822-1-0)=5 at houter
  omega

/-- Inclusive nonpalindromicity through the actual target time506. -/
theorem regular_nonpal_prefix506 (m : Nat) (hm : m≤506) :
    ¬Lychrel196.Palindrome
      (Lychrel196.orbit (val 10 (W 10 304)) m) := by
  by_cases hsource : m≤505
  · exact regular_nonpal_prefix505 m hsource
  · have he : m=506 := by omega
    subst m
    change ¬Lychrel196.Palindrome
      (Lychrel196.orbit (val 10 (W 10 304)) (16+490))
    rw [recorded_regular_values 490 (by decide)]
    exact recorded_target_nonpal

/-- Budget required only when every original iterate through the TARGET
ordinary time16+h+1 is nonpalindromic. -/
def BeforePalindromeRegularLiveBudget (weight allowance : Nat)
    (F : Nat → Nat → Nat → Nat → Nat → Nat → Nat) : Prop :=
  ∀ r h, 20≤r →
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

/-- Even restricting to steps whose complete original prefix through
the TARGET is nonpalindromic preserves the fixed-table obstruction. -/
theorem fixed_tables_before_palindrome_scale_lower_bound (K allowance : Nat)
    (hallowance : allowance+2=7*K)
    (hbudget : BeforePalindromeRegularLiveBudget
      (3*K) allowance (scaledClockPotential K)) : 44≤K := by
  have hprefix : ∀ m, m≤16+489+1 →
      ¬Lychrel196.Palindrome
        (Lychrel196.orbit (val 10 (W 10 304)) m) := by
    intro m hm
    exact regular_nonpal_prefix506 m (by omega)
  have hcurrent : (regularGap 304 489).1<(regularGap 304 489).2 := by
    rw [regular_point_widths_and_gaps.2.2.1]
    decide
  have hnext : (regularGap 304 490).1<(regularGap 304 490).2 := by
    rw [regular_point_widths_and_gaps.2.2.2]
    decide
  have h := hbudget 304 489 (by decide) hprefix hcurrent hnext
  apply fixed_tables_actual_point_scale_lower_bound K allowance hallowance
  simpa only [PointBudget,model,Nat.reduceAdd] using h

theorem fixed_scale43_before_palindrome_budget_impossible :
    ¬BeforePalindromeRegularLiveBudget
      (3*43) (7*43-2) (scaledClockPotential 43) := by
  intro h
  have hk := fixed_tables_before_palindrome_scale_lower_bound
    43 (7*43-2) (by decide) h
  omega

#print axioms trace_sources_nondoubling
#print axioms recorded_source_nonpal
#print axioms regular_nonpal_prefix505
#print axioms recorded_target_nonpal
#print axioms regular_nonpal_prefix506
#print axioms fixed_tables_before_palindrome_scale_lower_bound
#print axioms fixed_scale43_before_palindrome_budget_impossible
end X07AdaptiveZeros.CoupledRegularR304
