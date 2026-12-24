import P196.Direct196Nongrowth.IncomingNineEighteen
import P196.Agent2SaturatedProfile.TemplateStep

/-!
# The incoming eighteen pair and its two-step ancestry

An actual successor starts with eighteen, eighteen exactly when the
complete source starts with nine, nine and its actual carry at cut L-2
is zero. The transition necessarily has no overflow.

Composition with IncomingNineEighteen gives the exact necessary
two-step carry history zero, one before a nine-eighteen exterior.

The final literal control has two nonpalindromic ancestors before a
110 segment with second source coefficient eighteen. It prevents the
finite ancestry restriction from being misread as a contradiction.
-/

namespace Direct196Nongrowth

open DecimalDigits FoldedDecimal RunAncestry

/-- The eighteen-pair exterior fixes the actual first transition and
the two source coefficients, including the reflected inner carry. -/
theorem incoming_eighteen_pair (r : Nat → Nat) (L : Nat)
    (ha : Admissible L r) (hL : 2 ≤ L)
    (hhead : nextColumns r L 0 = 18)
    (hsecond : nextColumns r L 1 = 18) :
    carry r L = 0 ∧ r 0 = 9 ∧ r 1 = 9 ∧ carry r (L - 2) = 0 := by
  have hzero : carry r L = 0 := by
    by_cases hz : carry r L = 0
    · exact hz
    · have hc := carry_bounded r L ha.2.2.1 L (by omega)
      have hover : carry r L = 1 := by omega
      exact False.elim
        ((RunBirths.Overflow.next_endpoints_not_extreme r L ha hover).2.1 hhead)
  have hc0 : carry r 0 = 0 := rfl
  have hclass0 := (Agent106.NoOverflowBirths.next_eighteen_iff_bits
    r L 0 ha ha.1 hzero).1 hhead
  have hr0 : r 0 = 9 := by omega
  have hc1 : carry r 1 = 0 := by
    change (r 0 + 0) / 10 = 0
    rw [hr0]
  have hclass1 := (Agent106.NoOverflowBirths.next_eighteen_iff_bits
    r L 1 ha (by omega) hzero).1 hsecond
  have hr1 : r 1 = 9 := by omega
  have hinner : carry r (L - 1 - 1) = 0 := by omega
  have hsub : L - 1 - 1 = L - 2 := by omega
  exact ⟨hzero, hr0, hr1, by simpa only [hsub] using hinner⟩

/-- The reflected carry is essential: the two initial nines alone do
not specify the complete-word incoming condition. -/
theorem next_eighteen_pair_iff (r : Nat → Nat) (L : Nat)
    (ha : Admissible L r) (hL : 2 ≤ L) :
    (nextColumns r L 0 = 18 ∧ nextColumns r L 1 = 18) ↔
      (r 0 = 9 ∧ r 1 = 9 ∧ carry r (L - 2) = 0) := by
  constructor
  · rintro ⟨hhead, hsecond⟩
    exact (incoming_eighteen_pair r L ha hL hhead hsecond).2
  · rintro ⟨hr0, hr1, hinner⟩
    have hsub : L - 1 - 1 = L - 2 := by omega
    have hback := (folded_carry_transition r L 1 (by omega) ha.2.2.2.1).2
    rw [hr1, hsub, hinner] at hback
    have hhigh : carry r (L - 1) = 0 := by simpa using hback
    have htop := carry_top r L ha
    rw [hr0, hhigh] at htop
    have hzero : carry r L = 0 := by simpa using htop
    have hc1 : carry r 1 = 0 := by
      change (r 0 + 0) / 10 = 0
      rw [hr0]
    constructor
    · exact (Agent106.NoOverflowBirths.next_eighteen_iff_bits
        r L 0 ha ha.1 hzero).2
        (Or.inr ⟨hr0, rfl, by simpa only [Nat.sub_zero] using hhigh⟩)
    · exact (Agent106.NoOverflowBirths.next_eighteen_iff_bits
        r L 1 ha (by omega) hzero).2
        (Or.inr ⟨hr1, hc1, by simpa only [hsub] using hinner⟩)

/-- Both predecessor steps use the actual next width and actual carry
recursions. The resulting history is zero, one, with a nine-nine source. -/
theorem incoming_two_step_nine_eighteen (r : Nat → Nat) (L : Nat)
    (ha : Admissible L r) (hL : 2 ≤ L)
    (hhead : nextColumns (nextColumns r L) (nextWidth r L) 0 = 9)
    (hsecond : nextColumns (nextColumns r L) (nextWidth r L) 1 = 18) :
    carry r L = 0 ∧
      carry (nextColumns r L) (nextWidth r L) = 1 ∧
      r 0 = 9 ∧ r 1 = 9 ∧ carry r (L - 2) = 0 := by
  have haNext := NormalizationBridge.admissible_next r L ha
  have hLNext : 2 ≤ nextWidth r L := by
    unfold nextWidth
    split <;> omega
  obtain ⟨hgNext, hfirst18, hsecond18⟩ :=
    incoming_nine_eighteen (nextColumns r L) (nextWidth r L)
      haNext hLNext hhead hsecond
  obtain ⟨hg, hr0, hr1, hinner⟩ :=
    incoming_eighteen_pair r L ha hL hfirst18 hsecond18
  exact ⟨hg, hgNext, hr0, hr1, hinner⟩

set_option maxRecDepth 100000 in
/-- A genuine first palindrome at time five, with two earlier nonpalindromic
ancestors and a final 110 segment starting from the complete nine-eighteen
profile. The starting integer is divisible by eleven and is one modulo nine.
This is a fixed ordinary-integer control, not a search result. -/
theorem two_ancestors_eighteen_first_hit_control :
    29091007 % 11 = 0 ∧ 29091007 % 9 = 1 ∧
    (List.range 6).map (Lychrel196.orbit 29091007) =
      [29091007,99110099,198111298,1090223189,10903444090,19947874991] ∧
    (List.range 3).map (fun t => Agent109.pairWord (Lychrel196.orbit 29091007 t)) =
      [[9,9,0,10,10,0,9,9],
       [18,18,1,1,1,1,18,18],
       [9,18,10,2,2,2,10,18,9]] ∧
    (List.range 5).map (fun t =>
      (Agent109.norm (Agent109.pairWord (Lychrel196.orbit 29091007 t)) 0).2) =
      [0,1,1,1,0] ∧
    (∀ t : Fin 5, ¬ Lychrel196.Palindrome (Lychrel196.orbit 29091007 t.val)) ∧
      Lychrel196.Palindrome (Lychrel196.orbit 29091007 5) := by
  decide +kernel

#print axioms incoming_eighteen_pair
#print axioms next_eighteen_pair_iff
#print axioms incoming_two_step_nine_eighteen
#print axioms two_ancestors_eighteen_first_hit_control

end Direct196Nongrowth
