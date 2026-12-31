import P196.OriginalArithmeticGuard.OddNearFullBranches
import P196.OriginalArithmeticGuard.GrowingOddCollar

/-!
Necessary FF/GF restrictions for the exact original two-step odd entry.
The complete same-row EntryProfile is retained. Growth of the first edge
supplies its even input width; no width, coefficient or ancestry premise
is added to the original public caller.
-/
namespace P196.OriginalArithmeticGuard.OddNearFullFirstEdge

open DecimalDigits FoldedDecimal
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalArithmeticGuard
open P196.OriginalArithmeticGuard.OddNearFullBranches

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 800000

def UpperCaps (a b c : Nat) : Prop :=
  (a + b = 14 ∧ c = 10) ∨
  (a + b = 16 ∧ c = 14) ∨
  (a + b = 17 ∧ c = 16)

def SmallSumCaps (a b c : Nat) : Prop :=
  (a + b = 3 ∧ c = 10) ∨
  (a + b = 4 ∧ c = 12) ∨
  (a + b = 6 ∧ c = 16) ∨
  (a + b = 7 ∧ c = 18)

theorem profile_growth_width (q : Nat → Nat) (L m : Nat)
    (p : EntryProfile (nextColumns q L) (nextWidth q L) m)
    (hG : carry q L = 1) : L = 2 * m := by
  have hR := p.width
  have hNotFlat : carry q L ≠ 0 := by omega
  simp only [nextWidth, if_neg hNotFlat] at hR
  omega

theorem profile_growing_center_bound (q : Nat → Nat) (L m : Nat)
    (ha : Admissible L q) (hm : 1 ≤ m)
    (p : EntryProfile (nextColumns q L) (nextWidth q L) m)
    (hG : carry q L = 1) :
    nextColumns q L m ≤ 2 * nextColumns q L (m - 1) + 2 := by
  have hL := profile_growth_width q L m p hG
  have ha' : Admissible (2 * m) q := by rw [← hL]; exact ha
  have hG' : carry q (2 * m) = 1 := by rw [← hL]; exact hG
  have h := GrowingOddCollar.growing_center_le_twice_inner q m ha' hm hG'
  rw [← hL] at h
  exact h

theorem profile_growing_caps (q : Nat → Nat) (L m : Nat)
    (ha : Admissible L q) (hm : 3 ≤ m)
    (p : EntryProfile (nextColumns q L) (nextWidth q L) m)
    (hn : (m - 2) % 2 = 1) (hG : carry q L = 1) :
    UpperCaps (nextColumns q L 0) (nextColumns q L (m - 1))
      (nextColumns q L m) := by
  have hL := profile_growth_width q L m p hG
  have ha' : Admissible (2 * m) q := by rw [← hL]; exact ha
  have hG' : carry q (2 * m) = 1 := by rw [← hL]; exact hG
  exact GrowingOddCollar.growing_odd_cap_profiles q m
    (nextColumns q L 0) (nextColumns q L (m - 1)) (nextColumns q L m)
    ha' hm hG' (by rw [← hL]) (by rw [← hL])
    p.head_positive p.head_bound p.inner_bound p.center_high
    p.physical.center_bound p.physical.center_even hn p.guarded

theorem profile_small_sum_flat (q : Nat → Nat) (L m : Nat)
    (ha : Admissible L q) (hm : 1 ≤ m)
    (p : EntryProfile (nextColumns q L) (nextWidth q L) m)
    (hSmall : SmallSumCaps (nextColumns q L 0)
      (nextColumns q L (m - 1)) (nextColumns q L m)) :
    carry q L = 0 := by
  have hcarry := carry_bounded q L ha.2.2.1 L (Nat.le_refl L)
  by_cases hF : carry q L = 0
  · exact hF
  · have hG : carry q L = 1 := by omega
    have hL := profile_growth_width q L m p hG
    have ha' : Admissible (2 * m) q := by rw [← hL]; exact ha
    have h := GrowingOddCollar.small_sum_caps_force_flat q m
      (nextColumns q L 0) (nextColumns q L (m - 1)) (nextColumns q L m)
      ha' hm (by rw [← hL]) (by rw [← hL]) p.head_positive hSmall
    rw [← hL] at h
    exact h

structure FirstEdgeProfile (q : Nat → Nat) (L m : Nat) : Prop where
  prior : EntryProfile (nextColumns q L) (nextWidth q L) m
  carry_bound : carry q L ≤ 1
  growing_width : carry q L = 1 → L = 2 * m
  growing_center_bound : carry q L = 1 →
    nextColumns q L m ≤ 2 * nextColumns q L (m - 1) + 2
  growing_caps : (m - 2) % 2 = 1 → carry q L = 1 →
    UpperCaps (nextColumns q L 0) (nextColumns q L (m - 1))
      (nextColumns q L m)
  small_sum_flat : SmallSumCaps (nextColumns q L 0)
    (nextColumns q L (m - 1)) (nextColumns q L m) → carry q L = 0

theorem profile_first_edge (q : Nat → Nat) (L m : Nat)
    (ha : Admissible L q) (hm : 3 ≤ m)
    (old : EntryProfile (nextColumns q L) (nextWidth q L) m) :
    FirstEdgeProfile q L m := by
  exact {
    prior := old
    carry_bound := carry_bounded q L ha.2.2.1 L (Nat.le_refl L)
    growing_width := fun hG => profile_growth_width q L m old hG
    growing_center_bound := fun hG =>
      profile_growing_center_bound q L m ha (by omega) old hG
    growing_caps := fun hn hG => profile_growing_caps q L m ha hm old hn hG
    small_sum_flat := fun hSmall =>
      profile_small_sum_flat q L m ha (by omega) old hSmall }

theorem odd_transition_cases (q : Nat → Nat) (L m : Nat)
    (p : FirstEdgeProfile q L m) (hn : (m - 2) % 2 = 1) :
    carry (nextColumns q L) (nextWidth q L) = 0 ∧
    ((carry q L = 0 ∧
        OddCaps (nextColumns q L 0) (nextColumns q L (m - 1))
          (nextColumns q L m)) ∨
      (carry q L = 1 ∧ L = 2 * m ∧
        UpperCaps (nextColumns q L 0) (nextColumns q L (m - 1))
          (nextColumns q L m))) := by
  refine ⟨p.prior.flat, ?_⟩
  by_cases hF : carry q L = 0
  · exact Or.inl ⟨hF, p.prior.odd_caps hn⟩
  · have hbound := p.carry_bound
    have hG : carry q L = 1 := by omega
    exact Or.inr ⟨hG, p.growing_width hG, p.growing_caps hn hG⟩

/-- The full original caller, with its SAME prior result retained. -/
theorem closed_safe_guarded_two_step_odd_first_edge {N : Nat}
    (M : Agent107.FoldedDFA.DFA N) (hc : Closed M) (hs : Safe M)
    (q : Nat → Nat) (L m : Nat) (ha : Admissible L q)
    (hAccept : M.accepts (foldPrefix L q))
    (hGuard : G (foldPrefix L q)) (hm : 3 ≤ m)
    (hWidth : nextWidth (nextColumns q L) (nextWidth q L) = 2 * m + 1)
    (hRun : ∀ i, 1 ≤ i → i < m - 1 →
      nextColumns (nextColumns q L) (nextWidth q L) i = 18) :
    FirstEdgeProfile q L m :=
  profile_first_edge q L m ha hm
    (closed_safe_guarded_two_step_odd_profile
      M hc hs q L m ha hAccept hGuard hm hWidth hRun)

/-- FF retains the seven arithmetic caps; GF retains only the upper three.
These are necessary restrictions on a supplied actual entry. -/
theorem closed_safe_guarded_two_step_odd_edge_cases {N : Nat}
    (M : Agent107.FoldedDFA.DFA N) (hc : Closed M) (hs : Safe M)
    (q : Nat → Nat) (L m : Nat) (ha : Admissible L q)
    (hAccept : M.accepts (foldPrefix L q))
    (hGuard : G (foldPrefix L q)) (hm : 3 ≤ m)
    (hWidth : nextWidth (nextColumns q L) (nextWidth q L) = 2 * m + 1)
    (hRun : ∀ i, 1 ≤ i → i < m - 1 →
      nextColumns (nextColumns q L) (nextWidth q L) i = 18)
    (hn : (m - 2) % 2 = 1) :
    let r := nextColumns q L
    carry r (nextWidth q L) = 0 ∧
    ((carry q L = 0 ∧ OddCaps (r 0) (r (m - 1)) (r m)) ∨
      (carry q L = 1 ∧ L = 2 * m ∧ UpperCaps (r 0) (r (m - 1)) (r m))) :=
  odd_transition_cases q L m
    (closed_safe_guarded_two_step_odd_first_edge
      M hc hs q L m ha hAccept hGuard hm hWidth hRun) hn

#print axioms profile_growth_width
#print axioms profile_growing_center_bound
#print axioms profile_growing_caps
#print axioms profile_small_sum_flat
#print axioms profile_first_edge
#print axioms odd_transition_cases
#print axioms closed_safe_guarded_two_step_odd_first_edge
#print axioms closed_safe_guarded_two_step_odd_edge_cases

end P196.OriginalArithmeticGuard.OddNearFullFirstEdge
