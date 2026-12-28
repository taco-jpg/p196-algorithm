import P196.Direct196Nongrowth.GrowingFiveNineFollowingCarry

/-! SOURCE_ONLY_UNCOMPILED.
Exact index5 transport through three SAME growing rows F -> A -> E -> U.
The current U reflected carry is computed from F5 and the actual following
reflected ports; it is not identified with the older F reflected carry.
The r7/F4eighteen complement and its F5nine free phase are retained. -/
namespace P196.Direct196Nongrowth.ThreeGrowingSevenEightFollowing
open DecimalDigits FoldedDecimal OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def eFromA (r x b : Nat) : Nat :=
  (x + 1) % 10 + (r - 3) + (x + b) / 10

def uFromE (r x b : Nat) : Nat :=
  x % 10 + (r - 2) + (x + b) / 10

def FollowingTransport (f a e u : Nat → Nat) (N r : Nat) : Prop :=
  carry a 5 = 1 ∧ carry e 5 = 0 ∧ f 5 ≤ 18 ∧
  carry f (N - 6) ≤ 1 ∧
  carry a ((N + 1) - 6) ≤ 1 ∧
  carry e ((N + 2) - 6) ≤ 1 ∧
  carry u ((N + 3) - 6) ≤ 1 ∧
  carry a ((N + 1) - 5) =
    (a 5 + carry a ((N + 1) - 6)) / 10 ∧
  carry e ((N + 2) - 5) =
    (e 5 + carry e ((N + 2) - 6)) / 10 ∧
  e 5 = eFromA r (a 5) (carry a ((N + 1) - 6)) ∧
  u 5 = uFromE r (e 5) (carry e ((N + 2) - 6)) ∧
  carry u ((N + 3) - 5) =
    (uFromE r (eFromA r (a 5) (carry a ((N + 1) - 6)))
      (carry e ((N + 2) - 6)) + carry u ((N + 3) - 6)) / 10 ∧
  ((r = 7 ∧ f 4 = 9 ∧ f 5 ≤ 9 ∧
      a 5 = f 5 + 9 ∧ carry f (N - 5) = 0) ∨
   (r = 8 ∧ f 4 = 9 ∧ 9 ≤ f 5 ∧
      a 5 = f 5 % 10 ∧ carry f (N - 5) = 1) ∨
   (r = 7 ∧ f 4 = 18 ∧
      ((f 5 ≤ 8 ∧ a 5 = f 5 + 9 ∧ carry f (N - 5) = 0) ∨
       (f 5 = 9 ∧ a 5 = 8 + carry f (N - 6) ∧
          carry f (N - 5) = carry f (N - 6)) ∨
       (10 ≤ f 5 ∧ a 5 = f 5 ∧ carry f (N - 5) = 1))))

private theorem growing_at_five
    (q : Nat → Nat) (N : Nat) (hq : Admissible N q)
    (hRoom : 6 ≤ N) (hGrow : carry q N = 1) :
    nextColumns q N 5 = (q 5 + carry q 5) % 10 +
      (q 4 + carry q (N - 5)) % 10 := by
  have hIndex : N - 1 - 4 = N - 5 := by omega
  have hDelay : extended q N (N - 5) =
      (q 4 + carry q (N - 5)) % 10 := by
    simpa only [hIndex] using
      folded_delay_update q N 4 (by omega) hq.2.2.2.1
  simpa only [hDelay] using folded_emission_overflow q N 5 (by omega) hGrow

private theorem reflected_at_five
    (q : Nat → Nat) (N : Nat) (hq : Admissible N q) (hRoom : 6 ≤ N) :
    carry q (N - 5) = (q 5 + carry q (N - 6)) / 10 := by
  have hIndex : N - 1 - 5 = N - 6 := by omega
  simpa only [hIndex] using
    (folded_carry_transition q N 5 (by omega) hq.2.2.2.1).2

private theorem eighteen_next_cases
    (x b y z : Nat) (hx : x ≤ 18) (hb : b ≤ 1)
    (hy : y = (x + b) / 10)
    (hz : z = (x + 1) % 10 + (18 + y) % 10) :
    (x ≤ 8 ∧ z = x + 9 ∧ y = 0) ∨
    (x = 9 ∧ z = 8 + b ∧ y = b) ∨
    (10 ≤ x ∧ z = x ∧ y = 1) := by
  by_cases hSmall : x ≤ 8
  · left
    have hY : y = 0 := by omega
    exact ⟨hSmall, by omega, hY⟩
  · by_cases hNine : x = 9
    · right
      left
      have hY : y = b := by omega
      exact ⟨hNine, by omega, hY⟩
    · right
      right
      have hY : y = 1 := by omega
      exact ⟨by omega, by omega, hY⟩

theorem three_growing_seven_eight_following_transport
    (f a e u : Nat → Nat) (N r : Nat)
    (hf : Admissible N f) (ha : Admissible (N + 1) a)
    (he : Admissible (N + 2) e) (hu : Admissible (N + 3) u)
    (hRoom : 6 ≤ N)
    (hFGrow : carry f N = 1)
    (hAGrow : carry a (N + 1) = 1)
    (hEGrow : carry e (N + 2) = 1)
    (hFA4 : a 4 = nextColumns f N 4)
    (hFA5 : a 5 = nextColumns f N 5)
    (hAE5 : e 5 = nextColumns a (N + 1) 5)
    (hEU5 : u 5 = nextColumns e (N + 2) 5)
    (hF3 : f 3 = 5)
    (hPhase : (r = 7 ∧ f 4 = 9) ∨ (r = 8 ∧ f 4 = 9) ∨
      (r = 7 ∧ f 4 = 18))
    (hA4 : a 4 = r + 7) (hE4 : e 4 = r - 2) :
    FollowingTransport f a e u N r := by
  have hR : r = 7 ∨ r = 8 := by
    rcases hPhase with h | h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
    · exact Or.inl h.1
  have hA4Low : carry a 4 ≤ 1 :=
    carry_bounded a (N + 1) ha.2.2.1 4 (by omega)
  have hE4Low : carry e 4 ≤ 1 :=
    carry_bounded e (N + 2) he.2.2.1 4 (by omega)
  have hA5Equation : carry a 5 = (a 4 + carry a 4) / 10 := rfl
  have hE5Equation : carry e 5 = (e 4 + carry e 4) / 10 := rfl
  have hALow : carry a 5 = 1 := by omega
  have hELow : carry e 5 = 0 := by omega
  have hF5Bound : f 5 ≤ 18 := hf.2.2.1 5 (by omega)
  have hFNext : carry f (N - 6) ≤ 1 :=
    carry_bounded f N hf.2.2.1 (N - 6) (by omega)
  have hANext : carry a ((N + 1) - 6) ≤ 1 :=
    carry_bounded a (N + 1) ha.2.2.1 ((N + 1) - 6) (by omega)
  have hENext : carry e ((N + 2) - 6) ≤ 1 :=
    carry_bounded e (N + 2) he.2.2.1 ((N + 2) - 6) (by omega)
  have hUNext : carry u ((N + 3) - 6) ≤ 1 :=
    carry_bounded u (N + 3) hu.2.2.1 ((N + 3) - 6) (by omega)
  have hABack : carry a ((N + 1) - 5) ≤ 1 :=
    carry_bounded a (N + 1) ha.2.2.1 ((N + 1) - 5) (by omega)
  have hEBack : carry e ((N + 2) - 5) ≤ 1 :=
    carry_bounded e (N + 2) he.2.2.1 ((N + 2) - 5) (by omega)
  have hFRef := reflected_at_five f N hf hRoom
  have hARef := reflected_at_five a (N + 1) ha (by omega)
  have hERef := reflected_at_five e (N + 2) he (by omega)
  have hURef := reflected_at_five u (N + 3) hu (by omega)
  have hFOutput : a 5 = (f 5 + carry f 5) % 10 +
      (f 4 + carry f (N - 5)) % 10 :=
    hFA5.trans (growing_at_five f N hf hRoom hFGrow)
  have hAOutput : e 5 = (a 5 + 1) % 10 +
      (r + 7 + carry a ((N + 1) - 5)) % 10 := by
    simpa only [hALow, hA4] using
      hAE5.trans (growing_at_five a (N + 1) ha (by omega) hAGrow)
  have hEOutput : u 5 = e 5 % 10 +
      (r - 2 + carry e ((N + 2) - 5)) % 10 := by
    simpa only [hELow, Nat.add_zero, hE4] using
      hEU5.trans (growing_at_five e (N + 2) he (by omega) hEGrow)
  have hAMod : (r + 7 + carry a ((N + 1) - 5)) % 10 =
      r - 3 + carry a ((N + 1) - 5) := by omega
  have hEMod : (r - 2 + carry e ((N + 2) - 5)) % 10 =
      r - 2 + carry e ((N + 2) - 5) := by omega
  have hEValue : e 5 = eFromA r (a 5) (carry a ((N + 1) - 6)) := by
    unfold eFromA
    rw [hAMod, hARef] at hAOutput
    simpa only [Nat.add_assoc] using hAOutput
  have hUValue : u 5 = uFromE r (e 5) (carry e ((N + 2) - 6)) := by
    unfold uFromE
    rw [hEMod, hERef] at hEOutput
    simpa only [Nat.add_assoc] using hEOutput
  have hUCarry : carry u ((N + 3) - 5) =
      (uFromE r (eFromA r (a 5) (carry a ((N + 1) - 6)))
        (carry e ((N + 2) - 6)) + carry u ((N + 3) - 6)) / 10 := by
    rw [hUValue, hEValue] at hURef
    exact hURef
  refine ⟨hALow, hELow, hF5Bound, hFNext, hANext, hENext, hUNext,
    hARef, hERef, hEValue, hUValue, hUCarry, ?_⟩
  rcases hPhase with ⟨hSeven, hNine⟩ | ⟨hEight, hNine⟩ | ⟨hSeven, hEighteen⟩
  · have hPorts :=
      GrowingFiveNineFollowingCarry.growing_five_nine_following_carry
        f N r hf (by omega) hFGrow hF3 hNine (hFA4.symm.trans hA4)
    have hFLow : carry f 5 = 0 := hPorts.2.2.2.1
    have hFBack : carry f (N - 5) = 0 := by
      have h := hPorts.2.2.2.2.2.2
      omega
    have hSmall : f 5 ≤ 9 := by omega
    have hAValue : a 5 = f 5 + 9 := by omega
    exact Or.inl ⟨hSeven, hNine, hSmall, hAValue, hFBack⟩
  · have hPorts :=
      GrowingFiveNineFollowingCarry.growing_five_nine_following_carry
        f N r hf (by omega) hFGrow hF3 hNine (hFA4.symm.trans hA4)
    have hFLow : carry f 5 = 0 := hPorts.2.2.2.1
    have hFBack : carry f (N - 5) = 1 := by
      have h := hPorts.2.2.2.2.2.2
      omega
    have hLarge : 9 ≤ f 5 := by omega
    have hAValue : a 5 = f 5 % 10 := by omega
    exact Or.inr (Or.inl ⟨hEight, hNine, hLarge, hAValue, hFBack⟩)
  · have hF3Low : carry f 3 ≤ 1 :=
      carry_bounded f N hf.2.2.1 3 (by omega)
    have hF4Equation : carry f 4 = (f 3 + carry f 3) / 10 := rfl
    have hF4Low : carry f 4 = 0 := by omega
    have hFLow : carry f 5 = 1 := by
      change (f 4 + carry f 4) / 10 = 1
      rw [hEighteen, hF4Low]
    have hOutput : a 5 = (f 5 + 1) % 10 +
        (18 + carry f (N - 5)) % 10 := by
      simpa only [hFLow, hEighteen] using hFOutput
    have hCases := eighteen_next_cases
      (f 5) (carry f (N - 6)) (carry f (N - 5)) (a 5)
      hF5Bound hFNext hFRef hOutput
    exact Or.inr (Or.inr ⟨hSeven, hEighteen, hCases⟩)

#print axioms three_growing_seven_eight_following_transport
end P196.Direct196Nongrowth.ThreeGrowingSevenEightFollowing
