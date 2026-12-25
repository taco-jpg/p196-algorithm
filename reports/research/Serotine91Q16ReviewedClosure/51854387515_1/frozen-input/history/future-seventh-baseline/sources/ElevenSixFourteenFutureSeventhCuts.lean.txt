import P196.Direct196Nongrowth.ElevenSixFourteenIncomingSeventh
import P196.Direct196Nongrowth.ElevenSixFourteenSeventhPalindrome

/-!
Compose the SAME-current incoming restriction with the seventh-palindrome
consumer. A zero seventh coefficient would force Q5=14. Q5=16 or17 instead
forces U6=T6=R6=9 and transports the two actual reflected cuts to L-7.
No global exclusion or occurrence is asserted. All new dependencies remain
contingent on genuine original verification.
-/
namespace P196.Direct196Nongrowth.ElevenSixFourteenFutureSeventhCuts
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem back_equation (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi : i < L) :
    carry q (L-i) = (q i + carry q (L-(i+1))) / 10 := by
  have h := (folded_carry_transition q L i hi hq.2.2.2.1).2
  have he : L-1-i = L-(i+1) := by omega
  simpa only [he] using h

theorem physical_seventh_reflected_cuts
    (u : Nat → Nat) (L : Nat) (hu : Admissible L u) (hL : 7 ≤ L)
    (hU0 : carry u L = 0)
    (hT0 : carry (nextColumns u L) L = 0)
    (hUL6 : carry u 6 = 1) (hUB6 : carry u (L-6) = 0)
    (hTL6 : carry (nextColumns u L) 6 = 0)
    (hu6 : u 6 ≤ 3 ∨ u 6 = 9) :
    let T := nextColumns u L
    let R := nextColumns T L
    (u 6 = 0 → carry T (L-6) = 0 ∧ carry R (L-6) = 0) ∧
    (carry T (L-6) = 1 →
      u 6 = 9 ∧ carry u (L-7) = 0 ∧ T 6 = 9 ∧
      carry T (L-7) = 1 ∧ R 6 = 9 ∧
      carry R (L-6) = carry R (L-7)) := by
  let T := nextColumns u L
  let R := nextColumns T L
  change carry T L = 0 at hT0
  change carry T 6 = 0 at hTL6
  have wU : nextWidth u L = L := by simp [nextWidth,hU0]
  have wT : nextWidth T L = L := by simp [nextWidth,hT0]
  have hT : Admissible L T := by
    have h := NormalizationBridge.admissible_next u L hu
    simpa only [wU] using h
  have hR : Admissible L R := by
    have h := NormalizationBridge.admissible_next T L hT
    simpa only [wT] using h
  have ub7 := carry_bounded u L hu.2.2.1 (L-7) (Nat.sub_le L 7)
  have tb7 := carry_bounded T L hT.2.2.1 (L-7) (Nat.sub_le L 7)
  have rb7 := carry_bounded R L hR.2.2.1 (L-7) (Nat.sub_le L 7)
  have uBack := back_equation u L 6 hu (by omega)
  change carry u (L-6) = (u 6 + carry u (L-7)) / 10 at uBack
  have tBack := back_equation T L 6 hT (by omega)
  change carry T (L-6) = (T 6 + carry T (L-7)) / 10 at tBack
  have rBack := back_equation R L 6 hR (by omega)
  change carry R (L-6) = (R 6 + carry R (L-7)) / 10 at rBack
  have hind : L-1-6 = L-7 := by omega
  have uEmit := folded_emission_no_overflow u L 6 (by omega) hu.2.2.2.1 hU0
  rw [hind] at uEmit
  change T 6 = (u 6 + carry u 6) % 10 + (u 6 + carry u (L-7)) % 10 at uEmit
  have tEmit := folded_emission_no_overflow T L 6 (by omega) hT.2.2.2.1 hT0
  rw [hind] at tEmit
  change R 6 = (T 6 + carry T 6) % 10 + (T 6 + carry T (L-7)) % 10 at tEmit
  change (u 6 = 0 → carry T (L-6) = 0 ∧ carry R (L-6) = 0) ∧
    (carry T (L-6) = 1 →
      u 6 = 9 ∧ carry u (L-7) = 0 ∧ T 6 = 9 ∧
      carry T (L-7) = 1 ∧ R 6 = 9 ∧
      carry R (L-6) = carry R (L-7))
  constructor
  · intro hz
    have htSmall : T 6 ≤ 2 := by omega
    have htZero : carry T (L-6) = 0 := by omega
    have hrSmall : R 6 ≤ 5 := by omega
    exact ⟨htZero,by omega⟩
  · intro htOne
    have huNine : u 6 = 9 := by
      rcases hu6 with hsmall | hnine
      · have htSmall : T 6 ≤ 8 := by
          have hlowLt : u 6 + carry u 6 < 10 := by omega
          have hbackLt : u 6 + carry u (L-7) < 10 := by omega
          rw [Nat.mod_eq_of_lt hlowLt,Nat.mod_eq_of_lt hbackLt] at uEmit
          omega
        omega
      · exact hnine
    have huBackZero : carry u (L-7) = 0 := by omega
    have htNine : T 6 = 9 := by omega
    have htBackOne : carry T (L-7) = 1 := by omega
    have hrNine : R 6 = 9 := by omega
    have hrBackEq : carry R (L-6) = carry R (L-7) := by omega
    exact ⟨huNine,huBackZero,htNine,htBackOne,hrNine,hrBackEq⟩

theorem actual196_future_seventh_cuts
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) (hL : 6 ≤ L)
    (hp : [columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3,columnSum d L 4,columnSum d L 5] = [1,7,15,11,6,14])
    (hcU : carry (columnSum d L) L = 0)
    (hcT : carry (nextColumns (columnSum d L) L) L = 0)
    (hcR : carry (nextColumns (nextColumns (columnSum d L) L) L) L = 0)
    (hcQ : carry (nextColumns (nextColumns (nextColumns (columnSum d L) L) L) L) L = 1)
    (hcS : carry (nextColumns (nextColumns (nextColumns (nextColumns (columnSum d L) L) L) L) L) (L+1) = 0)
    (hcZ : carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns (columnSum d L) L) L) L) L) (L+1)) (L+1) = 0)
    (hpal : Palindrome (orbit 196 (t+7))) :
    let u := columnSum d L
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    10 ≤ L ∧ (Q 5 = 15 ∨ Q 5 = 16 ∨ Q 5 = 17) ∧
    (u 6 = 1 ∨ u 6 = 2 ∨ u 6 = 3 ∨ u 6 = 9) ∧
    (Q 5 = 16 →
      u 6 = 9 ∧ carry u (L-7) = 0 ∧ T 6 = 9 ∧
      carry T (L-7) = 1 ∧ R 6 = 9 ∧ carry R (L-7) = 0) ∧
    (Q 5 = 17 →
      u 6 = 9 ∧ carry u (L-7) = 0 ∧ T 6 = 9 ∧
      carry T (L-7) = 1 ∧ R 6 = 9 ∧ carry R (L-7) = 1) := by
  have hparent := ElevenSixFourteenSeventhPalindrome.actual196_palindrome_seventh_sixth_cases
    t d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal
  obtain ⟨hL10,hIncoming⟩ :=
    ElevenSixFourteenIncomingSeventh.actual196_seventh_restriction t d L hd hL hp
  let u := columnSum d L
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  have hu : Admissible L u := NormalizationBridge.canonical_admissible (orbit 196 t) d L hd
  obtain ⟨_hhead,hUB6,_hUB5,_hTL5,hTL6,_hTB5,_hRL5,_hRL6,_hRB5,
    _hT5,_hR5,hQ5,hTB6,hRB6,_hQlo,_hQhi⟩ := hparent.1
  have hQcases := hparent.2
  change Q 5 = 15 ∨ Q 5 = 16 ∨ Q 5 = 17 at hQcases
  change u 6 ≤ 3 ∨ u 6 = 9 at hIncoming
  change carry u (L-6) = 0 at hUB6
  change carry T 6 = 0 at hTL6
  change Q 5 = 14 + 2 * carry T (L-6) + carry R (L-6) at hQ5
  change carry T (L-6) ≤ 1 at hTB6
  change carry R (L-6) ≤ 1 at hRB6
  have hu5 := congrArg (fun w : List Nat => w.getD 5 0) hp
  change u 5 = 14 at hu5
  have huLow5Bound := carry_bounded u L hu.2.2.1 5 (by omega)
  have hUL6 : carry u 6 = 1 := by
    change (u 5 + carry u 5) / 10 = 1
    omega
  have hcuts := physical_seventh_reflected_cuts u L hu (by omega)
    hcU hcT hUL6 hUB6 hTL6 hIncoming
  have huPositive : 1 ≤ u 6 := by
    by_cases hz : u 6 = 0
    · obtain ⟨htZero,hrZero⟩ := hcuts.1 hz
      change carry T (L-6) = 0 at htZero
      change carry R (L-6) = 0 at hrZero
      omega
    · omega
  have huCases : u 6 = 1 ∨ u 6 = 2 ∨ u 6 = 3 ∨ u 6 = 9 := by omega
  refine ⟨hL10,hQcases,huCases,?_,?_⟩
  · intro h16
    change Q 5 = 16 at h16
    have htOne : carry T (L-6) = 1 := by omega
    obtain ⟨huNine,huBackZero,htNine,htBackOne,hrNine,hrBackEq⟩ := hcuts.2 htOne
    change carry R (L-6) = carry R (L-7) at hrBackEq
    exact ⟨huNine,huBackZero,htNine,htBackOne,hrNine,
      by change carry R (L-7) = 0; omega⟩
  · intro h17
    change Q 5 = 17 at h17
    have htOne : carry T (L-6) = 1 := by omega
    obtain ⟨huNine,huBackZero,htNine,htBackOne,hrNine,hrBackEq⟩ := hcuts.2 htOne
    change carry R (L-6) = carry R (L-7) at hrBackEq
    exact ⟨huNine,huBackZero,htNine,htBackOne,hrNine,
      by change carry R (L-7) = 1; omega⟩

#print axioms physical_seventh_reflected_cuts
#print axioms actual196_future_seventh_cuts
end P196.Direct196Nongrowth.ElevenSixFourteenFutureSeventhCuts
