import P196.Direct196Nongrowth.ElevenSixFourteenSixthCoupling
import P196.Direct196Nongrowth.Q1127161714FourStepObstruction

/-!
The exact current [1,7,15,11,6,14] row, three nongrowths, one growth,
and two further nongrowths are coupled to a palindrome at the seventh successor.
The SAME third paired row Q retains every SixthCoupling conclusion and must
have sixth coefficient15,16,or17. A canonical realization of this actual Q is
derived internally from the supplied current row, with finite-prefix equality
and its growth update transported through the public representation APIs.
No public age, first-hit, replacement-row, or final-nongrowth premise is added.
Both direct source dependencies remain contingent on their genuine acceptance.
-/
namespace P196.Direct196Nongrowth.ElevenSixFourteenSeventhPalindrome
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem actual196_palindrome_seventh_sixth_cases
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
    (([nextColumns (nextColumns (nextColumns (columnSum d L) L) L) L 0,nextColumns (nextColumns (nextColumns (columnSum d L) L) L) L 1,nextColumns (nextColumns (nextColumns (columnSum d L) L) L) L 2,nextColumns (nextColumns (nextColumns (columnSum d L) L) L) L 3,nextColumns (nextColumns (nextColumns (columnSum d L) L) L) L 4] =
        [11,2,7,16,17]) ∧
    carry (columnSum d L) (L-6) = 0 ∧ carry (columnSum d L) (L-5) = 1 ∧
    carry (nextColumns (columnSum d L) L) 5 = 1 ∧ carry (nextColumns (columnSum d L) L) 6 = 0 ∧
    carry (nextColumns (columnSum d L) L) (L-5) = 0 ∧
    carry (nextColumns (nextColumns (columnSum d L) L) L) 5 = 0 ∧ carry (nextColumns (nextColumns (columnSum d L) L) L) 6 = 1 ∧
    carry (nextColumns (nextColumns (columnSum d L) L) L) (L-5) = 1 ∧
    nextColumns (columnSum d L) L 5 = 8 ∧
    nextColumns (nextColumns (columnSum d L) L) L 5 = 17 + carry (nextColumns (columnSum d L) L) (L-6) ∧
    nextColumns (nextColumns (nextColumns (columnSum d L) L) L) L 5 =
      14 + 2 * carry (nextColumns (columnSum d L) L) (L-6) + carry (nextColumns (nextColumns (columnSum d L) L) L) (L-6) ∧
    carry (nextColumns (columnSum d L) L) (L-6) ≤ 1 ∧ carry (nextColumns (nextColumns (columnSum d L) L) L) (L-6) ≤ 1 ∧
    14 ≤ nextColumns (nextColumns (nextColumns (columnSum d L) L) L) L 5 ∧
    nextColumns (nextColumns (nextColumns (columnSum d L) L) L) L 5 ≤ 17) ∧
    (nextColumns (nextColumns (nextColumns (columnSum d L) L) L) L 5 = 15 ∨
     nextColumns (nextColumns (nextColumns (columnSum d L) L) L) L 5 = 16 ∨
     nextColumns (nextColumns (nextColumns (columnSum d L) L) L) L 5 = 17) := by
  have hfull := ElevenSixFourteenSixthCoupling.actual196_six_fourteen_future_sixth
    t d L hd hL hp hcU hcT hcR
  have hfullCopy := hfull
  obtain ⟨hhead,_hUB6,_hUB5,_hTL5,_hTL6,_hTB5,_hRL5,_hRL6,_hRB5,
    _hT5,_hR5,_hQ5,_hTB6,_hRB6,hLower,hUpper⟩ := hfull
  let u := columnSum d L
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  have hu0 : carry u L = 0 := hcU
  have ht0 : carry T L = 0 := hcT
  have hr0 : carry R L = 0 := hcR
  have hq1 : carry Q L = 1 := hcQ
  have hs0 : carry (nextColumns Q L) (L+1) = 0 := hcS
  have hz0 : carry (nextColumns (nextColumns Q L) (L+1)) (L+1) = 0 := hcZ
  change [Q 0,Q 1,Q 2,Q 3,Q 4] = [11,2,7,16,17] at hhead
  change 14 ≤ Q 5 at hLower
  change Q 5 ≤ 17 at hUpper
  have hnot14 : Q 5 ≠ 14 := by
    intro h14
    have wu : nextWidth u L = L := by simp [nextWidth,hu0]
    have wt : nextWidth T L = L := by simp [nextWidth,ht0]
    have wr : nextWidth R L = L := by simp [nextWidth,hr0]
    have hstate : iterPairs u L 3 = (L,Q) := by
      simp only [iterPairs,wu]
      change (nextWidth (nextColumns T L) (nextWidth T L),
        nextColumns (nextColumns T L) (nextWidth T L)) = (L,Q)
      rw [wt]
      change (nextWidth R L,Q) = (L,Q)
      rw [wr]
    obtain ⟨qd,hqd,hqcols⟩ := iterPairs_representation
      (orbit 196 t) d u L 3 hd (fun _ _ => rfl)
    rw [hstate] at hqd hqcols
    change Canonical (orbit (orbit 196 t) 3) qd L at hqd
    change (∀ i, i < L → columnSum qd L i = Q i) at hqcols
    have hqdActual : Canonical (orbit 196 (t+3)) qd L := by
      rw [LychrelCertificates.orbit_add]
      exact hqd
    have hcarry := carry_congr_upto (columnSum qd L) Q L hqcols
      L (Nat.le_refl L)
    have hqdGrowth : carry (columnSum qd L) L = 1 := hcarry.trans hq1
    have hext : extended (columnSum qd L) L = extended Q L :=
      funext (extended_congr_upto (columnSum qd L) Q L hqcols)
    have hnext : nextColumns (columnSum qd L) L = nextColumns Q L := by
      funext i
      simp [nextColumns,hqdGrowth,hq1,hext]
    have hsCanonical : carry (nextColumns (columnSum qd L) L) (L+1) = 0 := by
      rw [hnext]
      exact hs0
    have hzCanonical :
        carry (nextColumns (nextColumns (columnSum qd L) L) (L+1)) (L+1) = 0 := by
      rw [hnext]
      exact hz0
    have hQprefix : [Q 0,Q 1,Q 2,Q 3,Q 4,Q 5] = [11,2,7,16,17,14] := by
      have happ := congrArg (fun w : List Nat => w ++ [Q 5]) hhead
      change [Q 0,Q 1,Q 2,Q 3,Q 4,Q 5] = [11,2,7,16,17,Q 5] at happ
      simpa only [h14] using happ
    have hCanonicalPrefix :
        [columnSum qd L 0,columnSum qd L 1,columnSum qd L 2,
          columnSum qd L 3,columnSum qd L 4,columnSum qd L 5] = [11,2,7,16,17,14] := by
      rw [hqcols 0 (by omega),hqcols 1 (by omega),hqcols 2 (by omega),
        hqcols 3 (by omega),hqcols 4 (by omega),hqcols 5 (by omega)]
      exact hQprefix
    have hnot := Q1127161714FourStepObstruction.numeric_fourth_not_palindrome
      (orbit 196 (t+3)) qd L hqdActual hL hqdGrowth hsCanonical hzCanonical hCanonicalPrefix
    have htime : orbit (orbit 196 (t+3)) 4 = orbit 196 (t+7) := by
      simpa only [Nat.add_assoc] using
        (LychrelCertificates.orbit_add 196 (t+3) 4).symm
    apply hnot
    simpa only [htime] using hpal
  refine ⟨hfullCopy,?_⟩
  change Q 5 = 15 ∨ Q 5 = 16 ∨ Q 5 = 17
  omega

#print axioms actual196_palindrome_seventh_sixth_cases
end P196.Direct196Nongrowth.ElevenSixFourteenSeventhPalindrome
