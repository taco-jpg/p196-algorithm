import P196Research13.BDeltaOneExactValue
import P196.Drafts.Agent1CeilhalfVerification.PairWeights

/-!
Source-only formalization of researcher57's symmetric four-column middle.
The general residue identity retains both the zero and nonzero cases.
The predecessor is the supplied canonical row. The conclusion concerns
the actual successor orbit value; no carry or palindrome premise is added.
Native verification belongs to the researcher's coordinated component scope.
-/
namespace P196Research70.BWideCFourResidue

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Overflow Direct196Overflow.ZeroGapBValue
open P196Research13.BDeltaOneFullWord P196Research13.BDeltaOneExactValue

set_option autoImplicit false
set_option Elab.async false

private theorem symmetric_four_middle_word
    (q : Nat → Nat) (r : Nat) (w : List Nat) (a b : Nat)
    (hlen : w.length = r)
    (hs : ∀ i, i < 2 * r + 4 → q i = q (2 * r + 4 - 1 - i))
    (hp : wordPrefix q r = w)
    (h0 : q r = a) (h1 : q (r + 1) = b) :
    wordPrefix q (2 * r + 4) = w ++ ([a, b, b, a] ++ w.reverse) := by
  have h2 : q (r + 2) = b := by
    have h := hs (r + 2) (by omega)
    rw [show 2 * r + 4 - 1 - (r + 2) = r + 1 by omega] at h
    exact h.trans h1
  have h3 : q (r + 3) = a := by
    have h := hs (r + 3) (by omega)
    rw [show 2 * r + 4 - 1 - (r + 3) = r by omega] at h
    exact h.trans h0
  apply List.ext_getElem
  · simp only [prefix_length, List.length_append, List.length_reverse,
      List.length_cons, List.length_nil, hlen]
    omega
  · intro i hi hj
    have hi' : i < 2 * r + 4 := by simpa only [prefix_length] using hi
    have he : (wordPrefix q (2 * r + 4)).getD i 0 =
        (w ++ ([a, b, b, a] ++ w.reverse)).getD i 0 := by
      rw [← ZeroGapBWhole.prefix_value q (2 * r + 4)
        (wordPrefix q (2 * r + 4)) rfl i hi']
      change q i = (w ++ (a :: b :: b :: a :: w.reverse)).getD i 0
      by_cases hlo : i < r
      · have hleft : (w ++ (a :: b :: b :: a :: w.reverse)).getD i 0 =
            w.getD i 0 := by
          simp only [List.getD_eq_getElem?_getD,
            List.getElem?_append_left (show i < w.length by omega)]
        rw [hleft]
        exact ZeroGapBWhole.prefix_value q r w hp i hlo
      · have hright : (w ++ (a :: b :: b :: a :: w.reverse)).getD i 0 =
            (a :: b :: b :: a :: w.reverse).getD (i - r) 0 := by
          simp only [List.getD_eq_getElem?_getD,
            List.getElem?_append_right (show w.length ≤ i by omega), hlen]
        rw [hright]
        by_cases hmid : i < r + 4
        · have hcases : i = r ∨ i = r + 1 ∨ i = r + 2 ∨ i = r + 3 := by omega
          rcases hcases with h | h | h | h
          · subst i
            simpa only [Nat.sub_self] using h0
          · subst i
            rw [show r + 1 - r = 1 by omega]
            exact h1
          · subst i
            rw [show r + 2 - r = 2 by omega]
            exact h2
          · subst i
            rw [show r + 3 - r = 3 by omega]
            exact h3
        · rw [show i - r = (i - r - 4) + 4 by omega]
          change q i = w.reverse.getD (i - r - 4) 0
          have hreverse : w.reverse.getD (i - r - 4) 0 =
              w.getD (r - 1 - (i - r - 4)) 0 := by
            simp only [List.getD_eq_getElem?_getD,
              List.getElem?_reverse (show i - r - 4 < w.length by omega), hlen]
          rw [hreverse,
            show r - 1 - (i - r - 4) = 2 * r + 4 - 1 - i by omega]
          exact (hs i hi').trans
            (ZeroGapBWhole.prefix_value q r w hp (2 * r + 4 - 1 - i) (by omega))
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem hj, Option.getD_some] using he

/-- The supplied canonical predecessor with a symmetric four-column middle
[a,b,b,a] determines the actual successor residue, without new witnesses. -/
theorem actual196_cfour_middle_mod_nine
    (t L m : Nat) (e : Nat → Nat) (a b : Nat) (ht : 0 < t)
    (hL : L = 2 * (m + 4) + 4)
    (hcan : Canonical (orbit 196 (t - 1)) e L)
    (hp : wordPrefix (columnSum e L) (m + 4) = ZeroGapB.source m)
    (h0 : columnSum e L (m + 4) = a)
    (h1 : columnSum e L (m + 4 + 1) = b) :
    orbit 196 t % 9 = (8 + 2 * (a + b)) % 9 := by
  have hs : ∀ i, i < 2 * (m + 4) + 4 →
      columnSum e L i = columnSum e L (2 * (m + 4) + 4 - 1 - i) := by
    intro i hi
    simpa only [hL] using columnSum_symmetric e L i (by omega)
  have hfull := symmetric_four_middle_word (columnSum e L) (m + 4)
    (ZeroGapB.source m) a b (source_length m) hs hp h0 h1
  have hreverse : (ZeroGapB.source m).reverse = ZeroGapB.source m := by
    simp [ZeroGapB.source, List.reverse_append, List.append_assoc]
  rw [hreverse, ← hL] at hfull
  have hstep := step_eq_word_value (orbit 196 (t - 1)) e
    (columnSum e L) L hcan (fun _ _ => rfl)
  change orbit 196 ((t - 1) + 1) = value (columnSum e L) L at hstep
  have htime : (t - 1) + 1 = t := by omega
  rw [htime] at hstep
  have hword : orbit 196 t =
      wordValue (ZeroGapB.source m ++ ([a, b, b, a] ++ ZeroGapB.source m)) := by
    rw [← hfull, wordValue_prefix]
    exact hstep
  have hsource : wordValue (ZeroGapB.source m) =
      66 * 10 ^ (m + 2) + 55 := by
    rw [← hp, wordValue_prefix]
    exact source_value (columnSum e L) m hp
  have hpow (i : Nat) : 10 ^ i % 9 = 1 := by
    have hrem : i % 1 = 0 := by omega
    calc
      10 ^ i % 9 = 10 ^ (i % 1) % 9 :=
        ExactLengthResidues.pow_mod_reduce_period 10 9 1 i (by decide)
      _ = 10 ^ 0 % 9 := congrArg (fun j : Nat => 10 ^ j % 9) hrem
      _ = 1 := rfl
  have hsourceMod : wordValue (ZeroGapB.source m) % 9 = 4 := by
    rw [hsource]
    simp [Nat.add_mod, Nat.mul_mod, hpow]
  have hnil : wordValue [] = 0 := rfl
  have hmiddle : wordValue [a, b, b, a] = 1001 * a + 110 * b := by
    simp only [wordValue_cons, hnil]
    omega
  have hmiddleMod : wordValue [a, b, b, a] % 9 = (2 * (a + b)) % 9 := by
    rw [hmiddle]
    omega
  rw [hword, wordValue_append, wordValue_append]
  simp only [Nat.add_mod, Nat.mul_mod, hpow, hsourceMod, hmiddleMod,
    Nat.one_mul, Nat.mod_mod]
  omega

/-- The original nonzero c=4 statement is retained as an exact specialization. -/
theorem actual196_cfour_nonzero_middle_mod_nine
    (t L m : Nat) (e : Nat → Nat) (ht : 0 < t)
    (hL : L = 2 * (m + 4) + 4)
    (hcan : Canonical (orbit 196 (t - 1)) e L)
    (hp : wordPrefix (columnSum e L) (m + 4) = ZeroGapB.source m)
    (h0 : columnSum e L (m + 4) = 5)
    (h1 : columnSum e L (m + 4 + 1) = 15) :
    orbit 196 t % 9 = 3 := by
  simpa using actual196_cfour_middle_mod_nine t L m e 5 15 ht hL hcan hp h0 h1

/-- The same supplied predecessor with a zero four-column middle gives residue8. -/
theorem actual196_cfour_zero_middle_mod_nine
    (t L m : Nat) (e : Nat → Nat) (ht : 0 < t)
    (hL : L = 2 * (m + 4) + 4)
    (hcan : Canonical (orbit 196 (t - 1)) e L)
    (hp : wordPrefix (columnSum e L) (m + 4) = ZeroGapB.source m)
    (h0 : columnSum e L (m + 4) = 0)
    (h1 : columnSum e L (m + 4 + 1) = 0) :
    orbit 196 t % 9 = 8 := by
  simpa using actual196_cfour_middle_mod_nine t L m e 0 0 ht hL hcan hp h0 h1

#print axioms actual196_cfour_middle_mod_nine
#print axioms actual196_cfour_nonzero_middle_mod_nine
#print axioms actual196_cfour_zero_middle_mod_nine

end P196Research70.BWideCFourResidue
