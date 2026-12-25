import P196.Direct196Nongrowth.FutureSixLowSeventh

/-!
At width thirteen, the six initial heads below and center ten determine the
entire paired word by reflection. Its polynomial value is the SAME numeric
successor, not the value of the supplied starting integer.
-/
namespace P196.Direct196Nongrowth.TenEightOldestWidthThirteen
open DecimalDigits FoldedDecimal Lychrel196 SevenColumnProjection
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

def oldestHeads : List (List Nat) :=
  [[10,2,8,5,5,8],
   [10,2,8,5,5,17],
   [10,11,8,5,5,8],
   [10,11,8,5,5,17],
   [10,11,8,5,14,8],
   [10,11,8,5,14,17]]

private def reflectedThirteen (p : List Nat) (i : Nat) : Nat :=
  if i < 6 then p[i]! else if i = 6 then 10 else p[12-i]!

private theorem checked_residues :
    oldestHeads.all (fun p =>
      decide (value (reflectedThirteen p) 13 % 11 ≠ 0)) = true := by
  decide

private theorem prefix_six_values
    (q : Nat → Nat) (p : List Nat)
    (hp : wordPrefix q 6 = p) :
    ∀ i : Nat, i < 6 → q i = p[i]! := by
  intro i hi
  have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by
    omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact congrArg (fun xs : List Nat => xs[0]!) hp
  · exact congrArg (fun xs : List Nat => xs[1]!) hp
  · exact congrArg (fun xs : List Nat => xs[2]!) hp
  · exact congrArg (fun xs : List Nat => xs[3]!) hp
  · exact congrArg (fun xs : List Nat => xs[4]!) hp
  · exact congrArg (fun xs : List Nat => xs[5]!) hp

private theorem columns_reflected_thirteen
    (d : Nat → Nat) (p : List Nat)
    (hprefix : wordPrefix (columnSum d 13) 6 = p)
    (hcenter : columnSum d 13 6 = 10) :
    ∀ i : Nat, i < 13 →
      columnSum d 13 i = reflectedThirteen p i := by
  have hsix := prefix_six_values (columnSum d 13) p hprefix
  intro i hi
  by_cases hsmall : i < 6
  · simpa only [reflectedThirteen, if_pos hsmall] using hsix i hsmall
  · by_cases hmiddle : i = 6
    · subst i
      change columnSum d 13 6 = 10
      exact hcenter
    · rw [reflectedThirteen, if_neg hsmall, if_neg hmiddle]
      have hmirror : 12 - i < 6 := by omega
      exact (columnSum_symmetric d 13 i hi).trans (hsix (12-i) hmirror)

/-- The residue belongs to the actual successor of the SAME canonical row. -/
theorem canonical_step_mod_eleven_ne_zero
    (n : Nat) (d : Nat → Nat) (hd : Canonical n d 13)
    (p : List Nat) (hp : p ∈ oldestHeads)
    (hprefix : wordPrefix (columnSum d 13) 6 = p)
    (hcenter : columnSum d 13 6 = 10) :
    step n % 11 ≠ 0 := by
  have hnonzero : value (reflectedThirteen p) 13 % 11 ≠ 0 :=
    of_decide_eq_true ((List.all_eq_true.mp checked_residues) p hp)
  have hrep := columns_reflected_thirteen d p hprefix hcenter
  have hstep := step_eq_word_value n d (reflectedThirteen p) 13 hd hrep
  rw [hstep]
  exact hnonzero

/-- At age five, the next row is already in the accepted uniform mod-eleven
regime. No future clock, palindrome, or mod-three premise is needed. -/
theorem numeric_after_five_no_oldest_thirteen
    (n t : Nat) (hn : 0 < n) (ht : 5 ≤ t)
    (d : Nat → Nat) (hd : Canonical (orbit n t) d 13)
    (p : List Nat) (hp : p ∈ oldestHeads)
    (hprefix : wordPrefix (columnSum d 13) 6 = p)
    (hcenter : columnSum d 13 6 = 10) :
    False := by
  have hnonzero := canonical_step_mod_eleven_ne_zero
    (orbit n t) d hd p hp hprefix hcenter
  have hzero := AstraModular.orbit_mod11_eq_zero_of_six_le n (t+1) hn
    (by omega : 6 ≤ t+1)
  change step (orbit n t) % 11 = 0 at hzero
  exact hnonzero hzero

#print axioms canonical_step_mod_eleven_ne_zero
#print axioms numeric_after_five_no_oldest_thirteen
end P196.Direct196Nongrowth.TenEightOldestWidthThirteen
