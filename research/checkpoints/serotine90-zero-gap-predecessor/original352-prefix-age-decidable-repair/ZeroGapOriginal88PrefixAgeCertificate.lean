import P196Research82.Source35OriginalRowIdentification

/-!
SOURCE_ONLY_UNCOMPILED.
The finite computation covers exactly actual196 indices 0 through 96.
Its complete digit table is checked by ordinary kernel decide; no native
evaluation, external result, or custom axiom is used as a proof.
The full original eighteen callers are unchanged, including free u17c.
The canonical transport and uniqueness lift are copied literally from the
separate preparation source 278cb26abfb5baf00d0a4c7dba432c46b482ce8b.
The selected row-identification dependency is the separately reviewed
820f9161294eb2400dc804a1ec668f3666795492 replacement.
This is a finite profile-age result, not a resolution of the 196 conjecture.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapOriginal88PrefixAgeCertificate

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open P196Research82.Source35OriginalRowIdentification

set_option autoImplicit false
set_option Elab.async false

/-- The finite exclusion for every supplied canonical representation. -/
def EarlyHeadFourExclusion : Prop :=
  ∀ (n : Fin 97) (d : Nat → Nat) (L : Nat),
    Canonical (orbit 196 n.val) d L →
    4 ≤ L →
    wordPrefix (columnSum d L) 4 ≠ [10,4,4,12]

/-- A finite, decidable representation of the required computation.
The rows must provide all digits, not merely the four observed columns. -/
def EarlyHeadFourWordCertificate (rows : Fin 97 → List Nat) : Prop :=
  ∀ n : Fin 97,
    0 < (rows n).length ∧
    (∀ j : Fin (rows n).length, (rows n).getD j.val 0 ≤ 9) ∧
    0 < (rows n).getD ((rows n).length - 1) 0 ∧
    value (fun j => (rows n).getD j 0) (rows n).length = orbit 196 n.val ∧
    ((rows n).length < 4 ∨
      wordPrefix
        (columnSum (fun j => (rows n).getD j 0) (rows n).length) 4 ≠
          [10,4,4,12])

private theorem early_word_certificate_implies_exclusion
    (rows : Fin 97 → List Nat)
    (hCertificate : EarlyHeadFourWordCertificate rows) :
    EarlyHeadFourExclusion := by
  intro n d L hd hL
  obtain ⟨hPositive, hBounded, hLeading, hValue, hMismatch⟩ :=
    hCertificate n
  have hRow : Canonical (orbit 196 n.val)
      (fun j => (rows n).getD j 0) (rows n).length := by
    exact ⟨hPositive, fun j hj => hBounded ⟨j, hj⟩, hLeading, hValue⟩
  obtain ⟨hWidth, hDigits⟩ :=
    SevenColumnKernel.PalindromeBridge.canonical_unique hd hRow
  subst L
  have hColumns : ∀ j, j < (rows n).length →
      columnSum d (rows n).length j =
        columnSum (fun k => (rows n).getD k 0) (rows n).length j := by
    intro j hj
    have hRef : (rows n).length - 1 - j < (rows n).length := by omega
    simp only [columnSum, reflected, hDigits j hj,
      hDigits ((rows n).length - 1 - j) hRef]
  rcases hMismatch with hShort | hDifferent
  · omega
  · intro hPrefix
    apply hDifferent
    change [columnSum (fun j => (rows n).getD j 0) (rows n).length 0,
      columnSum (fun j => (rows n).getD j 0) (rows n).length 1,
      columnSum (fun j => (rows n).getD j 0) (rows n).length 2,
      columnSum (fun j => (rows n).getD j 0) (rows n).length 3] =
        [10,4,4,12]
    rw [← hColumns 0 (by omega), ← hColumns 1 (by omega),
      ← hColumns 2 (by omega), ← hColumns 3 (by omega)]
    exact hPrefix

private theorem original88_retained_target_canonical_preparation
    (t K e13 f13 u17c v17c w17c H17c : Nat)
    (x13 p14c q15c r16c a17c : Nat → Nat)
    (hK : 28 ≤ K)
    (hRows : DonorNongrowingRows t ((K-1)-1) x13 p14c q15c r16c a17c
      u17c v17c w17c H17c)
    (he : e13 ≤ 1)
    (hPrefix : wordPrefix (columnSum x13 ((K-1)-1)) 6 =
      [10,4,4,12,2+9*e13,8+9*f13])
    (hwOne : w17c = 1) :
    DonorNongrowingRows t ((K-1)-1) x13 p14c q15c r16c a17c
      u17c v17c w17c H17c ∧
    e13 ≤ 1 ∧
    wordPrefix (columnSum x13 ((K-1)-1)) 6 =
      [10,4,4,12,2+9*e13,8+9*f13] ∧
    w17c = 1 ∧
    Canonical (orbit 196 ((t-14)+1)) x13 ((K-1)-1) ∧
    4 ≤ (K-1)-1 ∧
    wordPrefix (columnSum x13 ((K-1)-1)) 4 = [10,4,4,12] ∧
    (97 ≤ (t-14)+1 → 110 ≤ t) := by
  have hRoom : 4 ≤ (K-1)-1 := by omega
  have hRowsCopy := hRows
  obtain ⟨hp, hpNG, _hpWidth, _hpHead, _hpLow, _hpHigh,
    hpDigits, _hRemainingRows⟩ := hRowsCopy
  have hComputed := canonical_next_no_overflow
    (orbit 196 (t-14)) p14c ((K-1)-1) hp hpNG
  have hx : Canonical (orbit 196 ((t-14)+1)) x13 ((K-1)-1) := by
    refine ⟨hComputed.1, ?_, ?_, ?_⟩
    · intro j hj
      rw [← hpDigits j hj]
      exact hComputed.2.1 j hj
    · rw [← hpDigits (((K-1)-1)-1) (by omega)]
      exact hComputed.2.2.1
    · calc
        value x13 ((K-1)-1) =
            value (output (columnSum p14c ((K-1)-1))) ((K-1)-1) :=
          (value_congr (output (columnSum p14c ((K-1)-1))) x13
            ((K-1)-1) hpDigits).symm
        _ = step (orbit 196 (t-14)) := hComputed.2.2.2
        _ = orbit 196 ((t-14)+1) := rfl
  have hSix := hPrefix
  change [columnSum x13 ((K-1)-1) 0, columnSum x13 ((K-1)-1) 1,
    columnSum x13 ((K-1)-1) 2, columnSum x13 ((K-1)-1) 3,
    columnSum x13 ((K-1)-1) 4, columnSum x13 ((K-1)-1) 5] =
      [10,4,4,12,2+9*e13,8+9*f13] at hSix
  have h0 := (List.cons.inj hSix).1
  have h1 := (List.cons.inj (List.cons.inj hSix).2).1
  have h2 := (List.cons.inj (List.cons.inj (List.cons.inj hSix).2).2).1
  have h3 := (List.cons.inj
    (List.cons.inj (List.cons.inj (List.cons.inj hSix).2).2).2).1
  have hFour : wordPrefix (columnSum x13 ((K-1)-1)) 4 = [10,4,4,12] := by
    change [columnSum x13 ((K-1)-1) 0, columnSum x13 ((K-1)-1) 1,
      columnSum x13 ((K-1)-1) 2, columnSum x13 ((K-1)-1) 3] = [10,4,4,12]
    rw [h0, h1, h2, h3]
  exact ⟨hRows, he, hPrefix, hwOne, hx, hRoom, hFour, by intro hClock; omega⟩

/-- Exact low-to-high decimal digits at times 0 through 96. -/
def earlyDigitRows : List (List Nat) :=
  [
    [6,9,1], -- time 0
    [7,8,8], -- time 1
    [5,7,6,1], -- time 2
    [6,3,4,7], -- time 3
    [3,8,7,3,1], -- time 4
    [4,1,5,2,5], -- time 5
    [9,3,0,4,9], -- time 6
    [8,8,0,7,8,1], -- time 7
    [9,6,8,7,6,0,1], -- time 8
    [0,7,4,5,5,7,0,1], -- time 9
    [1,7,1,1,1,2,8,1], -- time 10
    [2,5,4,2,2,3,5,3], -- time 11
    [5,0,8,4,4,7,0,6], -- time 12
    [1,1,5,9,8,5,1,1,1], -- time 13
    [2,2,6,4,7,5,7,2,2], -- time 14
    [4,4,3,0,5,0,4,5,4], -- time 15
    [8,9,7,0,0,1,7,9,8], -- time 16
    [6,9,5,2,0,1,4,9,7,1], -- time 17
    [7,6,5,7,1,1,6,4,7,8], -- time 18
    [5,4,0,4,3,2,3,0,4,6,1], -- time 19
    [6,0,5,4,6,4,6,4,4,0,7], -- time 20
    [3,1,9,8,2,9,2,9,9,0,3,1], -- time 21
    [4,4,9,7,2,2,2,2,8,0,5,4], -- time 22
    [8,9,9,5,5,4,4,4,5,0,0,9], -- time 23
    [7,0,0,1,0,9,8,9,0,0,0,8,1], -- time 24
    [8,8,0,1,0,8,7,9,1,1,0,8,8], -- time 25
    [6,7,1,2,1,7,5,8,2,2,0,6,7,1], -- time 26
    [7,4,8,2,3,9,3,4,0,4,2,7,4,8], -- time 27
    [5,9,5,5,7,9,7,7,9,7,4,5,9,5,1], -- time 28
    [6,4,5,1,2,7,7,5,7,7,2,1,5,5,7], -- time 29
    [3,0,1,3,4,4,5,1,5,5,5,2,0,0,4,1], -- time 30
    [4,4,1,3,6,9,0,7,6,0,0,7,3,1,4,4], -- time 31
    [8,8,2,6,3,0,1,3,4,1,9,3,7,2,8,8], -- time 32
    [6,7,5,3,7,9,2,7,7,2,9,6,3,5,6,7,1], -- time 33
    [7,4,2,9,0,6,2,0,5,0,2,6,1,9,1,5,8], -- time 34
    [5,0,4,8,2,2,5,0,0,1,4,2,2,8,4,9,5,1], -- time 35
    [6,5,3,3,1,5,7,4,1,1,4,7,4,0,3,4,6,6], -- time 36
    [2,2,8,6,1,9,4,9,2,2,8,4,0,2,6,7,1,3,1], -- time 37
    [3,5,9,3,8,1,5,3,1,5,0,4,5,1,8,3,0,6,3], -- time 38
    [6,1,0,7,6,3,0,8,1,0,2,7,0,3,6,7,9,1,7], -- time 39
    [3,3,9,4,3,7,0,5,4,0,3,5,1,6,2,5,0,3,3,1], -- time 40
    [4,6,2,5,8,9,6,6,9,3,3,9,6,6,9,8,4,2,7,4], -- time 41
    [8,3,5,9,6,9,3,3,9,7,6,8,3,3,9,7,0,5,3,9], -- time 42
    [7,7,0,0,4,9,7,6,7,4,4,8,7,6,8,4,0,1,7,7,1], -- time 43
    [8,4,8,1,4,3,6,3,5,3,9,2,5,3,6,4,5,1,7,4,9], -- time 44
    [7,9,5,3,9,7,2,7,0,6,8,6,0,7,2,8,9,2,5,9,7,1], -- time 45
    [8,6,5,9,1,7,1,0,8,6,4,5,7,7,9,0,7,2,9,4,7,9], -- time 46
    [7,4,0,9,4,4,2,9,5,4,0,0,4,6,0,2,4,4,8,0,4,8,1], -- time 47
    [8,2,5,9,2,9,6,1,6,0,5,0,4,0,6,1,7,8,2,0,5,2,9], -- time 48
    [7,5,0,0,5,7,4,3,2,1,9,0,9,0,2,3,3,8,5,9,0,5,7,1], -- time 49
    [8,2,6,0,4,3,3,7,5,3,9,9,9,9,3,5,6,2,3,5,1,5,2,9], -- time 50
    [7,5,1,2,9,6,5,3,1,7,8,9,9,9,7,0,4,6,6,9,1,1,5,7,1], -- time 51
    [8,2,7,3,0,6,2,0,6,7,5,9,9,9,6,8,5,9,1,6,1,4,6,2,9], -- time 52
    [7,5,3,8,1,2,4,9,1,6,2,9,9,9,2,6,2,0,4,2,2,7,3,5,7,1], -- time 53
    [8,2,9,1,9,4,6,3,2,8,8,1,9,9,2,9,8,1,3,7,4,8,1,9,2,9], -- time 54
    [7,5,8,3,7,9,3,7,3,6,8,4,8,9,4,7,7,4,6,3,9,7,3,8,5,7,1], -- time 55
    [8,2,4,2,1,7,3,1,0,1,6,2,3,9,3,2,6,1,0,1,3,7,1,2,4,3,9], -- time 56
    [7,6,8,4,2,4,7,2,0,2,2,5,6,8,7,4,2,3,0,2,6,4,3,4,8,5,7,1], -- time 57
    [8,3,4,3,7,7,1,9,2,2,5,7,0,6,6,1,8,5,2,2,8,1,8,6,2,4,4,9], -- time 58
    [7,8,8,5,3,6,3,7,5,4,0,6,2,2,3,2,5,1,5,4,7,3,5,4,6,8,7,7,1], -- time 59
    [8,5,6,4,0,1,9,0,3,9,5,7,7,4,6,4,7,7,5,8,2,1,9,0,0,4,6,6,9], -- time 60
    [7,2,3,9,0,1,8,2,5,7,1,5,5,9,2,9,4,5,1,8,6,1,8,2,0,8,2,2,8,1], -- time 61
    [8,0,6,1,9,1,0,1,7,3,0,7,0,4,2,2,4,1,7,9,3,7,0,1,2,8,1,6,0,9], -- time 62
    [7,1,2,3,7,4,1,1,4,7,9,4,2,8,4,4,8,1,4,0,7,4,2,1,3,7,3,2,1,7,1], -- time 63
    [8,8,3,5,0,2,5,2,6,1,7,5,6,9,2,9,2,0,7,4,6,2,7,2,4,1,1,6,3,8,8], -- time 64
    [6,7,7,1,2,3,9,4,3,4,3,0,4,0,5,8,5,9,3,0,4,4,3,5,9,3,1,1,7,6,7,1], -- time 65
    [7,4,4,9,3,4,2,4,9,7,7,4,4,3,4,4,4,5,4,4,4,7,7,8,3,3,5,3,8,3,5,8], -- time 66
    [5,0,8,7,7,9,5,7,7,5,5,9,8,7,9,8,8,9,7,8,8,4,5,8,8,5,9,6,7,8,9,5,1], -- time 67
    [6,5,7,6,5,6,5,3,6,4,1,4,7,6,7,8,7,8,7,6,7,4,1,4,6,3,5,6,5,6,8,6,6], -- time 68
    [2,2,6,3,1,3,1,7,2,9,2,8,4,3,5,7,5,7,5,3,5,9,2,8,2,7,0,3,1,3,6,2,3,1], -- time 69
    [3,5,8,9,4,4,4,7,9,1,1,1,4,9,8,2,3,3,3,9,8,3,1,1,2,0,8,4,4,4,9,8,5,3], -- time 70
    [6,0,7,9,9,8,8,5,0,4,2,2,7,7,8,6,6,6,5,7,8,8,2,2,3,9,5,9,8,8,8,7,1,7], -- time 71
    [3,2,4,8,8,7,8,1,0,8,4,4,5,6,6,2,3,3,2,6,6,6,5,4,7,9,0,8,7,8,8,5,2,3,1], -- time 72
    [4,5,6,3,7,6,6,0,1,7,2,9,0,3,3,9,5,6,5,8,2,3,1,9,1,8,1,9,5,6,7,4,7,5,4], -- time 73
    [8,0,4,8,4,3,2,0,3,5,4,8,2,6,5,7,1,3,1,8,6,6,1,8,4,5,3,9,1,3,5,8,3,1,9], -- time 74
    [7,2,7,6,0,7,3,9,6,0,9,6,4,2,2,6,3,6,2,5,2,3,4,6,9,0,7,9,3,6,9,6,8,1,7,1], -- time 75
    [8,9,8,4,7,6,0,3,6,8,9,5,1,7,5,8,8,8,8,8,8,5,6,0,6,0,8,5,3,0,7,7,4,9,9,8], -- time 76
    [6,9,8,9,4,4,1,6,1,7,0,2,2,3,1,7,7,7,7,7,7,1,4,2,1,0,7,2,7,0,3,5,9,7,9,7,1], -- time 77
    [7,6,8,7,4,0,5,6,8,9,7,2,3,5,5,8,4,5,5,5,5,9,5,5,3,2,7,9,8,6,4,9,3,7,8,7,8], -- time 78
    [5,4,7,5,8,9,9,2,7,9,5,5,6,0,1,8,0,1,1,1,0,8,1,1,7,4,4,9,7,3,0,0,8,4,7,4,6,1], -- time 79
    [6,0,2,3,3,8,0,3,0,7,5,0,1,8,2,9,8,1,2,2,1,8,9,2,7,0,0,5,7,1,3,9,7,3,3,2,1,7], -- time 80
    [3,2,4,6,6,5,0,7,1,4,1,1,1,5,5,8,7,3,4,4,2,6,9,5,5,2,0,0,5,2,6,9,5,7,6,4,1,3,1], -- time 81
    [4,5,5,0,3,3,6,6,8,6,6,1,1,7,0,4,7,0,7,8,6,9,6,4,1,8,1,1,6,6,7,6,6,2,3,1,6,5,4], -- time 82
    [8,0,2,2,6,5,2,3,6,3,3,3,2,5,2,8,3,0,4,7,4,0,4,9,1,5,3,2,2,3,6,3,3,6,6,1,1,1,9], -- time 83
    [7,2,3,3,2,2,6,6,2,7,5,5,5,0,4,7,8,0,8,4,9,0,7,7,4,0,6,5,5,6,2,7,5,1,3,4,3,1,7,1], -- time 84
    [8,9,4,6,6,5,7,1,0,0,2,1,1,7,4,1,6,8,8,3,4,9,7,5,2,5,6,0,1,2,0,0,2,8,5,6,6,4,9,8], -- time 85
    [6,9,9,2,3,1,6,4,0,0,4,2,1,3,0,4,1,6,8,8,7,7,6,2,4,9,3,2,2,4,0,0,3,5,1,3,3,9,8,7,1], -- time 86
    [7,6,8,2,7,4,7,9,3,0,4,6,3,5,3,3,6,8,4,6,5,6,5,9,5,3,4,5,3,6,4,0,3,9,7,4,6,1,8,7,8], -- time 87
    [5,4,7,4,3,9,4,9,7,0,8,2,7,0,8,6,1,8,0,3,1,3,0,8,2,7,7,0,7,2,9,0,6,8,5,9,3,4,6,4,6,1], -- time 88
    [6,0,2,1,8,2,4,5,6,7,8,1,0,8,8,3,9,0,9,3,4,4,3,8,0,9,3,9,7,9,1,9,6,5,5,4,3,8,0,2,1,7], -- time 89
    [3,2,4,1,6,6,8,0,2,4,8,3,9,5,8,7,8,1,7,7,8,8,6,7,1,8,7,7,6,0,3,7,4,2,1,9,5,6,2,4,1,3,1], -- time 90
    [4,5,5,5,8,2,4,0,4,6,2,1,3,6,4,5,6,0,9,4,5,7,5,5,9,9,5,5,5,6,2,1,3,7,3,9,3,3,9,5,5,5,4], -- time 91
    [8,0,1,1,8,6,7,9,7,3,6,2,5,2,0,1,2,0,9,0,1,5,1,0,9,0,2,1,0,3,6,2,5,3,8,9,7,5,7,1,1,1,9], -- time 92
    [7,2,2,2,5,2,5,9,6,7,1,5,1,6,0,2,4,0,8,1,2,0,3,0,8,1,4,2,0,5,1,5,1,7,5,9,5,2,6,3,2,1,7,1], -- time 93
    [8,9,3,4,8,8,7,4,6,3,9,6,6,7,5,2,6,4,9,9,2,3,3,2,9,9,4,6,2,5,7,6,6,8,2,6,5,8,8,8,4,3,9,8], -- time 94
    [6,9,7,8,6,7,6,0,3,6,7,3,3,5,1,5,2,9,8,9,5,6,6,4,8,9,9,2,5,0,5,3,3,8,6,2,0,6,7,7,9,6,8,7,1], -- time 95
    [7,6,6,5,6,5,4,7,3,8,3,2,7,8,6,5,7,1,8,9,4,1,3,1,4,9,8,2,8,5,6,8,6,1,4,9,3,6,3,5,6,5,6,7,8] -- time 96
  ]

def earlyDigits (n : Fin 97) : List Nat := earlyDigitRows.getD n.val []

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem actual196_early_head_four_word_certificate :
    EarlyHeadFourWordCertificate earlyDigits := by
  unfold EarlyHeadFourWordCertificate
  decide

theorem actual196_ten_four_four_twelve_prefix_time_ge97
    (n : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 n) d L)
    (hL : 4 ≤ L)
    (hPrefix : wordPrefix (columnSum d L) 4 = [10,4,4,12]) :
    97 ≤ n := by
  by_cases hEarly : n < 97
  · have hExcluded := early_word_certificate_implies_exclusion
      earlyDigits actual196_early_head_four_word_certificate
      ⟨n, hEarly⟩ d L hd hL
    exact False.elim (hExcluded hPrefix)
  · omega

theorem original88_retained_head_four_forces_late_time
    (t K e13 f13 u17c v17c w17c H17c : Nat)
    (x13 p14c q15c r16c a17c : Nat → Nat)
    (hK : 28 ≤ K)
    (hRows : DonorNongrowingRows t ((K-1)-1) x13 p14c q15c r16c a17c
      u17c v17c w17c H17c)
    (he : e13 ≤ 1)
    (hPrefix : wordPrefix (columnSum x13 ((K-1)-1)) 6 =
      [10,4,4,12,2+9*e13,8+9*f13])
    (hwOne : w17c = 1) :
    DonorNongrowingRows t ((K-1)-1) x13 p14c q15c r16c a17c
      u17c v17c w17c H17c ∧
    e13 ≤ 1 ∧
    wordPrefix (columnSum x13 ((K-1)-1)) 6 =
      [10,4,4,12,2+9*e13,8+9*f13] ∧
    w17c = 1 ∧
    Canonical (orbit 196 ((t-14)+1)) x13 ((K-1)-1) ∧
    4 ≤ (K-1)-1 ∧
    wordPrefix (columnSum x13 ((K-1)-1)) 4 = [10,4,4,12] ∧
    (97 ≤ (t-14)+1 → 110 ≤ t) ∧
    97 ≤ (t-14)+1 ∧
    110 ≤ t := by
  have hPrepared := original88_retained_target_canonical_preparation
    t K e13 f13 u17c v17c w17c H17c x13 p14c q15c r16c a17c
    hK hRows he hPrefix hwOne
  obtain ⟨hRowsRetained, heRetained, hPrefixRetained, hwRetained,
    hx, hRoom, hFour, hTimeTransport⟩ := hPrepared
  have hLate := actual196_ten_four_four_twelve_prefix_time_ge97
    ((t-14)+1) x13 ((K-1)-1) hx hRoom hFour
  exact ⟨hRowsRetained, heRetained, hPrefixRetained, hwRetained,
    hx, hRoom, hFour, hTimeTransport, hLate, hTimeTransport hLate⟩

#print axioms actual196_early_head_four_word_certificate
#print axioms actual196_ten_four_four_twelve_prefix_time_ge97
#print axioms original88_retained_head_four_forces_late_time

end P196.Actual196NongrowthAdjacency.ZeroGapOriginal88PrefixAgeCertificate
