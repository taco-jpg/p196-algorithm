import P196.Actual196NongrowthAdjacency.Incoming10176FourthCuts

/-!
A concrete future obstruction for the remaining incoming10176 fourth17
branch: the same physical fifth coefficient cannot be18.
This does not reprove any earlier7114 inverse or fifth classification.
Source-only until strict compilation, replay and complete type audits.
-/
namespace P196.Actual196NongrowthAdjacency.Incoming10176SeventeenFifth

open Lychrel196 DecimalDigits FoldedDecimal
open Incoming10176Fourth Incoming10176FourthCuts

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem incoming10176_seventeen_fifth_ne_eighteen
    (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 3 ≤ L)
    (hg : carry q L = 1)
    (h0 : carry (nextColumns q L) (L+1) = 0)
    (h1 : carry (nextColumns (nextColumns q L) (L+1)) (L+1) = 0)
    (hsmall : ∀ i, i < L+1 →
      nextColumns (nextColumns (nextColumns q L) (L+1)) (L+1) i ≤ 9)
    (hq0 : q 0 = 10) (hq1 : q 1 = 17) (hq2 : q 2 = 6)
    (hq3 : q 3 = 17) (hs9 : nextColumns q L 1 = 9) :
    q 4 ≠ 18 := by
  let s := nextColumns q L
  change carry s (L+1) = 0 at h0
  change carry (nextColumns s (L+1)) (L+1) = 0 at h1
  change (∀ i, i < L+1 →
    nextColumns (nextColumns s (L+1)) (L+1) i ≤ 9) at hsmall
  change s 1 = 9 at hs9
  have hf : FourthConsequence q s L :=
    incoming10176_fourth q L ha hL hg h0 h1 hsmall hq0 hq1 hq2 hs9
  have hcuts : FourthCuts q s L :=
    fourth_cuts_of_consequence q L ha hg hq0 hq1 hq2 hf
  have hL5 : 5 ≤ L := hf.1
  have hs : Admissible (L+1) s := by
    have h := NormalizationBridge.admissible_next q L ha
    simpa only [nextWidth, hg, Nat.one_ne_zero, if_false] using h
  have hadj : Compatible (s 3) (s 4) :=
    two_nongrowth_profile_adjacent s (L+1) hs.2.2.1 hs.2.2.2.1
      h0 h1 hsmall 3 (by omega)
  have hs3 : s 3 = 14 := by
    rcases hf.2.2.1 with h8 | h9 | h17 | h18
    · have hx := h8.1
      omega
    · have hx := h9.1
      omega
    · exact h17.2
    · have hx := h18.1
      omega
  have hlo4 : carry q 4 = 1 := by
    change (q 3 + carry q 3) / 10 = 1
    simpa only [hq3, hcuts.2.1] using (show (17 + 0) / 10 = 1 from rfl)
  intro heighteen
  have hnextbound := carry_bounded q L ha.2.2.1 (L-1-4) (by omega)
  have hguard := (folded_carry_transition q L 4 (by omega) ha.2.2.2.1).2
  rw [heighteen] at hguard
  have hhigh : carry q (L-4) = 1 := by omega
  have hdelay := folded_delay_update q L 3 (by omega) ha.2.2.2.1
  rw [show L-1-3 = L-4 by omega, hq3, hhigh] at hdelay
  have hdelay8 : extended q L (L-4) = 8 := hdelay
  have hs4 : s 4 = 17 := by
    have h := folded_emission_overflow q L 4 (by omega) hg
    rw [heighteen, hlo4, hdelay8] at h
    exact h
  exact (by decide : ¬ Compatible 14 17)
    (by simpa only [hs3, hs4] using hadj)

theorem canonical_incoming10176_seventeen_fifth_ne_eighteen
    (n : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical n d L) (hL : 3 ≤ L)
    (hg : carry (columnSum d L) L = 1)
    (h0 : carry (nextColumns (columnSum d L) L) (L+1) = 0)
    (h1 : carry (nextColumns (nextColumns (columnSum d L) L) (L+1)) (L+1) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns (columnSum d L) L)
      (L+1)) (L+1)) (L+1) = 0)
    (hpal : Palindrome (step (step (step (step n)))))
    (hq0 : columnSum d L 0 = 10)
    (hq1 : columnSum d L 1 = 17)
    (hq2 : columnSum d L 2 = 6)
    (hq3 : columnSum d L 3 = 17)
    (hs9 : nextColumns (columnSum d L) L 1 = 9) :
    columnSum d L 4 ≠ 18 := by
  have hc : Canonical (step n) (extended (columnSum d L) L) (L+1) :=
    canonical_next_overflow n d L hcan hg
  have hqnext : nextColumns (columnSum d L) L =
      columnSum (extended (columnSum d L) L) (L+1) := by
    funext i
    simp only [nextColumns, hg, Nat.one_ne_zero, if_false]
  have hsmall := canonical_three_nongrowth_small (step n)
    (extended (columnSum d L) L) (L+1) hc
    (by simpa only [hqnext] using h0)
    (by simpa only [hqnext] using h1)
    (by simpa only [hqnext] using h2) hpal
  exact incoming10176_seventeen_fifth_ne_eighteen (columnSum d L) L
    (NormalizationBridge.canonical_admissible n d L hcan) hL hg h0 h1
    (by simpa only [hqnext] using hsmall) hq0 hq1 hq2 hq3 hs9

theorem actual196_incoming10176_seventeen_fifth_ne_eighteen
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical (orbit 196 t) d L) (hL : 3 ≤ L)
    (hg : carry (columnSum d L) L = 1)
    (h0 : carry (nextColumns (columnSum d L) L) (L+1) = 0)
    (h1 : carry (nextColumns (nextColumns (columnSum d L) L) (L+1)) (L+1) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns (columnSum d L) L)
      (L+1)) (L+1)) (L+1) = 0)
    (hpal : Palindrome (orbit 196 (t+4)))
    (hq0 : columnSum d L 0 = 10)
    (hq1 : columnSum d L 1 = 17)
    (hq2 : columnSum d L 2 = 6)
    (hq3 : columnSum d L 3 = 17)
    (hs9 : nextColumns (columnSum d L) L 1 = 9) :
    columnSum d L 4 ≠ 18 := by
  apply canonical_incoming10176_seventeen_fifth_ne_eighteen (orbit 196 t) d L
    hcan hL hg h0 h1 h2 ?_ hq0 hq1 hq2 hq3 hs9
  simpa only [show t+4 = (((t+1)+1)+1)+1 by omega, orbit] using hpal

#print axioms incoming10176_seventeen_fifth_ne_eighteen
#print axioms canonical_incoming10176_seventeen_fifth_ne_eighteen
#print axioms actual196_incoming10176_seventeen_fifth_ne_eighteen

end P196.Actual196NongrowthAdjacency.Incoming10176SeventeenFifth
