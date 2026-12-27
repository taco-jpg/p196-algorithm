import P196.Actual196AZeroEarlierClock

/-!
Three further genuine predecessors of the oldest [9,9,11] row.
The first new step preserves width.  Its two actual branches are
[4,9,15] and [4,14,15], with distinct correlated carry ports.
The next two steps preserve their common canonical witnesses and every
ordinary next-column link.  The existing W3 invariant forces growth
in the [2,7,7] branch; no new invariant or automaton is constructed.

The four private prefix/port/emission helpers below are verbatim reuse
from Actual196AZeroEarlierClock.  Its three port/emission helpers are
the attributed accepted AOddSourceHistory bodies.
No remaining branch or actual196 orbit is excluded by this source.
-/

namespace Actual196AZeroEarlierInverse

open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth
open OverflowCarryNormalization NormalizationBridge CarryHistory
open SevenColumnProjection Direct196Overflow

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def SeventhPorts (q : Nat → Nat) (L : Nat) : Prop :=
  q 0 = 4 ∧ q 2 = 15 ∧
    DecimalDigits.carry q 1 = 0 ∧ DecimalDigits.carry q 3 = 1 ∧
    DecimalDigits.carry q (L - 1) = 1 ∧
    DecimalDigits.carry q (L - 2) = 1 ∧
    ((q 1 = 9 ∧ DecimalDigits.carry q 2 = 0 ∧
        DecimalDigits.carry q (L - 3) = 1) ∨
     (q 1 = 14 ∧ DecimalDigits.carry q 2 = 1 ∧
        DecimalDigits.carry q (L - 3) = 0))

def eighthGrowth (j : Nat) : Nat := if j = 1 then 1 else 0

def ninthGrowth (j : Nat) : Nat := if j = 2 then 1 else 0

def seventhSecond (j : Nat) : Nat := if j = 2 then 14 else 9

def EighthPrefix (j : Nat) (q : Nat → Nat) : Prop :=
  match j with
  | 0 => q 0 = 2 ∧ q 1 = 4 ∧ q 2 = 17
  | 1 => q 0 = 13 ∧ q 1 = 5 ∧ q 2 = 9
  | _ => q 0 = 2 ∧ q 1 = 7 ∧ q 2 = 7

def NinthPrefix (j : Nat) (q : Nat → Nat) : Prop :=
  match j with
  | 0 => q 0 = 1 ∧ q 1 = 2 ∧ q 2 = 8
  | 1 => q 0 = 6 ∧ q 1 = 12 ∧ q 2 = 14
  | _ => q 0 = 11 ∧ q 1 = 5 ∧ (q 2 = 2 ∨ q 2 = 11)

private theorem prefix_three (q : Nat → Nat) :
    wordPrefix q 3 = [q 0,q 1,q 2] := by
  rw [wordPrefix_eq_range_map]
  rfl

private theorem actual_ports (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 3 ≤ L) :
    DecimalDigits.carry q 1 = q 0 / 10 ∧
      DecimalDigits.carry q 2 = (q 1 + DecimalDigits.carry q 1) / 10 ∧
      DecimalDigits.carry q 3 = (q 2 + DecimalDigits.carry q 2) / 10 ∧
      DecimalDigits.carry q L =
        (q 0 + DecimalDigits.carry q (L - 1)) / 10 ∧
      DecimalDigits.carry q (L - 1) =
        (q 1 + DecimalDigits.carry q (L - 2)) / 10 ∧
      DecimalDigits.carry q (L - 2) =
        (q 2 + DecimalDigits.carry q (L - 3)) / 10 := by
  have hp0 := (folded_carry_transition q L 0 ha.1 ha.2.2.2.1).2
  have hp1 := (folded_carry_transition q L 1 (by omega) ha.2.2.2.1).2
  have hp2 := (folded_carry_transition q L 2 (by omega) ha.2.2.2.1).2
  simp only [Nat.sub_zero] at hp0
  rw [show L - 1 - 1 = L - 2 by omega] at hp1
  rw [show L - 1 - 2 = L - 3 by omega] at hp2
  refine ⟨?_,rfl,rfl,hp0,hp1,hp2⟩
  change (q 0 + 0) / 10 = q 0 / 10
  rw [Nat.add_zero]

private theorem zero_emissions (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 3 ≤ L)
    (hg : DecimalDigits.carry q L = 0) :
    nextColumns q L 0 + 10 * DecimalDigits.carry q 1 =
        2 * q 0 + DecimalDigits.carry q (L - 1) ∧
      nextColumns q L 1 + 10 *
          (DecimalDigits.carry q 2 + DecimalDigits.carry q (L - 1)) =
        2 * q 1 + DecimalDigits.carry q 1 + DecimalDigits.carry q (L - 2) ∧
      nextColumns q L 2 + 10 *
          (DecimalDigits.carry q 3 + DecimalDigits.carry q (L - 2)) =
        2 * q 2 + DecimalDigits.carry q 2 + DecimalDigits.carry q (L - 3) := by
  have h0 := next_column_no_overflow q L 0 ha.1 ha.2.2.2.1 hg
  have h1 := next_column_no_overflow q L 1 (by omega) ha.2.2.2.1 hg
  have h2 := next_column_no_overflow q L 2 (by omega) ha.2.2.2.1 hg
  have hc0 : DecimalDigits.carry q 0 = 0 := rfl
  simp only [Nat.zero_add,Nat.sub_zero,hg,hc0,Nat.add_zero] at h0
  simp only [Nat.reduceAdd,show L - 1 - 1 = L - 2 by omega] at h1
  simp only [Nat.reduceAdd,show L - 1 - 2 = L - 3 by omega] at h2
  exact ⟨h0,h1,h2⟩

private theorem one_emissions (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 3 ≤ L)
    (hg : DecimalDigits.carry q L = 1) :
    nextColumns q L 0 + 10 * DecimalDigits.carry q 1 = q 0 + 1 ∧
      nextColumns q L 1 + 10 * (DecimalDigits.carry q 2 + 1) =
        q 1 + q 0 + DecimalDigits.carry q 1 + DecimalDigits.carry q (L - 1) ∧
      nextColumns q L 2 + 10 *
          (DecimalDigits.carry q 3 + DecimalDigits.carry q (L - 1)) =
        q 2 + q 1 + DecimalDigits.carry q 2 + DecimalDigits.carry q (L - 2) := by
  have h0 := next_column_overflow_outer q L ha.1 hg
  have h1 := next_column_overflow_interior q L 1 (by decide) (by omega)
    ha.2.2.2.1 hg
  have h2 := next_column_overflow_interior q L 2 (by decide) (by omega)
    ha.2.2.2.1 hg
  simp only [Nat.reduceAdd,Nat.reduceSub,
    show L - 1 + 1 = L by omega,hg] at h1
  simp only [Nat.reduceAdd,Nat.reduceSub,
    show L - 2 + 1 = L - 1 by omega] at h2
  exact ⟨h0,h1,h2⟩

private theorem eighth_congr (j : Nat) (p q : Nat → Nat)
    (h : ∀ i, i < 3 → p i = q i) :
    EighthPrefix j p ↔ EighthPrefix j q := by
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  simp only [EighthPrefix,h0,h1,h2]

private theorem growth_bounds (j : Nat) :
    eighthGrowth j ≤ 1 ∧ ninthGrowth j ≤ 1 := by
  constructor
  · unfold eighthGrowth
    split <;> omega
  · unfold ninthGrowth
    split <;> omega

private theorem width_from_carry (q : Nat → Nat) (K L g : Nat)
    (hg : DecimalDigits.carry q K = g) (hgb : g ≤ 1)
    (hwidth : nextWidth q K = L) : K = L - g := by
  have hcases : g = 0 ∨ g = 1 := by omega
  rcases hcases with h0 | h1
  · rw [h0] at hg ⊢
    simpa only [nextWidth,hg,if_true,Nat.sub_zero] using hwidth
  · rw [h1] at hg ⊢
    simp only [nextWidth,hg,Nat.one_ne_zero,if_false] at hwidth
    omega

private theorem forced_seventh (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 3 ≤ L)
    (hp : wordPrefix (nextColumns q L) 3 = [9,9,11]) :
    DecimalDigits.carry q L = 0 ∧ SeventhPorts q L := by
  obtain ⟨hl1,hl2,hl3,hr0,hr1,hr2⟩ := actual_ports q L ha hL
  have hpos := ha.2.1
  have hq0 := ha.2.2.1 0 ha.1
  have hq1 := ha.2.2.1 1 (by omega)
  have hq2 := ha.2.2.1 2 (by omega)
  have hb0 := DecimalDigits.carry_bounded q L ha.2.2.1 L (Nat.le_refl L)
  have hlb1 := DecimalDigits.carry_bounded q L ha.2.2.1 1 (by omega)
  have hlb2 := DecimalDigits.carry_bounded q L ha.2.2.1 2 (by omega)
  have hlb3 := DecimalDigits.carry_bounded q L ha.2.2.1 3 hL
  have hrb1 := DecimalDigits.carry_bounded q L ha.2.2.1 (L - 1) (by omega)
  have hrb2 := DecimalDigits.carry_bounded q L ha.2.2.1 (L - 2) (by omega)
  have hrb3 := DecimalDigits.carry_bounded q L ha.2.2.1 (L - 3) (by omega)
  have hv : nextColumns q L 0 = 9 ∧ nextColumns q L 1 = 9 ∧
      nextColumns q L 2 = 11 := by
    refine ⟨?_,?_,?_⟩
    · simpa using ZeroGapBWhole.prefix_value (nextColumns q L) 3 [9,9,11]
        hp 0 (by decide)
    · simpa using ZeroGapBWhole.prefix_value (nextColumns q L) 3 [9,9,11]
        hp 1 (by decide)
    · simpa using ZeroGapBWhole.prefix_value (nextColumns q L) 3 [9,9,11]
        hp 2 (by decide)
  by_cases hg : DecimalDigits.carry q L = 0
  · obtain ⟨he0,he1,he2⟩ := zero_emissions q L ha hL hg
    have hq1cases : q 1 = 9 ∨ q 1 = 14 := by omega
    refine ⟨hg,?_⟩
    unfold SeventhPorts
    rcases hq1cases with h9 | h14
    · refine ⟨?_,?_,?_,?_,?_,?_,Or.inl ⟨h9,?_,?_⟩⟩ <;> omega
    · refine ⟨?_,?_,?_,?_,?_,?_,Or.inr ⟨h14,?_,?_⟩⟩ <;> omega
  · have hone : DecimalDigits.carry q L = 1 := by omega
    obtain ⟨he0,he1,he2⟩ := one_emissions q L ha hL hone
    exfalso
    rcases (show DecimalDigits.carry q 1 = 0 ∨
      DecimalDigits.carry q 1 = 1 by omega) with hbit1 | hbit1 <;>
      rcases (show DecimalDigits.carry q 2 = 0 ∨
        DecimalDigits.carry q 2 = 1 by omega) with hbit2 | hbit2 <;>
      rcases (show DecimalDigits.carry q 3 = 0 ∨
        DecimalDigits.carry q 3 = 1 by omega) with hbit3 | hbit3 <;>
      omega

private theorem forced_eighth (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 3 ≤ L)
    (hp0 : nextColumns q L 0 = 4)
    (hp1 : nextColumns q L 1 = 9 ∨ nextColumns q L 1 = 14)
    (hp2 : nextColumns q L 2 = 15) :
    ∃ j : Nat, j ≤ 2 ∧ nextColumns q L 1 = seventhSecond j ∧
      DecimalDigits.carry q L = eighthGrowth j ∧ EighthPrefix j q := by
  obtain ⟨hl1,hl2,hl3,hr0,hr1,hr2⟩ := actual_ports q L ha hL
  have hpos := ha.2.1
  have hq0 := ha.2.2.1 0 ha.1
  have hq1 := ha.2.2.1 1 (by omega)
  have hq2 := ha.2.2.1 2 (by omega)
  have hb0 := DecimalDigits.carry_bounded q L ha.2.2.1 L (Nat.le_refl L)
  have hlb1 := DecimalDigits.carry_bounded q L ha.2.2.1 1 (by omega)
  have hlb2 := DecimalDigits.carry_bounded q L ha.2.2.1 2 (by omega)
  have hlb3 := DecimalDigits.carry_bounded q L ha.2.2.1 3 hL
  have hrb1 := DecimalDigits.carry_bounded q L ha.2.2.1 (L - 1) (by omega)
  have hrb2 := DecimalDigits.carry_bounded q L ha.2.2.1 (L - 2) (by omega)
  have hrb3 := DecimalDigits.carry_bounded q L ha.2.2.1 (L - 3) (by omega)
  by_cases hg : DecimalDigits.carry q L = 0
  · obtain ⟨he0,he1,he2⟩ := zero_emissions q L ha hL hg
    rcases hp1 with h9 | h14
    · refine ⟨0,by decide,?_,?_,?_⟩
      · exact h9
      · exact hg
      · change q 0 = 2 ∧ q 1 = 4 ∧ q 2 = 17
        omega
    · refine ⟨2,by decide,?_,?_,?_⟩
      · exact h14
      · exact hg
      · change q 0 = 2 ∧ q 1 = 7 ∧ q 2 = 7
        omega
  · have hone : DecimalDigits.carry q L = 1 := by omega
    obtain ⟨he0,he1,he2⟩ := one_emissions q L ha hL hone
    have h9 : nextColumns q L 1 = 9 := by
      rcases hp1 with h9 | h14
      · exact h9
      · omega
    refine ⟨1,by decide,?_,?_,?_⟩
    · exact h9
    · exact hone
    · change q 0 = 13 ∧ q 1 = 5 ∧ q 2 = 9
      rcases (show DecimalDigits.carry q 1 = 0 ∨
        DecimalDigits.carry q 1 = 1 by omega) with hbit1 | hbit1 <;>
        rcases (show DecimalDigits.carry q 2 = 0 ∨
          DecimalDigits.carry q 2 = 1 by omega) with hbit2 | hbit2 <;>
        rcases (show DecimalDigits.carry q 3 = 0 ∨
          DecimalDigits.carry q 3 = 1 by omega) with hbit3 | hbit3 <;>
        omega

/-- Three literal lookups in the existing accepted tree. -/
private theorem excluded_ninth_prefixes :
    Agent124.CodeCert.lookupC Agent124.FwdW3.fset
      (SevenColumn.Certificate.wordCode [1,3,13]) = none ∧
    Agent124.CodeCert.lookupC Agent124.FwdW3.fset
      (SevenColumn.Certificate.wordCode [11,14,2]) = none ∧
    Agent124.CodeCert.lookupC Agent124.FwdW3.fset
      (SevenColumn.Certificate.wordCode [11,14,11]) = none := by
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

private theorem member_not_word (q : Nat → Nat) (w : List Nat)
    (hm : Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix q 3))
    (hn : Agent124.CodeCert.lookupC Agent124.FwdW3.fset
      (SevenColumn.Certificate.wordCode w) = none) :
    wordPrefix q 3 ≠ w := by
  intro hp
  unfold Agent124.Forward.Mem at hm
  rw [hp,hn] at hm
  exact Bool.false_ne_true hm

private theorem forced_ninth (q : Nat → Nat) (L j : Nat)
    (ha : Admissible L q) (hL : 3 ≤ L) (hj : j ≤ 2)
    (hp : EighthPrefix j (nextColumns q L))
    (hm : Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix q 3)) :
    DecimalDigits.carry q L = ninthGrowth j ∧ NinthPrefix j q := by
  obtain ⟨hl1,hl2,hl3,hr0,hr1,hr2⟩ := actual_ports q L ha hL
  have hpos := ha.2.1
  have hq0 := ha.2.2.1 0 ha.1
  have hq1 := ha.2.2.1 1 (by omega)
  have hq2 := ha.2.2.1 2 (by omega)
  have hb0 := DecimalDigits.carry_bounded q L ha.2.2.1 L (Nat.le_refl L)
  have hlb1 := DecimalDigits.carry_bounded q L ha.2.2.1 1 (by omega)
  have hlb2 := DecimalDigits.carry_bounded q L ha.2.2.1 2 (by omega)
  have hlb3 := DecimalDigits.carry_bounded q L ha.2.2.1 3 hL
  have hrb1 := DecimalDigits.carry_bounded q L ha.2.2.1 (L - 1) (by omega)
  have hrb2 := DecimalDigits.carry_bounded q L ha.2.2.1 (L - 2) (by omega)
  have hrb3 := DecimalDigits.carry_bounded q L ha.2.2.1 (L - 3) (by omega)
  have hcases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  by_cases hg : DecimalDigits.carry q L = 0
  · obtain ⟨he0,he1,he2⟩ := zero_emissions q L ha hL hg
    rcases hcases with rfl | rfl | rfl
    · change nextColumns q L 0 = 2 ∧ nextColumns q L 1 = 4 ∧
        nextColumns q L 2 = 17 at hp
      refine ⟨hg,?_⟩
      change q 0 = 1 ∧ q 1 = 2 ∧ q 2 = 8
      omega
    · change nextColumns q L 0 = 13 ∧ nextColumns q L 1 = 5 ∧
        nextColumns q L 2 = 9 at hp
      refine ⟨hg,?_⟩
      change q 0 = 6 ∧ q 1 = 12 ∧ q 2 = 14
      omega
    · change nextColumns q L 0 = 2 ∧ nextColumns q L 1 = 7 ∧
        nextColumns q L 2 = 7 at hp
      have hv : q 0 = 1 ∧ q 1 = 3 ∧ q 2 = 13 := by omega
      have hbad := member_not_word q [1,3,13] hm excluded_ninth_prefixes.1
      exact False.elim (hbad (by rw [prefix_three,hv.1,hv.2.1,hv.2.2]))
  · have hone : DecimalDigits.carry q L = 1 := by omega
    obtain ⟨he0,he1,he2⟩ := one_emissions q L ha hL hone
    rcases hcases with rfl | rfl | rfl
    · change nextColumns q L 0 = 2 ∧ nextColumns q L 1 = 4 ∧
        nextColumns q L 2 = 17 at hp
      exfalso
      rcases (show DecimalDigits.carry q 1 = 0 ∨
        DecimalDigits.carry q 1 = 1 by omega) with hbit1 | hbit1 <;>
        rcases (show DecimalDigits.carry q 2 = 0 ∨
          DecimalDigits.carry q 2 = 1 by omega) with hbit2 | hbit2 <;>
        rcases (show DecimalDigits.carry q 3 = 0 ∨
          DecimalDigits.carry q 3 = 1 by omega) with hbit3 | hbit3 <;>
        omega
    · change nextColumns q L 0 = 13 ∧ nextColumns q L 1 = 5 ∧
        nextColumns q L 2 = 9 at hp
      exfalso
      omega
    · change nextColumns q L 0 = 2 ∧ nextColumns q L 1 = 7 ∧
        nextColumns q L 2 = 7 at hp
      have hv : q 0 = 11 ∧ (q 1 = 5 ∨ q 1 = 14) ∧
          (q 2 = 2 ∨ q 2 = 11) := by
        rcases (show DecimalDigits.carry q 1 = 0 ∨
          DecimalDigits.carry q 1 = 1 by omega) with hbit1 | hbit1 <;>
          rcases (show DecimalDigits.carry q 2 = 0 ∨
            DecimalDigits.carry q 2 = 1 by omega) with hbit2 | hbit2 <;>
          rcases (show DecimalDigits.carry q 3 = 0 ∨
            DecimalDigits.carry q 3 = 1 by omega) with hbit3 | hbit3 <;>
          omega
      have h5 : q 1 = 5 := by
        rcases hv.2.1 with h5 | h14
        · exact h5
        · rcases hv.2.2 with h2 | h11
          · have hbad := member_not_word q [11,14,2] hm
              excluded_ninth_prefixes.2.1
            exact False.elim (hbad (by rw [prefix_three,hv.1,h14,h2]))
          · have hbad := member_not_word q [11,14,11] hm
              excluded_ninth_prefixes.2.2
            exact False.elim (hbad (by rw [prefix_three,hv.1,h14,h11]))
      refine ⟨hone,?_⟩
      change q 0 = 11 ∧ q 1 = 5 ∧ (q 2 = 2 ∨ q 2 = 11)
      exact ⟨hv.1,h5,hv.2.2⟩

private theorem previous_seventh (t L : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hL : 4 ≤ L)
    (hcan : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [9,9,11]) :
    ∃ e : Nat → Nat,
      Canonical (orbit 196 (t - 1)) e L ∧
      DecimalDigits.carry (columnSum e L) L = 0 ∧
      SeventhPorts (columnSum e L) L ∧
      (∀ i, i < L → nextColumns (columnSum e L) L i = columnSum d L i) := by
  obtain ⟨e,K,he,hW,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hcan
  let q := columnSum e K
  change nextWidth q K = L at hW
  change (∀ i, i < L → nextColumns q K i = columnSum d L i) at hcols
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hmax := Agent124.PrefixK.nextWidth_le_succ q K
  have hK : 3 ≤ K := by omega
  have heq : wordPrefix (nextColumns q K) 3 = wordPrefix (columnSum d L) 3 := by
    simp only [prefix_three]
    rw [hcols 0 (by omega),hcols 1 (by omega),hcols 2 (by omega)]
  obtain ⟨hg,hprefix⟩ := forced_seventh q K ha hK (heq.trans hp)
  have hKL : K = L := by simpa [nextWidth,hg] using hW
  subst K
  exact ⟨e,he,hg,hprefix,hcols⟩

private theorem previous_eighth (t L : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hL : 4 ≤ L)
    (hcan : Canonical (orbit 196 t) d L)
    (hp : SeventhPorts (columnSum d L) L) :
    ∃ j : Nat, ∃ e : Nat → Nat, j ≤ 2 ∧
      Canonical (orbit 196 (t - 1)) e (L - eighthGrowth j) ∧
      columnSum d L 1 = seventhSecond j ∧
      DecimalDigits.carry (columnSum e (L - eighthGrowth j))
        (L - eighthGrowth j) = eighthGrowth j ∧
      EighthPrefix j (columnSum e (L - eighthGrowth j)) ∧
      (∀ i, i < L →
        nextColumns (columnSum e (L - eighthGrowth j))
          (L - eighthGrowth j) i = columnSum d L i) := by
  obtain ⟨e,K,he,hW,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hcan
  let q := columnSum e K
  change nextWidth q K = L at hW
  change (∀ i, i < L → nextColumns q K i = columnSum d L i) at hcols
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hmax := Agent124.PrefixK.nextWidth_le_succ q K
  have hK : 3 ≤ K := by omega
  obtain ⟨h0,h2,_hl1,_hl3,_hr1,_hr2,hsecond⟩ := hp
  have hp1 : nextColumns q K 1 = 9 ∨ nextColumns q K 1 = 14 := by
    rw [hcols 1 (by omega)]
    rcases hsecond with h9 | h14
    · exact Or.inl h9.1
    · exact Or.inr h14.1
  obtain ⟨j,hj,hs,hg,hprefix⟩ :=
    forced_eighth q K ha hK
      ((hcols 0 (by omega)).trans h0) hp1 ((hcols 2 (by omega)).trans h2)
  have hsecond' : columnSum d L 1 = seventhSecond j :=
    (hcols 1 (by omega)).symm.trans hs
  have hKL := width_from_carry q K L (eighthGrowth j) hg (growth_bounds j).1 hW
  subst K
  exact ⟨j,e,hj,he,hsecond',hg,hprefix,hcols⟩

private theorem previous_ninth (t L j : Nat) (d : Nat → Nat)
    (ht : 101 ≤ t) (hL : 4 ≤ L) (hj : j ≤ 2)
    (hcan : Canonical (orbit 196 t) d L)
    (hp : EighthPrefix j (columnSum d L)) :
    ∃ e : Nat → Nat,
      Canonical (orbit 196 (t - 1)) e (L - ninthGrowth j) ∧
      DecimalDigits.carry (columnSum e (L - ninthGrowth j))
        (L - ninthGrowth j) = ninthGrowth j ∧
      NinthPrefix j (columnSum e (L - ninthGrowth j)) ∧
      (∀ i, i < L →
        nextColumns (columnSum e (L - ninthGrowth j))
          (L - ninthGrowth j) i = columnSum d L i) := by
  obtain ⟨e,K,he,hW,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hcan
  let q := columnSum e K
  change nextWidth q K = L at hW
  change (∀ i, i < L → nextColumns q K i = columnSum d L i) at hcols
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hmax := Agent124.PrefixK.nextWidth_le_succ q K
  have hK : 3 ≤ K := by omega
  have hnext : EighthPrefix j (nextColumns q K) :=
    (eighth_congr j (nextColumns q K) (columnSum d L)
      (fun i hi => hcols i (by omega))).mpr hp
  have hm : Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix q 3) :=
    (ForwardPrefix.late_prefix_mem (t - 1) K e he (by omega)).2
  obtain ⟨hg,hprefix⟩ := forced_ninth q K j ha hK hj hnext hm
  have hKL := width_from_carry q K L (ninthGrowth j) hg (growth_bounds j).2 hW
  subst K
  exact ⟨e,he,hg,hprefix,hcols⟩

/-- Three genuine predecessor rows.  A single tag keeps both inverse
choices, their widths and their final carries correlated. -/
def ThreeBeforeNineNine (t L : Nat) (d : Nat → Nat) : Prop :=
  ∃ j : Nat, ∃ e1 e2 e3 : Nat → Nat, j ≤ 2 ∧
    Canonical (orbit 196 (t - 1)) e1 L ∧
    Canonical (orbit 196 (t - 2)) e2 (L - eighthGrowth j) ∧
    Canonical (orbit 196 (t - 3)) e3
      (L - eighthGrowth j - ninthGrowth j) ∧
    DecimalDigits.carry (columnSum e1 L) L = 0 ∧
    SeventhPorts (columnSum e1 L) L ∧
    columnSum e1 L 1 = seventhSecond j ∧
    DecimalDigits.carry (columnSum e2 (L - eighthGrowth j))
      (L - eighthGrowth j) = eighthGrowth j ∧
    EighthPrefix j (columnSum e2 (L - eighthGrowth j)) ∧
    DecimalDigits.carry
      (columnSum e3 (L - eighthGrowth j - ninthGrowth j))
      (L - eighthGrowth j - ninthGrowth j) = ninthGrowth j ∧
    NinthPrefix j (columnSum e3 (L - eighthGrowth j - ninthGrowth j)) ∧
    (∀ i, i < L → nextColumns (columnSum e1 L) L i = columnSum d L i) ∧
    (∀ i, i < L →
      nextColumns (columnSum e2 (L - eighthGrowth j))
        (L - eighthGrowth j) i = columnSum e1 L i) ∧
    (∀ i, i < L - eighthGrowth j →
      nextColumns (columnSum e3 (L - eighthGrowth j - ninthGrowth j))
        (L - eighthGrowth j - ninthGrowth j) i =
          columnSum e2 (L - eighthGrowth j) i)

/-- All three predecessors are canonical words of the actual 196 orbit.
The branch j=2 necessarily has a shorter overflowing ninth source,
using three exclusions already supplied by the W3 invariant. -/
theorem actual_three_before_nine_nine (t L : Nat) (d : Nat → Nat)
    (ht : 103 ≤ t) (hL : 5 ≤ L)
    (hcan : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [9,9,11]) :
    ThreeBeforeNineNine t L d := by
  obtain ⟨e1,he1,hc1,hp1,hs1⟩ :=
    previous_seventh t L d (by omega) (by omega) hcan hp
  obtain ⟨j,e2,hj,he2,hsecond,hc2,hp2,hs2⟩ :=
    previous_eighth (t - 1) L e1 (by omega) (by omega) he1 hp1
  rw [show (t - 1) - 1 = t - 2 by omega] at he2
  have hgrowth := (growth_bounds j).1
  obtain ⟨e3,he3,hc3,hp3,hs3⟩ :=
    previous_ninth (t - 2) (L - eighthGrowth j) j e2
      (by omega) (by omega) hj he2 hp2
  rw [show (t - 2) - 1 = t - 3 by omega] at he3
  exact ⟨j,e1,e2,e3,hj,he1,he2,he3,hc1,hp1,hsecond,hc2,hp2,hc3,hp3,
    hs1,hs2,hs3⟩

/-- Extend the existing same-row six-step clock.  The new oldest input
is the canonical time-(t-6) witness extracted from that clock itself;
its three earlier rows remain joined by every ordinary column link. -/
theorem actual_nine_earlier (t L : Nat) (d : Nat → Nat)
    (ht : 109 ≤ t) (hL : 7 ≤ L)
    (hcan : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [16,9,9]) :
    Actual196AZeroEarlierClock.SixEarlier t L d ∧
      ∃ e6 : Nat → Nat,
        Canonical (orbit 196 (t - 6)) e6 (L - 2) ∧
        Actual196AZeroEarlierClock.StagePrefix 6 (columnSum e6 (L - 2)) ∧
        ThreeBeforeNineNine (t - 6) (L - 2) e6 := by
  have hclock := Actual196AZeroEarlierClock.actual_six_earlier
    t L d (by omega) (by omega) hcan hp
  have hcopy := hclock
  obtain ⟨_e1,_e2,_e3,_e4,_e5,e6,_he1,_he2,_he3,_he4,_he5,he6,
    _hc1,_hc2,_hc3,_hc4,_hc5,_hc6,_hp1,_hp2,_hp3,_hp4,_hp5,hp6,
    _hs1,_hs2,_hs3,_hs4,_hs5,_hs6⟩ := hcopy
  have hprefix : wordPrefix (columnSum e6 (L - 2)) 3 = [9,9,11] := by
    change columnSum e6 (L - 2) 0 = 9 ∧
      columnSum e6 (L - 2) 1 = 9 ∧ columnSum e6 (L - 2) 2 = 11 at hp6
    rw [prefix_three,hp6.1,hp6.2.1,hp6.2.2]
  exact ⟨hclock,e6,he6,hp6,actual_three_before_nine_nine
    (t - 6) (L - 2) e6 (by omega) (by omega) he6 hprefix⟩

private theorem forced_overflow_outer_one (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 3 ≤ L)
    (hp : nextColumns q L 0 = 1) :
    DecimalDigits.carry q L = 1 := by
  obtain ⟨hl1,_hl2,_hl3,hr0,_hr1,_hr2⟩ := actual_ports q L ha hL
  have hpos := ha.2.1
  have hb := DecimalDigits.carry_bounded q L ha.2.2.1 L (Nat.le_refl L)
  by_cases hg : DecimalDigits.carry q L = 0
  · have he := (zero_emissions q L ha hL hg).1
    exfalso
    omega
  · omega

private theorem source_width_le_next (q : Nat → Nat) (K : Nat) :
    K ≤ nextWidth q K := by
  unfold nextWidth
  split <;> omega

private theorem actual_four_before_width_drop (t L : Nat) (d : Nat → Nat)
    (ht : 104 ≤ t) (hL : 6 ≤ L)
    (hcan : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [9,9,11]) :
    ∃ e : Nat → Nat, ∃ K : Nat,
      Canonical (orbit 196 (t - 4)) e K ∧ K ≤ L - 1 := by
  have hthree := actual_three_before_nine_nine t L d
    (by omega) (by omega) hcan hp
  obtain ⟨j,_e1,_e2,e3,hj,_he1,_he2,he3,_hc1,_hp1,_hsecond,_hc2,_hp2,
    _hc3,hp3,_hs1,_hs2,_hs3⟩ := hthree
  obtain ⟨e,K,he,hW,hcols⟩ :=
    ZeroGapASecondActual.previous_columns (t - 3)
      (L - eighthGrowth j - ninthGrowth j) e3 (by omega) he3
  rw [show (t - 3) - 1 = t - 4 by omega] at he
  let q := columnSum e K
  change nextWidth q K = L - eighthGrowth j - ninthGrowth j at hW
  change (∀ i, i < L - eighthGrowth j - ninthGrowth j →
    nextColumns q K i =
      columnSum e3 (L - eighthGrowth j - ninthGrowth j) i) at hcols
  have hsourcele := source_width_le_next q K
  have hnextle := Agent124.PrefixK.nextWidth_le_succ q K
  have hg8 := (growth_bounds j).1
  have hg9 := (growth_bounds j).2
  have hK : 3 ≤ K := by omega
  have hwidth : K ≤ L - 1 := by
    have hcases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · subst j
      have ha : Admissible K q := canonical_admissible _ _ _ he
      have hp0 : nextColumns q K 0 = 1 := by
        rw [hcols 0 (by omega)]
        exact hp3.1
      have hone := forced_overflow_outer_one q K ha hK hp0
      simp only [nextWidth,hone,Nat.one_ne_zero,if_false,
        eighthGrowth,ninthGrowth,show (0:Nat) ≠ 1 by decide,
        show (0:Nat) ≠ 2 by decide,if_false,Nat.sub_zero] at hW
      omega
    · subst j
      have hsum : eighthGrowth 1 + ninthGrowth 1 = 1 := by decide
      omega
    · subst j
      have hsum : eighthGrowth 2 + ninthGrowth 2 = 1 := by decide
      omega
  exact ⟨e,K,he,hwidth⟩

/-- The existing clock has two width drops in its first six inverse
steps.  The new genuine predecessor restriction forces at least one
more within the next four.  This is a necessary actual-orbit bound,
not an exclusion of any retained branch. -/
theorem actual_ten_earlier_width_bound (t L : Nat) (d : Nat → Nat)
    (ht : 110 ≤ t) (hL : 8 ≤ L)
    (hcan : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [16,9,9]) :
    ∃ e : Nat → Nat, ∃ K : Nat,
      Canonical (orbit 196 (t - 10)) e K ∧ K ≤ L - 3 := by
  obtain ⟨_hclock,e6,he6,hp6,_hthree⟩ :=
    actual_nine_earlier t L d (by omega) (by omega) hcan hp
  have hprefix : wordPrefix (columnSum e6 (L - 2)) 3 = [9,9,11] := by
    change columnSum e6 (L - 2) 0 = 9 ∧
      columnSum e6 (L - 2) 1 = 9 ∧ columnSum e6 (L - 2) 2 = 11 at hp6
    rw [prefix_three,hp6.1,hp6.2.1,hp6.2.2]
  obtain ⟨e,K,he,hK⟩ := actual_four_before_width_drop
    (t - 6) (L - 2) e6 (by omega) (by omega) he6 hprefix
  rw [show (t - 6) - 4 = t - 10 by omega] at he
  exact ⟨e,K,he,by omega⟩

#print axioms actual_three_before_nine_nine
#print axioms actual_nine_earlier
#print axioms actual_ten_earlier_width_bound

end Actual196AZeroEarlierInverse
