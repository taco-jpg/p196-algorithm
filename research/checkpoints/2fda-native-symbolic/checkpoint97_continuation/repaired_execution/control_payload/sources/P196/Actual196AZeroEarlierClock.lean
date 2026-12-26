import P196.Actual196AZeroNineRun

/-!
A necessary earlier-history clock for the surviving nonfull A0 prefix.
The actual folded prefix [16,9,9] forces four same-width predecessors,
then two consecutive shorter overflowing predecessors.  The sixth
prefix is [9,9,11]; the alternative [5,4,10] is excluded by the existing
actual196 W3 invariant, on that same time-(t-6) canonical word.

This is distinct from AOddSourceHistory's [16,9,13] cascade.  It does
not claim that the old fourth-column obstruction transports through a
nine run, nor that the remaining [9,9,11] ancestry is impossible.
The four private port/prefix helpers below are exact attributed copies
from the accepted AOddSourceHistory source; their mathematical content
is reused, not a new result.
-/

namespace Actual196AZeroEarlierClock

open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth
open OverflowCarryNormalization NormalizationBridge CarryHistory
open SevenColumnProjection Direct196Overflow

set_option autoImplicit false
set_option Elab.async false

def firstCoefficient : Nat → Nat
  | 0 => 16 | 1 => 8 | 2 => 4 | 3 => 2 | 4 => 1 | 5 => 10 | _ => 9

def secondCoefficient : Nat → Nat
  | 0 => 9 | 1 => 4 | 2 => 2 | 3 => 1 | 4 => 0 | _ => 9

def thirdCoefficient (j c : Nat) : Prop :=
  match j with
  | 0 => c = 9
  | 1 => c = 9 ∨ c = 14
  | 2 => c = 4 ∨ c = 7
  | 3 => c = 2 ∨ c = 3
  | 4 => c = 11
  | 5 => c = 1
  | _ => c = 11

def StagePrefix (j : Nat) (q : Nat → Nat) : Prop :=
  q 0 = firstCoefficient j ∧ q 1 = secondCoefficient j ∧
    thirdCoefficient j (q 2)

private theorem stage_congr (j : Nat) (p q : Nat → Nat)
    (h : ∀ i, i < 3 → p i = q i) :
    StagePrefix j p ↔ StagePrefix j q := by
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  simp only [StagePrefix,h0,h1,h2]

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

private theorem forced_early (q : Nat → Nat) (L j : Nat)
    (ha : Admissible L q) (hL : 3 ≤ L) (hj : j < 4)
    (hp : StagePrefix j (nextColumns q L)) :
    DecimalDigits.carry q L = 0 ∧ StagePrefix (j + 1) q := by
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
  have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  by_cases hg : DecimalDigits.carry q L = 0
  · obtain ⟨he0,he1,he2⟩ := zero_emissions q L ha hL hg
    refine ⟨hg,?_⟩
    rcases hcases with rfl | rfl | rfl | rfl <;>
      simp only [StagePrefix,firstCoefficient,secondCoefficient,
        thirdCoefficient,Nat.reduceAdd] at hp ⊢ <;> omega
  · have hone : DecimalDigits.carry q L = 1 := by omega
    obtain ⟨he0,he1,he2⟩ := one_emissions q L ha hL hone
    exfalso
    rcases hcases with rfl | rfl | rfl | rfl <;>
      simp only [StagePrefix,firstCoefficient,secondCoefficient,
        thirdCoefficient] at hp <;>
      rcases (show DecimalDigits.carry q 1 = 0 ∨
        DecimalDigits.carry q 1 = 1 by omega) with hbit1 | hbit1 <;>
      rcases (show DecimalDigits.carry q 2 = 0 ∨
        DecimalDigits.carry q 2 = 1 by omega) with hbit2 | hbit2 <;>
      omega

private theorem forced_fifth (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 3 ≤ L)
    (hp : StagePrefix 4 (nextColumns q L)) :
    DecimalDigits.carry q L = 1 ∧ StagePrefix 5 q := by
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
  change nextColumns q L 0 = 1 ∧ nextColumns q L 1 = 0 ∧
    nextColumns q L 2 = 11 at hp
  by_cases hg : DecimalDigits.carry q L = 0
  · obtain ⟨he0,he1,he2⟩ := zero_emissions q L ha hL hg
    exfalso
    omega
  · have hone : DecimalDigits.carry q L = 1 := by omega
    obtain ⟨he0,he1,he2⟩ := one_emissions q L ha hL hone
    refine ⟨hone,?_⟩
    change q 0 = 10 ∧ q 1 = 9 ∧ q 2 = 1
    have hfront : q 0 = 10 ∧ DecimalDigits.carry q 1 = 1 ∧
        DecimalDigits.carry q 2 = 1 := by omega
    have hmiddle : q 1 = 9 ∧ DecimalDigits.carry q (L - 1) = 0 ∧
        DecimalDigits.carry q (L - 2) = 0 := by omega
    have hsmall : q 2 < 10 := by omega
    exact ⟨hfront.1,hmiddle.1,by omega⟩

private theorem forced_sixth_alternatives (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 3 ≤ L)
    (hp : StagePrefix 5 (nextColumns q L)) :
    (DecimalDigits.carry q L = 0 ∧ wordPrefix q 3 = [5,4,10]) ∨
    (DecimalDigits.carry q L = 1 ∧ StagePrefix 6 q) := by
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
  change nextColumns q L 0 = 10 ∧ nextColumns q L 1 = 9 ∧
    nextColumns q L 2 = 1 at hp
  by_cases hg : DecimalDigits.carry q L = 0
  · obtain ⟨he0,he1,he2⟩ := zero_emissions q L ha hL hg
    have hv : q 0 = 5 ∧ q 1 = 4 ∧ q 2 = 10 := by omega
    exact Or.inl ⟨hg,by rw [prefix_three,hv.1,hv.2.1,hv.2.2]⟩
  · have hone : DecimalDigits.carry q L = 1 := by omega
    obtain ⟨he0,he1,he2⟩ := one_emissions q L ha hL hone
    refine Or.inr ⟨hone,?_⟩
    change q 0 = 9 ∧ q 1 = 9 ∧ q 2 = 11
    have hfront : q 0 = 9 ∧ DecimalDigits.carry q 1 = 0 ∧
        DecimalDigits.carry q 2 = 0 := by omega
    have hmiddle : q 1 = 9 ∧ DecimalDigits.carry q (L - 1) = 1 ∧
        DecimalDigits.carry q (L - 2) = 1 := by omega
    have hlarge : 9 ≤ q 2 := by omega
    exact ⟨hfront.1,hmiddle.1,by omega⟩

/-- A literal lookup in the already accepted W3 tree, not a new census. -/
private theorem excluded_five_four_ten :
    Agent124.CodeCert.lookupC Agent124.FwdW3.fset
      (SevenColumn.Certificate.wordCode [5,4,10]) = none := by
  decide +kernel

private theorem actual_five_four_ten_impossible
    (t L : Nat) (d : Nat → Nat) (ht : 100 ≤ t)
    (hcan : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [5,4,10]) : False := by
  have hmem := (ForwardPrefix.late_prefix_mem t L d hcan ht).2
  unfold Agent124.Forward.Mem at hmem
  rw [hp,excluded_five_four_ten] at hmem
  exact Bool.false_ne_true hmem

private theorem previous_early (t L j : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hL : 4 ≤ L) (hj : j < 4)
    (hcan : Canonical (orbit 196 t) d L)
    (hp : StagePrefix j (columnSum d L)) :
    ∃ e : Nat → Nat,
      Canonical (orbit 196 (t - 1)) e L ∧
      DecimalDigits.carry (columnSum e L) L = 0 ∧
      StagePrefix (j + 1) (columnSum e L) ∧
      (∀ i, i < L → nextColumns (columnSum e L) L i = columnSum d L i) := by
  obtain ⟨e,K,he,hW,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hcan
  let q := columnSum e K
  change nextWidth q K = L at hW
  change (∀ i, i < L → nextColumns q K i = columnSum d L i) at hcols
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hmax := Agent124.PrefixK.nextWidth_le_succ q K
  have hK : 3 ≤ K := by omega
  have hnext : StagePrefix j (nextColumns q K) :=
    (stage_congr j (nextColumns q K) (columnSum d L)
      (fun i hi => hcols i (by omega))).mpr hp
  obtain ⟨hg,hprefix⟩ := forced_early q K j ha hK hj hnext
  have hKL : K = L := by simpa [nextWidth,hg] using hW
  subst K
  exact ⟨e,he,hg,hprefix,hcols⟩

private theorem previous_fifth (t L : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hL : 4 ≤ L)
    (hcan : Canonical (orbit 196 t) d L)
    (hp : StagePrefix 4 (columnSum d L)) :
    ∃ e : Nat → Nat,
      Canonical (orbit 196 (t - 1)) e (L - 1) ∧
      DecimalDigits.carry (columnSum e (L - 1)) (L - 1) = 1 ∧
      StagePrefix 5 (columnSum e (L - 1)) ∧
      (∀ i, i < L →
        nextColumns (columnSum e (L - 1)) (L - 1) i = columnSum d L i) := by
  obtain ⟨e,K,he,hW,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hcan
  let q := columnSum e K
  change nextWidth q K = L at hW
  change (∀ i, i < L → nextColumns q K i = columnSum d L i) at hcols
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hmax := Agent124.PrefixK.nextWidth_le_succ q K
  have hK : 3 ≤ K := by omega
  have hnext : StagePrefix 4 (nextColumns q K) :=
    (stage_congr 4 (nextColumns q K) (columnSum d L)
      (fun i hi => hcols i (by omega))).mpr hp
  obtain ⟨hg,hprefix⟩ := forced_fifth q K ha hK hnext
  have hKL : K = L - 1 := by
    simp only [nextWidth,hg,Nat.one_ne_zero,if_false] at hW
    omega
  subst K
  exact ⟨e,he,hg,hprefix,hcols⟩

private theorem previous_sixth (t L : Nat) (d : Nat → Nat)
    (ht : 101 ≤ t) (hL : 4 ≤ L)
    (hcan : Canonical (orbit 196 t) d L)
    (hp : StagePrefix 5 (columnSum d L)) :
    ∃ e : Nat → Nat,
      Canonical (orbit 196 (t - 1)) e (L - 1) ∧
      DecimalDigits.carry (columnSum e (L - 1)) (L - 1) = 1 ∧
      StagePrefix 6 (columnSum e (L - 1)) ∧
      (∀ i, i < L →
        nextColumns (columnSum e (L - 1)) (L - 1) i = columnSum d L i) := by
  obtain ⟨e,K,he,hW,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hcan
  let q := columnSum e K
  change nextWidth q K = L at hW
  change (∀ i, i < L → nextColumns q K i = columnSum d L i) at hcols
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hmax := Agent124.PrefixK.nextWidth_le_succ q K
  have hK : 3 ≤ K := by omega
  have hnext : StagePrefix 5 (nextColumns q K) :=
    (stage_congr 5 (nextColumns q K) (columnSum d L)
      (fun i hi => hcols i (by omega))).mpr hp
  rcases forced_sixth_alternatives q K ha hK hnext with hzero | hone
  · exact False.elim (actual_five_four_ten_impossible (t - 1) K e
      (by omega) he hzero.2)
  · have hKL : K = L - 1 := by
      simp only [nextWidth,hone.1,Nat.one_ne_zero,if_false] at hW
      omega
    subst K
    exact ⟨e,he,hone.1,hone.2,hcols⟩

/-- Six canonical predecessors, their exact widths, final carries, and
every ordinary next-column link.  The witness at stage6 is time t-6,
not a spatial substring of any of the later words. -/
def SixEarlier (t L : Nat) (d : Nat → Nat) : Prop :=
  ∃ e1 e2 e3 e4 e5 e6 : Nat → Nat,
    Canonical (orbit 196 (t - 1)) e1 L ∧
    Canonical (orbit 196 (t - 2)) e2 L ∧
    Canonical (orbit 196 (t - 3)) e3 L ∧
    Canonical (orbit 196 (t - 4)) e4 L ∧
    Canonical (orbit 196 (t - 5)) e5 (L - 1) ∧
    Canonical (orbit 196 (t - 6)) e6 (L - 2) ∧
    DecimalDigits.carry (columnSum e1 L) L = 0 ∧
    DecimalDigits.carry (columnSum e2 L) L = 0 ∧
    DecimalDigits.carry (columnSum e3 L) L = 0 ∧
    DecimalDigits.carry (columnSum e4 L) L = 0 ∧
    DecimalDigits.carry (columnSum e5 (L - 1)) (L - 1) = 1 ∧
    DecimalDigits.carry (columnSum e6 (L - 2)) (L - 2) = 1 ∧
    StagePrefix 1 (columnSum e1 L) ∧
    StagePrefix 2 (columnSum e2 L) ∧
    StagePrefix 3 (columnSum e3 L) ∧
    StagePrefix 4 (columnSum e4 L) ∧
    StagePrefix 5 (columnSum e5 (L - 1)) ∧
    StagePrefix 6 (columnSum e6 (L - 2)) ∧
    (∀ i, i < L → nextColumns (columnSum e1 L) L i = columnSum d L i) ∧
    (∀ i, i < L → nextColumns (columnSum e2 L) L i = columnSum e1 L i) ∧
    (∀ i, i < L → nextColumns (columnSum e3 L) L i = columnSum e2 L i) ∧
    (∀ i, i < L → nextColumns (columnSum e4 L) L i = columnSum e3 L i) ∧
    (∀ i, i < L →
      nextColumns (columnSum e5 (L - 1)) (L - 1) i = columnSum e4 L i) ∧
    (∀ i, i < L - 1 →
      nextColumns (columnSum e6 (L - 2)) (L - 2) i = columnSum e5 (L - 1) i)

/-- The remaining actual prefix forces the backward width clock
L,L,L,L,L-1,L-2 and ends at the exact prefix [9,9,11].
The first four third coefficients retain their correlated alternatives;
no independent completion or carry ports are selected. -/
theorem actual_six_earlier (t L : Nat) (d : Nat → Nat)
    (ht : 106 ≤ t) (hL : 6 ≤ L)
    (hcan : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [16,9,9]) :
    SixEarlier t L d := by
  have hfront : StagePrefix 0 (columnSum d L) := by
    change columnSum d L 0 = 16 ∧ columnSum d L 1 = 9 ∧
      columnSum d L 2 = 9
    refine ⟨?_,?_,?_⟩
    · simpa using ZeroGapBWhole.prefix_value (columnSum d L) 3 [16,9,9]
        hp 0 (by decide)
    · simpa using ZeroGapBWhole.prefix_value (columnSum d L) 3 [16,9,9]
        hp 1 (by decide)
    · simpa using ZeroGapBWhole.prefix_value (columnSum d L) 3 [16,9,9]
        hp 2 (by decide)
  obtain ⟨e1,he1,hc1,hp1,hs1⟩ :=
    previous_early t L 0 d (by omega) (by omega) (by decide) hcan hfront
  obtain ⟨e2,he2,hc2,hp2,hs2⟩ :=
    previous_early (t - 1) L 1 e1 (by omega) (by omega) (by decide) he1 hp1
  rw [show (t - 1) - 1 = t - 2 by omega] at he2
  obtain ⟨e3,he3,hc3,hp3,hs3⟩ :=
    previous_early (t - 2) L 2 e2 (by omega) (by omega) (by decide) he2 hp2
  rw [show (t - 2) - 1 = t - 3 by omega] at he3
  obtain ⟨e4,he4,hc4,hp4,hs4⟩ :=
    previous_early (t - 3) L 3 e3 (by omega) (by omega) (by decide) he3 hp3
  rw [show (t - 3) - 1 = t - 4 by omega] at he4
  obtain ⟨e5,he5,hc5,hp5,hs5⟩ :=
    previous_fifth (t - 4) L e4 (by omega) (by omega) he4 hp4
  rw [show (t - 4) - 1 = t - 5 by omega] at he5
  obtain ⟨e6,he6,hc6,hp6,hs6⟩ :=
    previous_sixth (t - 5) (L - 1) e5 (by omega) (by omega) he5 hp5
  rw [show (t - 5) - 1 = t - 6 by omega] at he6
  rw [show L - 1 - 1 = L - 2 by omega] at he6 hc6 hp6 hs6
  exact ⟨e1,e2,e3,e4,e5,e6,he1,he2,he3,he4,he5,he6,
    hc1,hc2,hc3,hc4,hc5,hc6,hp1,hp2,hp3,hp4,hp5,hp6,
    hs1,hs2,hs3,hs4,hs5,hs6⟩

/-- Every actual nonfull A0 target in this late range retains its original
four canonical witnesses and nine-run, and the same fourth predecessor
has the six earlier rows above.  In particular the oldest witness is
time t-10 with width L-4; all ten links are genuine ordinary-orbit links.
No first-hit contradiction or exclusion of the surviving clock is claimed. -/
theorem actual_A0_earlier_clock (t L m : Nat) (d : Nat → Nat)
    (ht : 110 ≤ t) (hm : 1 ≤ m) (hwide : 2 * m + 9 ≤ L)
    (hcan : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) (m + 5) = ZeroGapA.target m 0) :
    ∃ e f g h : Nat → Nat,
      Canonical (orbit 196 (t - 1)) e L ∧
      Canonical (orbit 196 (t - 2)) f (L - 1) ∧
      Canonical (orbit 196 (t - 3)) g (L - 1) ∧
      Canonical (orbit 196 (t - 4)) h (L - 2) ∧
      DecimalDigits.carry (columnSum e L) L = 0 ∧
      DecimalDigits.carry (columnSum f (L - 1)) (L - 1) = 1 ∧
      DecimalDigits.carry (columnSum g (L - 1)) (L - 1) = 0 ∧
      DecimalDigits.carry (columnSum h (L - 2)) (L - 2) = 1 ∧
      wordPrefix (columnSum e L) (m + 5) = ZeroGapA.source m 10 ∧
      wordPrefix (columnSum f (L - 1)) (m + 5) =
        Actual196AZeroNineRun.middleRow m 14 14 ∧
      columnSum h (L - 2) 0 = 16 ∧
      (∀ i, 1 ≤ i → i < m + 3 →
        columnSum h (L - 2) i = 9 ∧
        DecimalDigits.carry (columnSum h (L - 2)) (i + 1) = 1 ∧
        DecimalDigits.carry (columnSum h (L - 2)) (L - 2 - i) = 1 ∧
        DecimalDigits.carry (columnSum h (L - 2)) (L - 2 - 1 - i) = 1) ∧
      columnSum h (L - 2) (m + 3) = 16 ∧
      (∀ i, i < L → nextColumns (columnSum e L) L i = columnSum d L i) ∧
      (∀ i, i < L →
        nextColumns (columnSum f (L - 1)) (L - 1) i = columnSum e L i) ∧
      (∀ i, i < L - 1 →
        nextColumns (columnSum g (L - 1)) (L - 1) i = columnSum f (L - 1) i) ∧
      (∀ i, i < L - 1 →
        nextColumns (columnSum h (L - 2)) (L - 2) i = columnSum g (L - 1) i) ∧
      SixEarlier (t - 4) (L - 2) h := by
  obtain ⟨e,f,he,hf,hce,hcf,hpe,hpf,hse,hsf⟩ :=
    Actual196AZeroNineRun.actual_A0_fourteen_return t L m d
      (by omega) hm hwide hcan hp
  obtain ⟨_ha,_hb,g,h,hg,hh,hcg,hch,_hg0,_hg1,_hgz,_hgports,
      hh0,hrun,hreturn,hsg,hsh⟩ :=
    Actual196AZeroNineRun.actual_return_fourteens (t - 2) (L - 1) m 14 14 f
      (by omega) hm (by omega) hf (Or.inr rfl) (Or.inr rfl) hpf
  rw [show (t - 2) - 1 = t - 3 by omega] at hg
  rw [show (t - 2) - 2 = t - 4 by omega] at hh
  rw [show L - 1 - 1 = L - 2 by omega] at hh hch hh0 hrun hreturn hsh
  have hprefix : wordPrefix (columnSum h (L - 2)) 3 = [16,9,9] := by
    have h1 := (hrun 1 (by decide) (by omega)).1
    have h2 := (hrun 2 (by decide) (by omega)).1
    rw [prefix_three,hh0,h1,h2]
  have hclock := actual_six_earlier (t - 4) (L - 2) h
    (by omega) (by omega) hh hprefix
  exact ⟨e,f,g,h,he,hf,hg,hh,hce,hcf,hcg,hch,hpe,hpf,
    hh0,hrun,hreturn,hse,hsf,hsg,hsh,hclock⟩

#print axioms actual_six_earlier
#print axioms actual_A0_earlier_clock

end Actual196AZeroEarlierClock
