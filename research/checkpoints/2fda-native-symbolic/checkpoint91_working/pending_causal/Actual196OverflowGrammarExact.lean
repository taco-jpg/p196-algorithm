import P196.Actual196OverflowBlocks

/-!
# Exact physical meaning of the complete overflow-frontier block language

The earlier Blocks theorem gives a necessary spatial factorization. Here
the converse is proved for a genuinely admissible symmetric coefficient
word. The closed seven-edge walk determines the actual decimal carries;
its reflected walk is the same deterministic walk. This forces every
computed next coefficient to be0 or11, with outer coefficient11.

The final equivalence uses one canonical representation of the actual
196 orbit at time k and its computed digits at time k+1. It characterizes
the overflowing-palindrome branch at time k+2. It does not assert that
the actual orbit reaches or avoids the language, and it does not identify
a spatial closed walk with a temporal ReturningRightCaps witness.

SOURCE ONLY: independent review and strict verification pending.
-/

namespace OverflowPalindromeGrammar

open DecimalDigits FoldedDecimal OverflowPalindromeImage OverflowPalindromeBlocks

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 800000

private def incoming : Phase → Nat
  | Phase.quiet => 0
  | Phase.rise => 0
  | Phase.hold => 1
  | Phase.fall => 1

private def outgoing : Phase → Nat
  | Phase.quiet => 0
  | Phase.rise => 1
  | Phase.hold => 1
  | Phase.fall => 0

private def flipPhase : Phase → Phase
  | Phase.quiet => Phase.quiet
  | Phase.rise => Phase.fall
  | Phase.hold => Phase.hold
  | Phase.fall => Phase.rise

private def advance : Phase → Nat → Phase
  | Phase.quiet, a => if a = 5 then Phase.rise else Phase.quiet
  | Phase.rise, a => if a = 10 then Phase.fall else Phase.hold
  | Phase.hold, a => if a = 15 then Phase.fall else Phase.hold
  | Phase.fall, _ => Phase.quiet

/-- This total function is used only at the positions certified by Edge.
It reads q at positions strictly below its requested trace index. -/
private def trace (q : Nat → Nat) : Nat → Phase
  | 0 => Phase.quiet
  | i + 1 => advance (trace q i) (q i)

private theorem flip_involution (s : Phase) :
    flipPhase (flipPhase s) = s := by
  cases s <;> rfl

private theorem incoming_flip (s : Phase) :
    incoming (flipPhase s) = outgoing s := by
  cases s <;> rfl

private theorem edge_advance {s t : Phase} {a : Nat}
    (h : Edge s a t) : advance s a = t := by
  cases h <;> rfl

private theorem edge_deterministic {s t u : Phase} {a : Nat}
    (h : Edge s a t) (h' : Edge s a u) : t = u :=
  (edge_advance h).symm.trans (edge_advance h')

private theorem edge_reverse {s t : Phase} {a : Nat}
    (h : Edge s a t) : Edge (flipPhase t) a (flipPhase s) := by
  cases h with
  | quiet_zero => exact Edge.quiet_zero
  | quiet_five => exact Edge.fall_five
  | rise_ten => exact Edge.rise_ten
  | rise_fifteen => exact Edge.hold_fifteen
  | hold_nine => exact Edge.hold_nine
  | hold_fifteen => exact Edge.rise_fifteen
  | fall_five => exact Edge.quiet_five

private theorem edge_carry {s t : Phase} {a : Nat}
    (h : Edge s a t) :
    (a + incoming s) / 10 = incoming t := by
  cases h <;> rfl

private theorem edge_ports {s t : Phase} {a : Nat}
    (h : Edge s a t) : outgoing s = incoming t := by
  cases h <;> rfl

private theorem edge_output_pair {s t : Phase} {a : Nat}
    (h : Edge s a t) :
    (a + incoming s) % 10 + (a + outgoing t) % 10 = 0 ∨
    (a + incoming s) % 10 + (a + outgoing t) % 10 = 11 := by
  cases h <;> decide

private theorem root_output_pair {t : Phase} {a : Nat}
    (h : Edge Phase.quiet a t) (ha : 0 < a) :
    (a + incoming Phase.quiet) % 10 + (a + outgoing t) % 10 = 11 := by
  cases h with
  | quiet_zero => omega
  | quiet_five => rfl

/-- A list walk on the actual finite word determines this same trace
at every absolute index. No extension beyond the finite word is used. -/
private theorem trace_of_walk (q : Nat → Nat) :
    ∀ n i u, Walk (trace q i) (word q i n) u →
      trace q (i + n) = u ∧
      ∀ j, i ≤ j → j < i + n →
        Edge (trace q j) (q j) (trace q (j + 1)) := by
  intro n
  induction n with
  | zero =>
    intro i u hw
    change Walk (trace q i) [] u at hw
    cases hw
    constructor
    · simp only [Nat.add_zero]
    · intro j hlo hhi
      omega
  | succ n ih =>
    intro i u hw
    change Walk (trace q i) (q i :: word q (i + 1) n) u at hw
    cases hw with
    | cons he ht =>
      have he' : Edge (trace q i) (q i) (trace q (i + 1)) := by
        change Edge (trace q i) (q i) (advance (trace q i) (q i))
        rw [edge_advance he]
        exact he
      have ht' : Walk (trace q (i + 1)) (word q (i + 1) n) u := by
        change Walk (advance (trace q i) (q i)) (word q (i + 1) n) u
        rw [edge_advance he]
        exact ht
      obtain ⟨hend, hedges⟩ := ih (i + 1) u ht'
      constructor
      · have hindex : i + (n + 1) = (i + 1) + n := by omega
        rw [hindex]
        exact hend
      · intro j hlo hhi
        by_cases hji : j = i
        · subst j
          exact he'
        · exact hedges j (by omega) (by omega)

private theorem closed_word_trace (q : Nat → Nat) (L : Nat)
    (hb : Blocks (word q 0 L)) :
    trace q L = Phase.quiet ∧
      ∀ i, i < L → Edge (trace q i) (q i) (trace q (i + 1)) := by
  have hw := (blocks_iff_closed_walk (word q 0 L)).mp hb
  have ht := trace_of_walk q L 0 Phase.quiet hw
  constructor
  · simpa only [Nat.zero_add] using ht.1
  · intro i hi
    exact ht.2 i (Nat.zero_le i) (by simpa only [Nat.zero_add] using hi)

/-- The carry values below the same physical width are reconstructed from
the real column equation, not chosen as independent Boolean witnesses. -/
private theorem trace_actual_carries (q : Nat → Nat) (L : Nat)
    (hedges : ∀ i, i < L →
      Edge (trace q i) (q i) (trace q (i + 1))) :
    ∀ i, i ≤ L → carry q i = incoming (trace q i) := by
  intro i
  induction i with
  | zero =>
    intro _
    rfl
  | succ i ih =>
    intro hi
    change (q i + carry q i) / 10 = incoming (trace q (i + 1))
    rw [ih (by omega)]
    exact edge_carry (hedges i (by omega))

/-- Reflection of the complete symmetric coefficient word, together with
the closed endpoints, identifies the reverse carries with the same trace. -/
private theorem trace_reflection (q : Nat → Nat) (L : Nat)
    (hs : ∀ i, i < L → q i = q (L - 1 - i))
    (hend : trace q L = Phase.quiet)
    (hedges : ∀ i, i < L →
      Edge (trace q i) (q i) (trace q (i + 1))) :
    ∀ i, i ≤ L → trace q (L - i) = flipPhase (trace q i) := by
  intro i
  induction i with
  | zero =>
    intro _
    simpa only [Nat.sub_zero, trace, flipPhase] using hend
  | succ i ih =>
    intro hi
    have hiL : i < L := by omega
    have hj : L - 1 - i < L := by omega
    have hrev := edge_reverse (hedges (L - 1 - i) hj)
    have hindex : L - 1 - i + 1 = L - i := by omega
    rw [hindex, ih (by omega), flip_involution, ← hs i hiL] at hrev
    have hnext := edge_deterministic (hedges i hiL) hrev
    have hflip := congrArg flipPhase hnext
    have hsub : L - (i + 1) = L - 1 - i := by omega
    rw [hsub]
    simpa only [flip_involution] using hflip.symm

private theorem blocks_zeroEleven (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hb : Blocks (word q 0 L)) :
    ZeroEleven (nextWidth q L) (nextColumns q L) := by
  obtain ⟨hend, hedges⟩ := closed_word_trace q L hb
  have hcarry := trace_actual_carries q L hedges
  have hmirror := trace_reflection q L ha.2.2.2.1 hend hedges
  have hc : carry q L = 0 := by
    simpa only [hend, incoming] using hcarry L (Nat.le_refl L)
  have hwidth : nextWidth q L = L := by
    simp only [nextWidth, hc, if_true]
  have hcolumn : ∀ i, i < L →
      nextColumns q L i =
        (q i + incoming (trace q i)) % 10 +
        (q i + outgoing (trace q (i + 1))) % 10 := by
    intro i hi
    have hm : L - 1 - i < L := by omega
    simp only [nextColumns, hc, if_true, columnSum, reflected, output]
    rw [← ha.2.2.2.1 i hi, hcarry i (by omega),
      hcarry (L - 1 - i) (Nat.le_of_lt hm)]
    have hindex : L - 1 - i = L - (i + 1) := by omega
    rw [hindex, hmirror (i + 1) (by omega), incoming_flip]
  constructor
  · rw [hcolumn 0 ha.1]
    exact root_output_pair (hedges 0 ha.1) ha.2.1
  · intro i hi
    have hiL : i < L := by simpa only [hwidth] using hi
    simpa only [hcolumn i hiL] using edge_output_pair (hedges i hiL)

/-- Complete physical characterization. The reverse implication needs
the full symmetric admissible word, not a list of detached local pieces. -/
theorem zeroEleven_iff_blocks (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) :
    ZeroEleven (nextWidth q L) (nextColumns q L) ↔
      Blocks (word q 0 L) :=
  ⟨zeroEleven_source_blocks q L ha, blocks_zeroEleven q L ha⟩

/-- Exact same-orbit endpoint. The canonical intermediate witness is the
computed output of the given canonical digits, at the same width L.
There is no arbitrary replacement integer or unbound predecessor. -/
theorem actual196_source_blocks_iff (k L : Nat) (d : Nat → Nat)
    (hcan : Canonical (Lychrel196.orbit 196 k) d L) :
    Blocks (word (columnSum d L) 0 L) ↔
      carry (columnSum d L) L = 0 ∧
      Canonical (Lychrel196.orbit 196 (k + 1))
        (output (columnSum d L)) L ∧
      carry (columnSum (output (columnSum d L)) L) L = 1 ∧
      Lychrel196.Palindrome (Lychrel196.orbit 196 (k + 2)) := by
  let q := columnSum d L
  have ha : Admissible L q :=
    NormalizationBridge.canonical_admissible (Lychrel196.orbit 196 k) d L hcan
  constructor
  · intro hb
    have hz := (zeroEleven_iff_blocks q L ha).mpr hb
    have hc : carry q L = 0 :=
      ((zeroEleven_preimage_iff q L ha).mp hz).1
    have he : Canonical (Lychrel196.orbit 196 (k + 1)) (output q) L :=
      canonical_next_no_overflow (Lychrel196.orbit 196 k) d L hcan hc
    have hpattern : columnSum (output q) L 0 = 11 ∧
        ∀ i, i < L →
          columnSum (output q) L i = 0 ∨ columnSum (output q) L i = 11 := by
      simpa only [ZeroEleven, nextWidth, nextColumns, hc, if_true] using hz
    have hce : carry (columnSum (output q) L) L = 1 :=
      ((overflow_palindrome_iff (output q) L he.1 he.2.1).mpr hpattern).1
    have hp : Lychrel196.Palindrome (Lychrel196.step (value (output q) L)) :=
      (step_palindrome_iff_overflow (output q) L he.1 he.2.1 he.2.2.1 hce).mpr hpattern
    have hpal : Lychrel196.Palindrome (Lychrel196.orbit 196 (k + 2)) := by
      rw [he.2.2.2] at hp
      exact hp
    exact ⟨hc, he, hce, hpal⟩
  · rintro ⟨hc, _he, hce, hpal⟩
    have hover : carry (nextColumns q L) (nextWidth q L) = 1 := by
      simpa only [nextWidth, nextColumns, hc, if_true] using hce
    exact actual196_overflow_source_blocks k L d hcan hpal hover

#print axioms zeroEleven_iff_blocks
#print axioms actual196_source_blocks_iff

end OverflowPalindromeGrammar
