import P196.Automata.FoldedTransducer.ArithmeticGuard.GrowingCollars.Family

/-!
A separate exact flat second step for the uniform growing-collar family.
The source retains the same original words, physical carries and arithmetic
guard. Local two-step realizability does not assert Closed/Safe acceptance
or orbit arrival.
-/
namespace P196.OriginalArithmeticGuard.GrowingCollarTwoStep

open DecimalDigits FoldedDecimal
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalArithmeticGuard
open P196.OriginalArithmeticGuard.CollaredNine
open P196.OriginalArithmeticGuard.GrowingCollarFamily
open P196.OriginalForwardImage

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def nearFullWord (a b h n : Nat) : Word :=
  ⟨([2 * a] ++ List.replicate n 18) ++ [2 * b + 1],
    some (2 * (2 * h - 10))⟩

private def flat : State := ⟨0, 0, 0, -1, true⟩
private def atCenter : State := ⟨0, 0, 1, -1, true⟩

private theorem path_cons_eq {s t u : State} {q y : Nat}
    {xs ys : List Nat}
    (he : Transition s q t) (hy : emit s q t.high = y)
    (ht : PairPath t xs ys u) :
    PairPath s (q :: xs) (y :: ys) u := by
  rw [← hy]
  exact PairPath.cons he ht

private theorem head_edge (a : Nat) (ha0 : 1 ≤ a) (ha9 : a ≤ 9) :
    Transition (initial 0) a flat ∧ emit (initial 0) a 0 = 2 * a := by
  have hd : a / 10 = 0 := by omega
  have hm : a % 10 = a := by omega
  constructor
  · refine ⟨by omega, ?_, Nat.zero_le 1, ?_, ?_⟩
    · intro _
      exact ha0
    · simpa only [initial, flat, Nat.add_zero] using hd
    · simp [initial, flat, nextState, hd]
  · change (a + 0) % 10 + (a + 0) % 10 = 2 * a
    simp only [Nat.add_zero, hm]
    omega

private theorem nine_edge :
    Transition flat 9 flat ∧ emit flat 9 0 = 18 := by
  decide

private theorem last_edge (b : Nat) (hb : b ≤ 8) :
    Transition flat b atCenter ∧ emit flat b 1 = 2 * b + 1 := by
  have hd0 : b / 10 = 0 := by omega
  have hd1 : (b + 1) / 10 = 0 := by omega
  have hm0 : b % 10 = b := by omega
  have hm1 : (b + 1) % 10 = b + 1 := by omega
  constructor
  · refine ⟨by omega, ?_, Nat.le_refl 1, ?_, ?_⟩
    · simp [flat]
    · simpa only [flat, atCenter] using hd1
    · simp [flat, atCenter, nextState, hd0]
  · change (b + 0) % 10 + (b + 1) % 10 = 2 * b + 1
    simp only [Nat.add_zero, hm0, hm1]
    omega

private theorem flat_tail (b n : Nat) (hb : b ≤ 8) :
    PairPath flat (List.replicate n 9 ++ [b])
      (List.replicate n 18 ++ [2 * b + 1]) atCenter := by
  have eb := last_edge b hb
  induction n with
  | zero =>
      change PairPath flat [b] [2 * b + 1] atCenter
      exact path_cons_eq eb.1 eb.2 (PairPath.nil _)
  | succ n ih =>
      simpa only [List.replicate_succ, List.cons_append] using
        (path_cons_eq nine_edge.1 nine_edge.2 ih)

/-- Exact original flat-path semantics, for arbitrary stock length n. -/
theorem collar_ready_step (a b h n : Nat)
    (ha0 : 1 ≤ a) (ha9 : a ≤ 9) (hb : b ≤ 8)
    (hh0 : 5 ≤ h) (hh9 : h ≤ 9) :
    Ready (collarWord a b (2 * h) n) ∧
      stepWord (collarWord a b (2 * h) n) = nearFullWord a b h n := by
  have ea := head_edge a ha0 ha9
  have hp := path_cons_eq ea.1 ea.2 (flat_tail b n hb)
  have ht : Terminal atCenter (some (2 * h)) := by
    refine ⟨Or.inl rfl, by omega, by omega, ?_⟩
    change (2 * h + 0) / 10 = 1
    omega
  have hs := pairPath_semantics 0 (Nat.zero_le 1)
    (a :: (List.replicate n 9 ++ [b]))
    (2 * a :: (List.replicate n 18 ++ [2 * b + 1]))
    atCenter (some (2 * h)) hp ht
  have hm : (2 * h) % 10 = 2 * h - 10 := by omega
  simpa [collarWord, nearFullWord, terminalExtra, terminalCenter,
    atCenter, hm] using hs

theorem collar_width (a b h n : Nat) :
    width (collarWord a b (2 * h) n) = 2 * n + 5 := by
  simp only [width, fullCoefficients, collarWord, Option.toList_some,
    List.length_append, List.length_reverse, List.length_cons,
    List.length_nil, List.length_replicate]
  omega

theorem nearFull_width (a b h n : Nat) :
    width (nearFullWord a b h n) = 2 * n + 5 := by
  simp only [width, fullCoefficients, nearFullWord, Option.toList_some,
    List.length_append, List.length_reverse, List.length_cons,
    List.length_nil, List.length_replicate]
  omega

/-- The flat path has the actual final carry zero on the same middle row. -/
theorem collar_flat (a b h n : Nat)
    (ha0 : 1 ≤ a) (ha9 : a ≤ 9) (hb : b ≤ 8)
    (hh0 : 5 ≤ h) (hh9 : h ≤ 9) :
    carry (columns (collarWord a b (2 * h) n))
      (width (collarWord a b (2 * h) n)) = 0 := by
  have hs := (collar_ready_step a b h n ha0 ha9 hb hh0 hh9).2
  apply Classical.byContradiction
  intro hf
  have he := congrArg (fun w : Word => w.center) hs
  have hp : (width (collarWord a b (2 * h) n) + 1) % 2 = 0 := by
    rw [collar_width]
    omega
  change inputCenter
      (nextWidth (columns (collarWord a b (2 * h) n))
        (width (collarWord a b (2 * h) n)))
      (nextColumns (columns (collarWord a b (2 * h) n))
        (width (collarWord a b (2 * h) n))) =
    some (2 * (2 * h - 10)) at he
  have hNone : (none : Option Nat) = some (2 * (2 * h - 10)) := by
    simpa only [nextWidth, if_neg hf, inputCenter, if_pos hp] using he
  cases hNone

theorem source_second (a h k : Nat) :
    columns (sourceWord a h k) 1 = 9 - a := by
  cases k <;> rfl

/-- Mixedness concerns the same initial row, not an accepted-language witness. -/
theorem source_mixed (a h k : Nat) (ha0 : 1 ≤ a) (ha9 : a ≤ 9) :
    (¬ ∀ i, i < width (sourceWord a h k) →
      columns (sourceWord a h k) i ≤ 9) ∧
    (¬ ∀ i, i < width (sourceWord a h k) →
      10 ≤ columns (sourceWord a h k) i) := by
  have hw := source_width a h k
  have h0 := source_head a h k
  have h1 := source_second a h k
  constructor
  · intro hl
    have hx := hl 0 (by omega)
    omega
  · intro hh
    have hx := hh 1 (by omega)
    omega

/-- Arbitrarily long guarded mixed-to-nearfull18 realizability in two genuine
original steps. No Closed/Safe acceptance or orbit-arrival claim is made. -/
theorem upper_two_steps (a h k : Nat)
    (hh : h = 5 ∨ h = 7 ∨ h = 8)
    (ha : h + 1 ≤ a) (ha9 : a ≤ 9) :
    Ready (sourceWord a h k) ∧ G (sourceWord a h k) ∧
    (¬ ∀ i, i < width (sourceWord a h k) →
      columns (sourceWord a h k) i ≤ 9) ∧
    (¬ ∀ i, i < width (sourceWord a h k) →
      10 ≤ columns (sourceWord a h k) i) ∧
    carry (columns (sourceWord a h k)) (width (sourceWord a h k)) = 1 ∧
    Ready (collarWord a (9 - a + h) (2 * h) (2 * k + 1)) ∧
    G (collarWord a (9 - a + h) (2 * h) (2 * k + 1)) ∧
    carry (columns (collarWord a (9 - a + h) (2 * h) (2 * k + 1)))
      (width (collarWord a (9 - a + h) (2 * h) (2 * k + 1))) = 0 ∧
    stepWord (sourceWord a h k) =
      collarWord a (9 - a + h) (2 * h) (2 * k + 1) ∧
    stepWord (stepWord (sourceWord a h k)) =
      nearFullWord a (9 - a + h) h (2 * k + 1) ∧
    G (nearFullWord a (9 - a + h) h (2 * k + 1)) ∧
    width (nearFullWord a (9 - a + h) h (2 * k + 1)) = 4 * k + 7 := by
  have ha0 : 1 ≤ a := by omega
  have hh0 : 5 ≤ h := by omega
  have hh9 : h ≤ 9 := by omega
  have hb : 9 - a + h ≤ 8 := by omega
  have hg := upper_collar_realized a h k hh ha ha9
  have hs := source_ready_step a h k ha0 ha9 hh9
  have hm := source_mixed a h k ha0 ha9
  have hc := collar_ready_step a (9 - a + h) h (2 * k + 1)
    ha0 ha9 hb hh0 hh9
  have hgc : G (collarWord a (9 - a + h) (2 * h) (2 * k + 1)) := by
    rw [← hs.2]
    exact G_stepWord _ hs.1 hg.2.1
  have hgt : G (nearFullWord a (9 - a + h) h (2 * k + 1)) := by
    rw [← hc.2]
    exact G_stepWord _ hc.1 hgc
  have htwo : stepWord (stepWord (sourceWord a h k)) =
      nearFullWord a (9 - a + h) h (2 * k + 1) := by
    rw [hs.2]
    exact hc.2
  have hw := nearFull_width a (9 - a + h) h (2 * k + 1)
  exact ⟨hs.1, hg.2.1, hm.1, hm.2, hg.2.2.1, hc.1, hgc,
    collar_flat a (9 - a + h) h (2 * k + 1) ha0 ha9 hb hh0 hh9,
    hs.2, htwo, hgt, by omega⟩

#print axioms collar_ready_step
#print axioms collar_width
#print axioms nearFull_width
#print axioms collar_flat
#print axioms source_second
#print axioms source_mixed
#print axioms upper_two_steps

end P196.OriginalArithmeticGuard.GrowingCollarTwoStep
