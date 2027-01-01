import P196.Automata.FoldedTransducer.HomogeneousIntervals.NineInterior

/-!
Exact original-state insertion for the constant scalar labels outside 9/18.
The contracted-core constant-band theorems are not used as a full-word
insertion rule. Two actual adjacent cells identify the original cut state;
a literal self-loop then preserves all exterior and terminal data.
-/
namespace P196.OriginalArithmeticGuard.OriginalScalarInterior

open DecimalDigits FoldedDecimal
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalForwardImage
open P196.OriginalArithmeticGuard.OriginalEighteenInterior
open P196.OriginalArithmeticGuard.OriginalNineInterior

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- The remaining original coefficient labels; 9 and 18 use existing rules. -/
def ScalarLabel (digit : Nat) : Prop :=
  digit ≤ 8 ∨ (10 ≤ digit ∧ digit ≤ 17)

def scalarBit (digit : Nat) : Nat := if digit ≤ 8 then 0 else 1

def scalarDigit (digit : Nat) : Nat :=
  if digit ≤ 8 then 2 * digit else 2 * (digit - 9)

def scalarState (overflow digit : Nat) : State :=
  ⟨overflow, scalarBit digit, scalarBit digit,
    if overflow = 0 then -1 else Int.ofNat ((digit + scalarBit digit) % 10),
    true⟩

theorem scalar_label_next (digit : Nat) (hd : ScalarLabel digit) :
    ScalarLabel (scalarDigit digit) := by
  rcases hd with hlow | ⟨hlo, hhi⟩
  · simp only [scalarDigit, if_pos hlow, ScalarLabel]
    omega
  · have hn : ¬ digit ≤ 8 := by omega
    simp only [scalarDigit, if_neg hn, ScalarLabel]
    omega

/-- A genuine original self-loop, including the original G-delay field. -/
theorem scalar_loop (b digit : Nat) (hd : ScalarLabel digit) :
    Transition (scalarState b digit) digit (scalarState b digit) ∧
      emit (scalarState b digit) digit (scalarBit digit) = scalarDigit digit := by
  have hbound : digit ≤ 18 := by rcases hd with h | ⟨h, h'⟩ <;> omega
  have hbit : scalarBit digit ≤ 1 := by
    unfold scalarBit
    split <;> omega
  have hdiv : (digit + scalarBit digit) / 10 = scalarBit digit := by
    rcases hd with hlow | ⟨hlo, hhi⟩
    · simp only [scalarBit, if_pos hlow, Nat.add_zero]
      omega
    · have hn : ¬ digit ≤ 8 := by omega
      simp only [scalarBit, if_neg hn]
      omega
  have hdouble :
      (digit + scalarBit digit) % 10 + (digit + scalarBit digit) % 10 =
        scalarDigit digit := by
    rcases hd with hlow | ⟨hlo, hhi⟩
    · simp only [scalarBit, scalarDigit, if_pos hlow, Nat.add_zero]
      omega
    · have hn : ¬ digit ≤ 8 := by omega
      simp only [scalarBit, scalarDigit, if_neg hn]
      omega
  constructor
  · refine ⟨hbound, ?_, hbit, ?_, ?_⟩
    · simp [scalarState]
    · simpa only [scalarState] using hdiv
    · simp only [nextState, scalarState, hdiv]
  · by_cases hb : b = 0
    · simp only [emit, scalarState, hb, if_true]
      exact hdouble
    · simp only [emit, scalarState, hb, if_false]
      change (digit + scalarBit digit) % 10 +
        (digit + scalarBit digit) % 10 = scalarDigit digit
      exact hdouble

theorem two_scalar_state {s t u : State} (digit : Nat)
    (hd : ScalarLabel digit) (hs : s.low ≤ 1)
    (hfirst : Transition s digit t) (hsecond : Transition t digit u) :
    t = scalarState s.overflow digit := by
  have hh : t.high = scalarBit digit := by
    have hu := hsecond.2.2.1
    have he := hsecond.2.2.2.1
    rcases hd with hlow | ⟨hlo, hhi⟩
    · simp only [scalarBit, if_pos hlow]
      omega
    · have hn : ¬ digit ≤ 8 := by omega
      simp only [scalarBit, if_neg hn]
      omega
  have hl : (digit + s.low) / 10 = scalarBit digit := by
    rcases hd with hlow | ⟨hlo, hhi⟩
    · simp only [scalarBit, if_pos hlow]
      omega
    · have hn : ¬ digit ≤ 8 := by omega
      simp only [scalarBit, if_neg hn]
      omega
  calc
    t = nextState s digit t.high := hfirst.2.2.2.2
    _ = scalarState s.overflow digit := by
      simp only [nextState, scalarState, hh, hl]

theorem actual_two_scalar (L : Nat) (q : Nat → Nat)
    (ha : Admissible L q) (digit : Nat) (hd : ScalarLabel digit)
    (i : Nat) (hi : i + 1 < L / 2)
    (hfirst : q i = digit) (hsecond : q (i + 1) = digit) :
    actualState L q (i + 1) = scalarState (carry q L) digit := by
  have hs : (actualState L q i).low ≤ 1 :=
    carry_bounded q L ha.2.2.1 i (by omega)
  have he := actual_transition L q ha i (by omega)
  have hf := actual_transition L q ha (i + 1) hi
  rw [hfirst] at he
  rw [hsecond] at hf
  exact two_scalar_state digit hd hs he hf

/- Literal reuse of the private append helper in the qualified nine source.
No new path semantics or generic pumping principle is claimed here. -/
private theorem path_append {s t : State} {xs ys : List Nat}
    (hp : PairPath s xs ys t) :
    ∀ {u : State} {zs ws : List Nat}, PairPath t zs ws u →
      PairPath s (xs ++ zs) (ys ++ ws) u := by
  induction hp with
  | nil s =>
      intro u zs ws hq
      exact hq
  | cons he ht ih =>
      intro u zs ws hq
      exact PairPath.cons he (ih hq)

theorem scalar_path (b digit n : Nat) (hd : ScalarLabel digit) :
    PairPath (scalarState b digit) (List.replicate n digit)
      (List.replicate n (scalarDigit digit)) (scalarState b digit) := by
  induction n with
  | zero => exact PairPath.nil _
  | succ n ih =>
      have h := PairPath.cons (scalar_loop b digit hd).1 ih
      change PairPath (scalarState b digit) (digit :: List.replicate n digit)
        (emit (scalarState b digit) digit (scalarBit digit) ::
          List.replicate n (scalarDigit digit)) (scalarState b digit) at h
      rw [(scalar_loop b digit hd).2] at h
      simpa only [List.replicate_succ] using h

theorem scalar_transfer (b digit n : Nat) (hb : b ≤ 1)
    (hd : ScalarLabel digit)
    (left right left' right' : List Nat) (center : Option Nat) (t : State)
    (hp : PairPath (initial b) left left' (scalarState b digit))
    (hq : PairPath (scalarState b digit) right right' t)
    (ht : Terminal t center) :
    Ready (blockWord digit left right center n) ∧
      stepWord (blockWord digit left right center n) =
        blockWord (scalarDigit digit) left'
          (right' ++ (terminalExtra t center).toList)
          (terminalCenter t center) n := by
  have hp' := path_append hp (path_append (scalar_path b digit n hd) hq)
  have h := pairPath_semantics b hb
    (left ++ (List.replicate n digit ++ right))
    (left' ++ (List.replicate n (scalarDigit digit) ++ right')) t center hp' ht
  simpa only [blockWord, List.append_assoc] using h

/-- Insert scalar stock between the two supplied actual equal coefficients.
The unchanged suffix retains the second anchor and the true original terminal. -/
theorem actual_scalar_insertion (L : Nat) (q : Nat → Nat)
    (ha : Admissible L q) (digit : Nat) (hd : ScalarLabel digit)
    (i : Nat) (hi : i + 1 < L / 2)
    (hfirst : q i = digit) (hsecond : q (i + 1) = digit) (n : Nat) :
    Ready (blockWord digit (inputWindow q 0 (i + 1))
      (inputWindow q (i + 1) (L / 2 - (i + 1))) (inputCenter L q) n) ∧
      stepWord (blockWord digit (inputWindow q 0 (i + 1))
        (inputWindow q (i + 1) (L / 2 - (i + 1))) (inputCenter L q) n) =
        blockWord (scalarDigit digit) (outputWindow L q 0 (i + 1))
          (outputWindow L q (i + 1) (L / 2 - (i + 1)) ++
            (terminalExtra (actualState L q (L / 2)) (inputCenter L q)).toList)
          (terminalCenter (actualState L q (L / 2)) (inputCenter L q)) n := by
  have hb : carry q L ≤ 1 :=
    carry_bounded q L ha.2.2.1 L (Nat.le_refl L)
  have hstate := actual_two_scalar L q ha digit hd i hi hfirst hsecond
  have hp : PairPath (initial (carry q L))
      (inputWindow q 0 (i + 1)) (outputWindow L q 0 (i + 1))
      (scalarState (carry q L) digit) := by
    have h := PairPath.ofFn (i + 1) q (actualState L q)
      (fun j hj => actual_transition L q ha j (by omega))
    rw [actual_initial L q ha, hstate] at h
    simpa only [inputWindow, outputWindow, Nat.zero_add] using h
  have hq : PairPath (scalarState (carry q L) digit)
      (inputWindow q (i + 1) (L / 2 - (i + 1)))
      (outputWindow L q (i + 1) (L / 2 - (i + 1)))
      (actualState L q (L / 2)) := by
    have h := PairPath.ofFn (L / 2 - (i + 1))
      (fun j => q (i + 1 + j)) (fun j => actualState L q (i + 1 + j))
      (fun j hj => actual_transition L q ha (i + 1 + j) (by omega))
    have hend : i + 1 + (L / 2 - (i + 1)) = L / 2 := by omega
    simp only [Nat.add_zero, hend, hstate] at h
    simpa only [inputWindow, outputWindow, Nat.add_assoc] using h
  exact scalar_transfer (carry q L) digit n hb hd
    (inputWindow q 0 (i + 1))
    (inputWindow q (i + 1) (L / 2 - (i + 1)))
    (outputWindow L q 0 (i + 1))
    (outputWindow L q (i + 1) (L / 2 - (i + 1)))
    (inputCenter L q) (actualState L q (L / 2)) hp hq
    (actual_terminal L q ha)

#print axioms scalar_label_next
#print axioms scalar_loop
#print axioms two_scalar_state
#print axioms actual_two_scalar
#print axioms scalar_path
#print axioms scalar_transfer
#print axioms actual_scalar_insertion

end P196.OriginalArithmeticGuard.OriginalScalarInterior
