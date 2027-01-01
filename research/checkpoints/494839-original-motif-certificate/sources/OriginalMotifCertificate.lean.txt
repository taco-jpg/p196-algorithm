import P196.OriginalForwardImage.TransducerLists
import P196.OriginalArithmeticGuard.CurrentBadComplement

/-!
Finite arbitrary-motif certificates for the unchanged decimal dynamics.
A phase stores a finite prefix, a nonempty number of motif copies, and a suffix.
Each edge retains exact original full states, terminal extra, and true center.
Finite cut-transport identities imply every-exponent closure. The original
six-state Bad complement supplies finite safety tests.

The short path/power/commutation adapters below reuse the source-only
MotifPump draft 731c3fe8 and the accepted path_append adapter 7f936e10.
No transducer, numeric update, admissibility, or palindrome theorem is changed.
No concrete certificate, 196 entry, or successful growing macro is asserted.
-/
namespace P196.OriginalMotifCertificate

open DecimalDigits FoldedDecimal
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalForwardImage
open P196.OriginalArithmeticGuard
  (V V_foldPrefix value_stepWord stepWord_foldPrefix)
open P196.OriginalArithmeticGuard.CurrentBadComplement
  (noBadDFA noBadDFA_accepts badWord_foldPrefix)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Finite list repetition; the recurrence is the credited MotifPump power. -/
def motifPower (B : List Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => B ++ motifPower B n

structure Frame where
  left : List Nat
  motif : List Nat
  right : List Nat
  center : Option Nat

/-- Every parameter already contains one motif copy. -/
def Frame.word (f : Frame) (k : Nat) : Word :=
  ⟨(f.left ++ motifPower f.motif (k + 1)) ++ f.right, f.center⟩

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

private theorem loop_power {s : State} {B C : List Nat}
    (h : PairPath s B C s) (n : Nat) :
    PairPath s (motifPower B n) (motifPower C n) s := by
  induction n with
  | zero => exact PairPath.nil s
  | succ n ih => exact path_append h ih

private theorem commute_power {B X C : List Nat}
    (h : B ++ X = X ++ C) (n : Nat) :
    motifPower B n ++ X = X ++ motifPower C n := by
  induction n with
  | zero => simp [motifPower]
  | succ n ih =>
    change (B ++ motifPower B n) ++ X = X ++ (C ++ motifPower C n)
    calc
      (B ++ motifPower B n) ++ X =
          B ++ (motifPower B n ++ X) := List.append_assoc _ _ _
      _ = B ++ (X ++ motifPower C n) := by rw [ih]
      _ = (B ++ X) ++ motifPower C n := (List.append_assoc _ _ _).symm
      _ = (X ++ C) ++ motifPower C n := by rw [h]
      _ = X ++ (C ++ motifPower C n) := List.append_assoc _ _ _

private theorem motifPower_add (B : List Nat) (m n : Nat) :
    motifPower B (m + n) = motifPower B m ++ motifPower B n := by
  induction m with
  | zero => simp [motifPower]
  | succ m ih =>
    simpa only [Nat.succ_add, motifPower, List.append_assoc] using
      congrArg (fun xs : List Nat => B ++ xs) ih


/-- The original paired path emits one pair letter per input pair. -/
private theorem pairPath_length {s t : State} {xs ys : List Nat}
    (h : PairPath s xs ys t) : ys.length = xs.length := by
  induction h with
  | nil s => rfl
  | cons he ht ih =>
    simpa only [List.length_cons] using congrArg Nat.succ ih

/-- Exact obstruction in the historical one-sided edge contract: a returning
prefix budget cannot fund positive exponent gain for a nonempty motif.
The corrected edge below also absorbs copies from the right output. -/
private theorem old_one_sided_cycle_no_gain
    (period : Nat) (left output motif bridge : Nat → List Nat)
    (added : Nat → Nat) (start finish : Nat → State)
    (hpath : ∀ j, j < period →
      PairPath (start j) (left j) (output j) (finish j))
    (hlayout : ∀ j, j < period →
      output j = (left (j + 1) ++ motifPower (motif j) (added j)) ++ bridge j)
    (hreturn : left period = left 0) :
    ∀ j, j < period → motif j ≠ [] → added j = 0 := by
  have hbudget : ∀ j, j < period →
      (left (j + 1)).length + (motifPower (motif j) (added j)).length +
        (bridge j).length = (left j).length := by
    intro j hj
    have h := pairPath_length (hpath j hj)
    rw [hlayout j hj] at h
    simpa only [List.length_append] using h
  have hmono : ∀ r, r ≤ period → ∀ j, j ≤ r →
      (left r).length ≤ (left j).length := by
    intro r
    induction r with
    | zero =>
      intro hr j hj
      have he : j = 0 := by omega
      subst j
      exact Nat.le_refl _
    | succ r ih =>
      intro hr j hj
      by_cases hjr : j ≤ r
      · have hp := ih (by omega) j hjr
        have hs := hbudget r (by omega)
        omega
      · have he : j = r + 1 := by omega
        subst j
        exact Nat.le_refl _
  intro j hj hmotif
  have h0 := hmono j (by omega) 0 (by omega)
  have hp := hmono period (Nat.le_refl _) (j + 1) (by omega)
  have hs := hbudget j hj
  have hr := congrArg List.length hreturn
  have hz : (motifPower (motif j) (added j)).length = 0 := by omega
  cases hm : motif j with
  | nil =>
    have hfalse : ¬ ([] : List Nat) = [] := by
      simpa only [hm] using hmotif
    exact False.elim (hfalse rfl)
  | cons a B =>
    cases ha : added j with
    | zero => rfl
    | succ k =>
      have hz' : (motifPower (a :: B) (k + 1)).length = 0 := by
        simpa only [hm, ha] using hz
      simp only [motifPower, List.length_append, List.length_cons] at hz'
      omega

/-- All paths and layout identities in an edge concern finite stored lists.
The bridge may relocate the motif cut. The natural offset is nonnegative. -/
structure MotifEdge (a b : Frame) where
  overflow : Nat
  port : State
  finish : State
  outLeft : List Nat
  outMotif : List Nat
  outRight : List Nat
  bridge : List Nat
  added : Nat
  leftAdded : Nat
  rightAdded : Nat
  added_split : added = leftAdded + rightAdded
  start_valid : overflow ≤ 1
  prefix : PairPath (initial overflow) a.left outLeft port
  loop : PairPath port a.motif outMotif port
  suffix : PairPath port a.right outRight finish
  terminal : Terminal finish a.center
  left_layout : outLeft = (b.left ++ motifPower b.motif leftAdded) ++ bridge
  bridge_layout : b.motif ++ bridge = bridge ++ outMotif
  right_layout :
    bridge ++ (outRight ++ (terminalExtra finish a.center).toList) = motifPower b.motif rightAdded ++ b.right
  center_layout : terminalCenter finish a.center = b.center

/-- Finite original path and cut conditions imply the actual step for every
motif exponent, with the original terminal contribution included exactly. -/
theorem motif_edge_sound {a b : Frame} (e : MotifEdge a b) (k : Nat) :
    Ready (a.word k) ∧ stepWord (a.word k) = b.word (k + e.added) := by
  have hp := path_append
    (path_append e.prefix (loop_power e.loop (k + 1))) e.suffix
  have hs := pairPath_semantics e.overflow e.start_valid
    ((a.left ++ motifPower a.motif (k + 1)) ++ a.right)
    ((e.outLeft ++ motifPower e.outMotif (k + 1)) ++ e.outRight)
    e.finish a.center hp e.terminal
  refine ⟨hs.1, hs.2.trans ?_⟩
  have hout :
      ((e.outLeft ++ motifPower e.outMotif (k + 1)) ++ e.outRight) ++
          (terminalExtra e.finish a.center).toList =
        (b.left ++ motifPower b.motif ((k + e.added) + 1)) ++ b.right := by
    calc
      _ = (b.left ++ motifPower b.motif e.leftAdded) ++
          ((e.bridge ++ motifPower e.outMotif (k + 1)) ++
            (e.outRight ++ (terminalExtra e.finish a.center).toList)) := by
              rw [e.left_layout]
              simp only [List.append_assoc]
      _ = (b.left ++ motifPower b.motif e.leftAdded) ++
          ((motifPower b.motif (k + 1) ++ e.bridge) ++
            (e.outRight ++ (terminalExtra e.finish a.center).toList)) := by
              rw [← commute_power e.bridge_layout (k + 1)]
      _ = (b.left ++
          (motifPower b.motif e.leftAdded ++ motifPower b.motif (k + 1))) ++
          (e.bridge ++
            (e.outRight ++ (terminalExtra e.finish a.center).toList)) := by
              simp only [List.append_assoc]
      _ = (b.left ++ motifPower b.motif (e.leftAdded + (k + 1))) ++
          (motifPower b.motif e.rightAdded ++ b.right) := by
              rw [← motifPower_add, e.right_layout]
      _ = (b.left ++
          (motifPower b.motif (e.leftAdded + (k + 1)) ++
            motifPower b.motif e.rightAdded)) ++ b.right := by
              simp only [List.append_assoc]
      _ = (b.left ++ motifPower b.motif
          ((e.leftAdded + (k + 1)) + e.rightAdded)) ++ b.right := by
              rw [← motifPower_add]
      _ = (b.left ++ motifPower b.motif ((k + e.added) + 1)) ++ b.right := by
              rw [show (e.leftAdded + (k + 1)) + e.rightAdded =
                (k + e.added) + 1 by
                  have hsplit := e.added_split
                  omega]
  change
    (⟨((e.outLeft ++ motifPower e.outMotif (k + 1)) ++ e.outRight) ++
        (terminalExtra e.finish a.center).toList,
      terminalCenter e.finish a.center⟩ : Word) = b.word (k + e.added)
  unfold Frame.word
  rw [hout, e.center_layout]

private theorem monitor_power {N : Nat} (M : DFA N) (s : Fin N)
    (B : List Nat) (h : M.run s B = s) (k : Nat) :
    M.run s (motifPower B k) = s := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simpa only [motifPower, M.run_append, h] using ih

/-- A finite set of frames, finite original path witnesses, and finite
tests in the original current-Bad complement. No infinite orbit premise. -/
structure MotifCertificate (p : Nat) where
  frame : Fin p → Frame
  next : Fin p → Fin p
  edge : ∀ i, MotifEdge (frame i) (frame (next i))
  safe_base : ∀ i, noBadDFA.accepts ((frame i).word 0)
  safety_loop : ∀ i,
    noBadDFA.run (noBadDFA.run noBadDFA.start
      ((frame i).left ++ (frame i).motif)) (frame i).motif =
    noBadDFA.run noBadDFA.start ((frame i).left ++ (frame i).motif)

/-- Each finite monitor loop retains the original two forbidden-pattern
tests for every exponent; genuine original readiness comes from the paths. -/
theorem motif_family_safe {p : Nat} (C : MotifCertificate p)
    (i : Fin p) (k : Nat) :
    Ready ((C.frame i).word k) ∧ ¬ FiniteBad ((C.frame i).word k) := by
  have hr := (motif_edge_sound (C.edge i) k).1
  let f := C.frame i
  let s := noBadDFA.run noBadDFA.start (f.left ++ f.motif)
  have hlo : noBadDFA.run s f.motif = s := C.safety_loop i
  have hp := monitor_power noBadDFA s f.motif hlo k
  have hrun :
      noBadDFA.run noBadDFA.start ((f.left ++ motifPower f.motif (k + 1)) ++
        f.right) = noBadDFA.run s f.right := by
    rw [motifPower, ← List.append_assoc f.left f.motif (motifPower f.motif k),
      noBadDFA.run_append, noBadDFA.run_append]
    exact congrArg (fun a => noBadDFA.run a f.right) hp
  have haccept : noBadDFA.accepts (f.word k) := by
    change noBadDFA.final
      (noBadDFA.run noBadDFA.start
        ((f.left ++ motifPower f.motif (k + 1)) ++ f.right)) f.center = true
    rw [hrun]
    have hb := C.safe_base i
    change noBadDFA.final
      (noBadDFA.run noBadDFA.start
        ((f.left ++ motifPower f.motif (0 + 1)) ++ f.right)) f.center = true at hb
    dsimp only [s]
    simpa only [motifPower, List.append_nil, noBadDFA.run_append] using hb
  exact ⟨hr, (noBadDFA_accepts (f.word k)).mp haccept⟩

/-- A supplied finite motif certificate yields an ordinary finite numeric
Lychrel seed, via the existing original symbolic-language soundness theorem. -/
theorem motif_family_sound {p : Nat} (C : MotifCertificate p)
    (i : Fin p) (k : Nat) :
    Lychrel196.IsLychrel (V ((C.frame i).word k)) := by
  let A : Nat → (Nat → Nat) → Prop := fun L q =>
    Admissible L q ∧ ∃ (j : Fin p) (r : Nat),
      foldPrefix L q = (C.frame j).word r
  have hclosed : ∀ L q, A L q →
      A (nextWidth q L) (nextColumns q L) := by
    rintro L q ⟨ha, j, r, he⟩
    refine ⟨NormalizationBridge.admissible_next q L ha,
      C.next j, r + (C.edge j).added, ?_⟩
    rw [← stepWord_foldPrefix ha, he]
    exact (motif_edge_sound (C.edge j) r).2
  have hsafe : ∀ L q, A L q → ¬ BadWord L q := by
    rintro L q ⟨ha, j, r, he⟩ hb
    have hf := badWord_foldPrefix ha hb
    rw [he] at hf
    exact (motif_family_safe C j r).2 hf
  have hr := (motif_family_safe C i k).1
  change Lychrel196.IsLychrel
    (value (columns ((C.frame i).word k)) (width ((C.frame i).word k)))
  exact symbolic_language_seed_sound A hclosed hsafe
    (width ((C.frame i).word k)) (columns ((C.frame i).word k))
    (ready_admissible hr) ⟨ready_admissible hr, i, k, ready_fold hr⟩

/-- Literal196 composition retains an exact finite original-row entry and
the inclusive numeric prefix. It supplies no certificate or entry witness. -/
theorem decimal196_of_finite_motif_certificate
    {p : Nat} (C : MotifCertificate p) (i : Fin p) (k n : Nat)
    (L : Nat) (q d : Nat → Nat)
    (hcan : Canonical (Lychrel196.orbit 196 n) d L)
    (hrep : ∀ j, j < L → columnSum d L j = q j)
    (ha : Admissible L q)
    (hentry : foldPrefix L q = (C.frame i).word k)
    (hprefix : ∀ j, j ≤ n →
      ¬ Lychrel196.Palindrome (Lychrel196.orbit 196 j)) :
    Lychrel196.Decimal196Conjecture := by
  have he : Lychrel196.step (Lychrel196.orbit 196 n) =
      V ((C.frame i).word k) := by
    calc
      _ = value q L := step_eq_word_value _ d q L hcan hrep
      _ = V (foldPrefix L q) := (V_foldPrefix ha).symm
      _ = V ((C.frame i).word k) := congrArg V hentry
  have htail : Lychrel196.IsLychrel
      (Lychrel196.step (Lychrel196.orbit 196 n)) := by
    rw [he]
    exact motif_family_sound C i k
  intro j
  by_cases hj : j ≤ n
  · exact hprefix j hj
  · have hsplit : (n + 1) + (j - (n + 1)) = j := by omega
    have h := htail (j - (n + 1))
    have hstep : Lychrel196.orbit 196 (n + 1) =
        Lychrel196.step (Lychrel196.orbit 196 n) := rfl
    rw [← hstep, ← LychrelCertificates.orbit_add, hsplit] at h
    exact h

#print axioms motif_edge_sound
#print axioms motif_family_safe
#print axioms motif_family_sound
#print axioms decimal196_of_finite_motif_certificate

end P196.OriginalMotifCertificate
