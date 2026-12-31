import P196.FoldedDFAMonitor.FinitePrefixCertificate.Core

/-!
Finite subset construction for the original folded-word DFA interface.
The state enumeration is an explicit finite list. No state-count bound,
table evaluation, or executable powerset search is required.
-/
namespace P196.OriginalForwardImage
open Agent107.FoldedTransducer Agent107.FoldedDFA

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

abbrev Mask (n : Nat) := Fin n → Bool

def maskCons {n : Nat} (b : Bool) (f : Mask n) : Mask (n+1) :=
  Fin.cases b f

def allMasks : (n : Nat) → List (Mask n)
  | 0 => [fun i => Fin.elim0 i]
  | n+1 => (allMasks n).flatMap
      (fun f => [maskCons false f, maskCons true f])

theorem allMasks_complete (n : Nat) (f : Mask n) :
    f ∈ allMasks n := by
  induction n with
  | zero =>
    apply List.mem_singleton.mpr
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    let tail : Mask n := fun i => f i.succ
    have ht : tail ∈ allMasks n := ih tail
    change f ∈ (allMasks n).flatMap _
    apply List.mem_flatMap.mpr
    refine ⟨tail, ht, ?_⟩
    have he : f = maskCons (f 0) tail := by
      funext i
      refine Fin.cases ?_ ?_ i
      · rfl
      · intro j
        rfl
    cases hb : f 0 with
    | false =>
      have h : f = maskCons false tail := by
        simpa only [hb] using he
      exact List.mem_cons.mpr (Or.inl h)
    | true =>
      have h : f = maskCons true tail := by
        simpa only [hb] using he
      exact List.mem_cons.mpr (Or.inr
        (List.mem_cons.mpr (Or.inl h)))

structure NFA (S : Type) where
  states : List S
  complete : ∀ s, s ∈ states
  start : S → Prop
  step : S → Nat → S → Prop
  final : S → Option Nat → Prop

namespace NFA
variable {S : Type}

inductive Path (M : NFA S) : S → List Nat → S → Prop
  | nil (s : S) : Path M s [] s
  | cons {s t u : S} {a : Nat} {xs : List Nat}
      (edge : M.step s a t) (tail : Path M t xs u) :
      Path M s (a :: xs) u

theorem path_nil_iff (M : NFA S) (s t : S) :
    Path M s [] t ↔ s = t := by
  constructor
  · intro h
    cases h
    rfl
  · intro h
    subst t
    exact Path.nil s

theorem path_cons_iff (M : NFA S) (s t : S) (a : Nat) (xs : List Nat) :
    Path M s (a :: xs) t ↔
      ∃ u, M.step s a u ∧ Path M u xs t := by
  constructor
  · intro h
    cases h with
    | cons edge tail => exact ⟨_, edge, tail⟩
  · rintro ⟨u, he, hp⟩
    exact Path.cons he hp

def accepts (M : NFA S) (w : Word) : Prop :=
  ∃ s t, M.start s ∧ Path M s w.pairs t ∧ M.final t w.center

def stateAt (M : NFA S) (i : Fin M.states.length) : S :=
  M.states.get i

theorem stateAt_surjective (M : NFA S) (s : S) :
    ∃ i, M.stateAt i = s :=
  List.get_of_mem (M.complete s)

noncomputable def startMask (M : NFA S) : Mask M.states.length := by
  classical
  exact fun i => decide (M.start (M.stateAt i))

noncomputable def move (M : NFA S) (u : Mask M.states.length)
    (a : Nat) : Mask M.states.length := by
  classical
  exact fun j => decide (∃ i, u i = true ∧
    M.step (M.stateAt i) a (M.stateAt j))

noncomputable def runMask (M : NFA S) (u : Mask M.states.length)
    (xs : List Nat) : Mask M.states.length :=
  xs.foldl M.move u

def Saturated (M : NFA S) (u : Mask M.states.length) : Prop :=
  ∀ i j, M.stateAt i = M.stateAt j → u i = u j

theorem startMask_saturated (M : NFA S) : M.Saturated M.startMask := by
  intro i j h
  simp only [startMask, h]

theorem move_saturated (M : NFA S) (u : Mask M.states.length)
    (a : Nat) : M.Saturated (M.move u a) := by
  intro i j h
  simp only [move, h]

theorem runMask_path (M : NFA S) (u : Mask M.states.length)
    (xs : List Nat) (hu : M.Saturated u) (j : Fin M.states.length) :
    M.runMask u xs j = true ↔
      ∃ i, u i = true ∧ Path M (M.stateAt i) xs (M.stateAt j) := by
  classical
  induction xs generalizing u with
  | nil =>
    change u j = true ↔ _
    constructor
    · intro h
      exact ⟨j, h, Path.nil _⟩
    · rintro ⟨i, hi, hp⟩
      have he := (path_nil_iff M _ _).mp hp
      rw [← hu i j he]
      exact hi
  | cons a xs ih =>
    change M.runMask (M.move u a) xs j = true ↔ _
    rw [ih _ (M.move_saturated u a)]
    constructor
    · rintro ⟨k, hk, hp⟩
      obtain ⟨i, hi, he⟩ := of_decide_eq_true hk
      exact ⟨i, hi, Path.cons he hp⟩
    · rintro ⟨i, hi, hp⟩
      obtain ⟨s, he, ht⟩ := (path_cons_iff M _ _ a xs).mp hp
      obtain ⟨k, hk⟩ := M.stateAt_surjective s
      refine ⟨k, ?_, ?_⟩
      · apply decide_eq_true
        exact ⟨i, hi, by simpa only [hk] using he⟩
      · simpa only [hk] using ht

noncomputable def maskStates (M : NFA S) : List (Mask M.states.length) :=
  M.startMask :: allMasks M.states.length

theorem maskStates_complete (M : NFA S) (u : Mask M.states.length) :
    u ∈ M.maskStates :=
  List.mem_cons_of_mem _ (allMasks_complete _ u)

noncomputable def encodeMask (M : NFA S) (u : Mask M.states.length) :
    Fin M.maskStates.length :=
  Classical.choose (List.get_of_mem (M.maskStates_complete u))

noncomputable def decodeMask (M : NFA S) (i : Fin M.maskStates.length) :
    Mask M.states.length :=
  M.maskStates.get i

theorem decode_encodeMask (M : NFA S) (u : Mask M.states.length) :
    M.decodeMask (M.encodeMask u) = u :=
  Classical.choose_spec (List.get_of_mem (M.maskStates_complete u))

noncomputable def determinize (M : NFA S) : DFA M.maskStates.length := by
  classical
  exact {
    positive := by simp only [maskStates, List.length_cons]; omega
    step := fun i a => M.encodeMask (M.move (M.decodeMask i) a)
    final := fun i c => decide (∃ j,
      M.decodeMask i j = true ∧ M.final (M.stateAt j) c)
  }

theorem decode_run (M : NFA S) (i : Fin M.maskStates.length)
    (xs : List Nat) :
    M.decodeMask (M.determinize.run i xs) =
      M.runMask (M.decodeMask i) xs := by
  induction xs generalizing i with
  | nil => rfl
  | cons a xs ih =>
    rw [DFA.run_cons, ih]
    change M.runMask
      (M.decodeMask (M.encodeMask (M.move (M.decodeMask i) a))) xs = _
    rw [decode_encodeMask]
    rfl

theorem determinize_accepts (M : NFA S) (w : Word) :
    M.determinize.accepts w ↔ M.accepts w := by
  classical
  change decide (∃ j,
    M.decodeMask (M.determinize.run M.determinize.start w.pairs) j = true ∧
      M.final (M.stateAt j) w.center) = true ↔ _
  rw [decide_eq_true_eq, decode_run]
  have hs : M.decodeMask M.determinize.start = M.startMask := rfl
  rw [hs]
  constructor
  · rintro ⟨j, hj, hf⟩
    obtain ⟨i, hi, hp⟩ :=
      (M.runMask_path M.startMask w.pairs M.startMask_saturated j).mp hj
    refine ⟨M.stateAt i, M.stateAt j, ?_, hp, hf⟩
    exact of_decide_eq_true hi
  · rintro ⟨s, t, hs, hp, hf⟩
    obtain ⟨i, hi⟩ := M.stateAt_surjective s
    obtain ⟨j, hj⟩ := M.stateAt_surjective t
    refine ⟨j, ?_, by simpa only [hj] using hf⟩
    apply (M.runMask_path M.startMask w.pairs M.startMask_saturated j).mpr
    refine ⟨i, ?_, ?_⟩
    · apply decide_eq_true
      simpa only [hi] using hs
    · simpa only [hi, hj] using hp

theorem exists_dfa (M : NFA S) :
    ∃ K (B : DFA K), ∀ w, B.accepts w ↔ M.accepts w :=
  ⟨M.maskStates.length, M.determinize, M.determinize_accepts⟩

end NFA

#print axioms allMasks_complete
#print axioms NFA.stateAt_surjective
#print axioms NFA.runMask_path
#print axioms NFA.decode_encodeMask
#print axioms NFA.decode_run
#print axioms NFA.determinize_accepts
#print axioms NFA.exists_dfa

end P196.OriginalForwardImage
