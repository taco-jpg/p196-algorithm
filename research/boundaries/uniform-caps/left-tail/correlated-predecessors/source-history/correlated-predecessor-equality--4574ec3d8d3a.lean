import P196.OriginalCountObserver.CorrelatedPredecessors

/-!
Equality and finite-prefix certificates for the original weighted observer.
A certificate lists exact reached layers only along the displayed words.
It does not assert that those layers form a globally closed DFA.

The existing subset enumeration repeats its initial mask. Therefore equality
of complete decoded prefix observations is transported back to the selected
DFA indices only after at least one input pair. Both fixed conflict switches
have nonempty pair words.
-/
namespace P196.OriginalCountObserver.CorrelatedPredecessorEquality

open Agent107.FoldedTransducer Agent107.FoldedDFA
open P196.OriginalForwardImage
open P196.OriginalCountObserver.CorrelatedPredecessors

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- The complete prefix observation includes every live and terminal-extra
node, even when that node does not accept the displayed output center. -/
def prefixObservation {B P : Nat} (A : DFA B) (M : DFA P) (w : Word) :
    (Node B P → Prop) × Option Nat :=
  ((fun s => ∃ t, (machine A M).start t ∧
    NFA.Path (machine A M) t w.pairs s), w.center)

private theorem bool_eq_of_true_iff (a b : Bool)
    (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b
  · rfl
  · have he : false = true := h.mpr rfl
    cases he
  · have he : false = true := h.mp rfl
    cases he
  · rfl

private theorem decoded_prefix_iff {B P : Nat} (A : DFA B) (M : DFA P)
    (w : Word) (i : Fin (machine A M).states.length) :
    (machine A M).decodeMask
      ((observer A M).run (observer A M).start w.pairs) i = true ↔
      (prefixObservation A M w).1 ((machine A M).stateAt i) := by
  classical
  let T := machine A M
  change T.decodeMask (T.determinize.run T.determinize.start w.pairs) i = true ↔
    ∃ t, T.start t ∧ NFA.Path T t w.pairs (T.stateAt i)
  rw [T.decode_run]
  have hstart : T.decodeMask T.determinize.start = T.startMask := rfl
  rw [hstart, T.runMask_path T.startMask w.pairs T.startMask_saturated i]
  constructor
  · rintro ⟨j, hj, hp⟩
    exact ⟨T.stateAt j, of_decide_eq_true hj, hp⟩
  · rintro ⟨t, ht, hp⟩
    obtain ⟨j, hj⟩ := T.stateAt_surjective t
    refine ⟨j, ?_, ?_⟩
    · apply decide_eq_true
      simpa only [hj] using ht
    · simpa only [hj] using hp

private theorem run_encoded {S : Type} (T : NFA S)
    (u : Mask T.states.length) (xs : List Nat) :
    T.determinize.run (T.encodeMask u) xs =
      T.encodeMask (T.decodeMask (T.determinize.run (T.encodeMask u) xs)) := by
  induction xs generalizing u with
  | nil =>
    rw [DFA.run_nil, T.decode_encodeMask]
  | cons a xs ih =>
    rw [DFA.run_cons]
    exact ih (T.move (T.decodeMask (T.encodeMask u)) a)

private theorem nonempty_run_encoded {B P : Nat} (A : DFA B) (M : DFA P)
    (w : Word) (hne : w.pairs ≠ []) :
    (observer A M).run (observer A M).start w.pairs =
      (machine A M).encodeMask ((machine A M).decodeMask
        ((observer A M).run (observer A M).start w.pairs)) := by
  let T := machine A M
  change T.determinize.run T.determinize.start w.pairs =
    T.encodeMask (T.decodeMask (T.determinize.run T.determinize.start w.pairs))
  cases hw : w.pairs with
  | nil => exact False.elim (hne hw)
  | cons a xs =>
    simpa only [hw, DFA.run_cons] using
      (run_encoded T (T.move (T.decodeMask T.determinize.start) a) xs)

/-- Complete prefix-set equality gives actual DFA state equality, not merely
equality of the completed predecessor signature. -/
theorem observation_eq_of_prefix_eq {B P : Nat} (A : DFA B) (M : DFA P)
    (v w : Word) (hv : v.pairs ≠ []) (hw : w.pairs ≠ [])
    (he : prefixObservation A M v = prefixObservation A M w) :
    observation (observer A M) v = observation (observer A M) w := by
  let T := machine A M
  have hs := congrArg Prod.fst he
  have hc : v.center = w.center := congrArg Prod.snd he
  have hm : T.decodeMask ((observer A M).run (observer A M).start v.pairs) =
      T.decodeMask ((observer A M).run (observer A M).start w.pairs) := by
    funext i
    apply bool_eq_of_true_iff
    constructor
    · intro hi
      have hp := (decoded_prefix_iff A M v i).mp hi
      have ht := Eq.mp (congrFun hs (T.stateAt i)) hp
      exact (decoded_prefix_iff A M w i).mpr ht
    · intro hi
      have hp := (decoded_prefix_iff A M w i).mp hi
      have ht := Eq.mp (congrFun hs (T.stateAt i)).symm hp
      exact (decoded_prefix_iff A M v i).mpr ht
  apply Prod.ext
  · exact (nonempty_run_encoded A M v hv).trans
      ((congrArg T.encodeMask hm).trans (nonempty_run_encoded A M w hw).symm)
  · exact hc

/-- One exact layer update. No restriction on transitions from later,
unlisted layers is asserted. -/
def LayerStep {B P : Nat} (A : DFA B) (M : DFA P)
    (u : List (Node B P)) (a : Nat) (v : List (Node B P)) : Prop :=
  ∀ t, t ∈ v ↔ ∃ s, s ∈ u ∧ (machine A M).step s a t

inductive LayerRun {B P : Nat} (A : DFA B) (M : DFA P) :
    List (Node B P) → List Nat → List (Node B P) → Prop where
  | nil (u : List (Node B P)) : LayerRun A M u [] u
  | cons {u v z : List (Node B P)} {a : Nat} {xs : List Nat}
      (move : LayerStep A M u a v) (tail : LayerRun A M v xs z) :
      LayerRun A M u (a :: xs) z

theorem layerRun_path {B P : Nat} (A : DFA B) (M : DFA P)
    {u v : List (Node B P)} {xs : List Nat}
    (hr : LayerRun A M u xs v) :
    ∀ t, t ∈ v ↔ ∃ s, s ∈ u ∧ NFA.Path (machine A M) s xs t := by
  induction hr with
  | nil u =>
    intro t
    constructor
    · intro ht
      exact ⟨t, ht, NFA.Path.nil t⟩
    · rintro ⟨s, hs, hp⟩
      have he := (NFA.path_nil_iff (machine A M) s t).mp hp
      simpa only [he] using hs
  | cons move tail ih =>
    intro t
    constructor
    · intro ht
      obtain ⟨b, hb, hp⟩ := (ih t).mp ht
      obtain ⟨s, hs, he⟩ := (move b).mp hb
      exact ⟨s, hs, NFA.Path.cons he hp⟩
    · rintro ⟨s, hs, hp⟩
      obtain ⟨b, he, ht⟩ := (NFA.path_cons_iff (machine A M) _ _ _ _).mp hp
      exact (ih t).mpr ⟨b, (move b).mpr ⟨s, hs, he⟩, ht⟩

def InitialLayer {B P : Nat} (A : DFA B) (M : DFA P)
    (u : List (Node B P)) : Prop :=
  ∀ s, s ∈ u ↔ (machine A M).start s

def PrefixCertificate {B P : Nat} (A : DFA B) (M : DFA P)
    (xs : List Nat) (v : List (Node B P)) : Prop :=
  ∃ u, InitialLayer A M u ∧ LayerRun A M u xs v

theorem prefixCertificate_path {B P : Nat} (A : DFA B) (M : DFA P)
    (w : Word) (v : List (Node B P))
    (h : PrefixCertificate A M w.pairs v) :
    ∀ s, s ∈ v ↔ (prefixObservation A M w).1 s := by
  obtain ⟨u, hu, hr⟩ := h
  intro s
  constructor
  · intro hs
    obtain ⟨t, ht, hp⟩ := (layerRun_path A M hr s).mp hs
    exact ⟨t, (hu t).mp ht, hp⟩
  · rintro ⟨t, ht, hp⟩
    exact (layerRun_path A M hr s).mpr ⟨t, (hu t).mpr ht, hp⟩

/-- Two finite row certificates ending in the same exact layer give complete
prefix equality. Unreachable states outside these paths need no bank index. -/
theorem prefix_eq_of_certificates {B P : Nat} (A : DFA B) (M : DFA P)
    (v w : Word) (out : List (Node B P))
    (hv : PrefixCertificate A M v.pairs out)
    (hw : PrefixCertificate A M w.pairs out)
    (hc : v.center = w.center) :
    prefixObservation A M v = prefixObservation A M w := by
  apply Prod.ext
  · funext s
    exact propext ((prefixCertificate_path A M v out hv s).symm.trans
      (prefixCertificate_path A M w out hw s))
  · exact hc

theorem observation_eq_of_certificates {B P : Nat} (A : DFA B) (M : DFA P)
    (v w : Word) (out : List (Node B P))
    (hv : PrefixCertificate A M v.pairs out)
    (hw : PrefixCertificate A M w.pairs out)
    (hc : v.center = w.center)
    (hvn : v.pairs ≠ []) (hwn : w.pairs ≠ []) :
    observation (observer A M) v = observation (observer A M) w :=
  observation_eq_of_prefix_eq A M v w hvn hwn
    (prefix_eq_of_certificates A M v w out hv hw hc)

/-- This is the direction needed to transport a collision to a predicate.
It is deliberately distinct from the earlier signature-refinement theorem. -/
def FactorsThrough {T : Type} (P : Word → Prop) (f : Word → T) : Prop :=
  ∀ v w, f v = f w → (P v ↔ P w)

/-- Exact pair count remains an external observation coordinate. -/
def Counted {T : Type} (f : Word → T) (w : Word) : Nat × T :=
  (w.pairs.length, f w)

theorem predicate_switch_of_certificates {B P : Nat}
    (A : DFA B) (M : DFA P) (Q : Word → Prop)
    (hQ : FactorsThrough Q (Counted (observation (observer A M))))
    (v w : Word) (out : List (Node B P))
    (hv : PrefixCertificate A M v.pairs out)
    (hw : PrefixCertificate A M w.pairs out)
    (hc : v.center = w.center) (hn : v.pairs.length = w.pairs.length)
    (hvn : v.pairs ≠ []) (hwn : w.pairs ≠ []) :
    Q v → Q w :=
  (hQ v w (Prod.ext hn
    (observation_eq_of_certificates A M v w out hv hw hc hvn hwn))).mp

/-- Complete depth-two prefix certificates also give exact semantic S2
equality. This does not assert that every S2 realizer identifies the words. -/
theorem depth_two_signature_eq_of_certificates {N : Nat} (A : DFA N)
    (v w : Word) (out : List (Node N (machine A A).maskStates.length))
    (hv : PrefixCertificate A (observer A A) v.pairs out)
    (hw : PrefixCertificate A (observer A A) w.pairs out)
    (hc : v.center = w.center)
    (hvn : v.pairs ≠ []) (hwn : w.pairs ≠ []) :
    signature A 2 v = signature A 2 w := by
  have h0 : Refines A (signature A 0) := by
    intro x y hxy
    exact hxy
  have h1 := observer_refines_successor A A 0 h0
  have h2 := observer_refines_successor A (observer A A) 1 h1
  exact h2 v w
    (observation_eq_of_certificates A (observer A A) v w out hv hw hc hvn hwn)

theorem signature_predicate_switch_of_certificates {N : Nat} (A : DFA N)
    (Q : Word → Prop) (hQ : FactorsThrough Q (Counted (signature A 2)))
    (v w : Word) (out : List (Node N (machine A A).maskStates.length))
    (hv : PrefixCertificate A (observer A A) v.pairs out)
    (hw : PrefixCertificate A (observer A A) w.pairs out)
    (hc : v.center = w.center) (hn : v.pairs.length = w.pairs.length)
    (hvn : v.pairs ≠ []) (hwn : w.pairs ≠ []) :
    Q v → Q w :=
  (hQ v w (Prod.ext hn
    (depth_two_signature_eq_of_certificates A v w out hv hw hc hvn hwn))).mp

#print axioms observation_eq_of_prefix_eq
#print axioms prefixCertificate_path
#print axioms observation_eq_of_certificates
#print axioms predicate_switch_of_certificates
#print axioms depth_two_signature_eq_of_certificates
#print axioms signature_predicate_switch_of_certificates

end P196.OriginalCountObserver.CorrelatedPredecessorEquality
