import P196.OriginalCountObserver.SubsetFibreInverse
import P196.OriginalCountObserver.SubsetFibrePrefixMatching

/-!
Certificate interface for the fixed stage33 inverse tree.
A query is evaluated on one complete reached mask. Each child query is
checked against the exact one-letter inverse on a supplied reachable carrier.
A terminal certificate checks a complete finite prefix family, optionally
restricted by a proved necessary filter. No search result is assumed.
-/
namespace P196.OriginalCountObserver.FiniteFibreDecisionCertificate

open SubsetFibreInverse SubsetFibrePrefixMatching

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

universe u
variable {State : Type u}

structure Query (State : Type u) where
  count : Nat
  allowed : State → Bool
  hit : Fin count → State → Bool

def Query.spec (q : Query State) : Fibre State (Fin q.count) where
  allowed := fun s => q.allowed s = true
  hit := fun i s => q.hit i s = true

def listMask (xs : List State) : Mask State := fun s => s ∈ xs

def transition (next : Nat → State → List State)
    (a : Nat) (s t : State) : Prop := t ∈ next a s

def advance (next : Nat → State → List State)
    (a : Nat) (xs : List State) : List State :=
  xs.flatMap (next a)

def run (next : Nat → State → List State) :
    List Nat → List State → List State
  | [], initial => initial
  | a :: rest, initial => run next rest (advance next a initial)

theorem advance_mask (next : Nat → State → List State)
    (a : Nat) (xs : List State) :
    listMask (advance next a xs) =
      post (transition next) a (listMask xs) := by
  funext t
  apply propext
  change t ∈ xs.flatMap (next a) ↔ ∃ s, s ∈ xs ∧ t ∈ next a s
  exact List.mem_flatMap

theorem run_mask (next : Nat → State → List State)
    (xs : List Nat) (initial : List State) :
    listMask (run next xs initial) =
      postWord (transition next) xs (listMask initial) := by
  induction xs generalizing initial with
  | nil => rfl
  | cons a rest ih =>
      change listMask (run next rest (advance next a initial)) = _
      rw [ih, advance_mask] <;> rfl

theorem run_snoc (next : Nat → State → List State)
    (xs : List Nat) (a : Nat) (initial : List State) :
    run next (xs ++ [a]) initial = advance next a (run next xs initial) := by
  induction xs generalizing initial with
  | nil => rfl
  | cons b rest ih =>
      exact ih (advance next b initial)

def test (q : Query State) (xs : List State) : Bool :=
  xs.all q.allowed &&
    (List.finRange q.count).all (fun i => xs.any (q.hit i))

theorem test_exact (q : Query State) (xs : List State) :
    test q xs = true ↔ Holds q.spec (listMask xs) := by
  rw [test, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨ha, hh⟩
    refine ⟨ha, ?_⟩
    intro i
    exact List.any_eq_true.mp
      (hh i (List.mem_ofFn.mpr ⟨i, rfl⟩))
  · rintro ⟨ha, hh⟩
    refine ⟨ha, ?_⟩
    intro i hi
    exact List.any_eq_true.mpr (hh i)

/-- All quantifiers in this check range over a finite carrier or finite
successor list. Each child hit is justified by one original parent hit. -/
def PullbackCheck (next : Nat → State → List State) (a : Nat)
    (carrier : List State) (parent child : Query State) : Prop :=
  (∀ s, s ∈ carrier →
    (∀ t, t ∈ next a s → parent.allowed t = true) →
    child.allowed s = true) ∧
  ∀ i : Fin child.count, ∃ j : Fin parent.count,
    ∀ s, s ∈ carrier →
      (∀ t, t ∈ next a s → parent.allowed t = true) →
      (∃ t, t ∈ next a s ∧ parent.hit j t = true) →
      child.hit i s = true

theorem pullback_checked (next : Nat → State → List State) (a : Nat)
    (carrier xs : List State) (parent child : Query State)
    (hCarrier : ∀ s, s ∈ xs → s ∈ carrier)
    (hCheck : PullbackCheck next a carrier parent child)
    (hParent : Holds parent.spec
      (post (transition next) a (listMask xs))) :
    Holds child.spec (listMask xs) := by
  have hi : Holds (inverse (transition next) a parent.spec) (listMask xs) :=
    (inverse_fibre_exact (transition next) a parent.spec (listMask xs)).mpr hParent
  refine ⟨?_, ?_⟩
  · intro s hs
    exact hCheck.1 s (hCarrier s hs) (hi.1 s hs)
  · intro i
    obtain ⟨j, hj⟩ := hCheck.2 i
    obtain ⟨s, hs, hAllowed, t, hNext, hHit⟩ := hi.2 j
    exact ⟨s, hs, hj s (hCarrier s hs) hAllowed ⟨t, hNext, hHit⟩⟩

/-- The witness is an original parent-clause index. It is not an empty
clause synthesized after an unverified normalization. -/
def PruneCheck (next : Nat → State → List State) (a : Nat)
    (carrier : List State) (parent : Query State) (j : Fin parent.count) : Prop :=
  ∀ s, s ∈ carrier →
    (∀ t, t ∈ next a s → parent.allowed t = true) →
    ∀ t, t ∈ next a s → parent.hit j t = false

theorem prune_checked (next : Nat → State → List State) (a : Nat)
    (carrier xs : List State) (parent : Query State) (j : Fin parent.count)
    (hCarrier : ∀ s, s ∈ xs → s ∈ carrier)
    (hCheck : PruneCheck next a carrier parent j) :
    ¬ Holds parent.spec (post (transition next) a (listMask xs)) := by
  intro hParent
  have hi : Holds (inverse (transition next) a parent.spec) (listMask xs) :=
    (inverse_fibre_exact (transition next) a parent.spec (listMask xs)).mpr hParent
  obtain ⟨s, hs, hAllowed, t, hNext, hHit⟩ := hi.2 j
  have hf := hCheck s (hCarrier s hs) hAllowed t hNext
  have hFalse : (false : Bool) = true := hf.symm.trans hHit
  cases hFalse

def Eligible (n : Nat) (xs : List Nat) : Prop :=
  xs.length = n ∧
    (∀ a, a ∈ xs → a < 19) ∧ FirstAllowed (fun a => 0 < a) xs

private theorem nonempty_snoc (xs : List Nat) (hne : xs ≠ []) :
    ∃ ys a, xs = ys ++ [a] := by
  rcases List.eq_nil_or_concat xs with he | ⟨ys, a, he⟩
  · exact False.elim (hne he)
  · exact ⟨ys, a, by simpa only [List.concat_eq_append] using he⟩

theorem eligible_snoc (n : Nat) (xs : List Nat) (a : Nat)
    (h : Eligible (n + 1) (xs ++ [a])) :
    Eligible n xs ∧ a < 19 ∧ (n = 0 → 0 < a) := by
  have hlen : xs.length = n := by
    have hh := h.1
    simp only [List.length_append, List.length_singleton] at hh
    omega
  have hLetter : a < 19 :=
    h.2.1 a (List.mem_append.mpr (Or.inr List.mem_cons_self))
  have hBound : ∀ b, b ∈ xs → b < 19 :=
    fun b hb => h.2.1 b (List.mem_append.mpr (Or.inl hb))
  have hFirst : FirstAllowed (fun b => 0 < b) xs := by
    cases xs with
    | nil => exact True.intro
    | cons b rest => exact h.2.2
  refine ⟨⟨hlen, hBound, hFirst⟩, hLetter, ?_⟩
  intro hn
  have hz : xs = [] := List.length_eq_zero.mp (hlen.trans hn)
  subst xs
  exact h.2.2

def Supported (next : Nat → State → List State) (initial : List State)
    (n : Nat) (carrier : List State) : Prop :=
  ∀ xs, Eligible n xs → ∀ s, s ∈ run next xs initial → s ∈ carrier

theorem supported_zero (next : Nat → State → List State)
    (initial carrier : List State)
    (h : ∀ s, s ∈ initial → s ∈ carrier) :
    Supported next initial 0 carrier := by
  intro xs hx
  have he : xs = [] := List.length_eq_zero.mp hx.1
  subst xs
  exact h

theorem supported_succ (next : Nat → State → List State)
    (initial before after : List State) (n : Nat)
    (hBefore : Supported next initial n before)
    (hStep : ∀ a : Fin 19, (n = 0 → 0 < a.val) →
      ∀ s, s ∈ before → ∀ t, t ∈ next a.val s → t ∈ after) :
    Supported next initial (n + 1) after := by
  intro xs hx t ht
  have hne : xs ≠ [] := by
    intro he
    have hh := hx.1
    rw [he] at hh
    simp only [List.length_nil] at hh
    omega
  obtain ⟨ys, a, he⟩ := nonempty_snoc xs hne
  subst xs
  obtain ⟨hy, ha, hpos⟩ := eligible_snoc n ys a hx
  rw [run_snoc] at ht
  obtain ⟨s, hs, hnext⟩ := List.mem_flatMap.mp ht
  exact hStep ⟨a, ha⟩ hpos s (hBefore ys hy s hs) t hnext

def tailWords : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 =>
      (List.range 19).flatMap (fun a => (tailWords n).map (List.cons a))

def prefixFamily : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 =>
      (List.range 18).flatMap (fun a => (tailWords n).map (List.cons (a + 1)))

private theorem tail_words_complete (n : Nat) (xs : List Nat)
    (hLength : xs.length = n) (hBound : ∀ a, a ∈ xs → a < 19) :
    xs ∈ tailWords n := by
  induction n generalizing xs with
  | zero =>
      have he : xs = [] := List.length_eq_zero.mp hLength
      subst xs
      exact List.mem_cons_self
  | succ n ih =>
      cases xs with
      | nil => simp only [List.length_nil] at hLength; omega
      | cons a rest =>
          have ha : a < 19 := hBound a List.mem_cons_self
          have hr : rest.length = n := by
            simp only [List.length_cons] at hLength
            omega
          have hb : ∀ b, b ∈ rest → b < 19 :=
            fun b h => hBound b (List.mem_cons_of_mem a h)
          exact List.mem_flatMap.mpr
            ⟨a, List.mem_range.mpr ha,
              List.mem_map.mpr ⟨rest, ih rest hr hb, rfl⟩⟩

theorem prefix_family_complete (n : Nat) (xs : List Nat)
    (h : Eligible n xs) : xs ∈ prefixFamily n := by
  cases n with
  | zero =>
      have he : xs = [] := List.length_eq_zero.mp h.1
      subst xs
      exact List.mem_cons_self
  | succ n =>
      cases xs with
      | nil => have hh := h.1; simp only [List.length_nil] at hh; omega
      | cons a rest =>
          have ha : a < 19 := h.2.1 a List.mem_cons_self
          have hp : 0 < a := h.2.2
          have hr : rest.length = n := by
            have hh := h.1
            simp only [List.length_cons] at hh
            omega
          have hb : ∀ b, b ∈ rest → b < 19 :=
            fun b hh => h.2.1 b (List.mem_cons_of_mem a hh)
          refine List.mem_flatMap.mpr
            ⟨a - 1, List.mem_range.mpr (by omega), ?_⟩
          apply List.mem_map.mpr
          refine ⟨rest, tail_words_complete n rest hr hb, ?_⟩
          have he : a - 1 + 1 = a := by omega
          rw [he]

def Complete (next : Nat → State → List State) (initial : List State)
    (n : Nat) (q : Query State) (answers : List (List Nat)) : Prop :=
  ∀ xs, Eligible n xs → test q (run next xs initial) = true → xs ∈ answers

theorem leaf_checked (next : Nat → State → List State)
    (initial : List State) (n : Nat) (q : Query State)
    (answers : List (List Nat))
    (hCheck : (prefixFamily n).all (fun xs =>
      decide (test q (run next xs initial) = true → xs ∈ answers)) = true) :
    Complete next initial n q answers := by
  intro xs hx ht
  have hc := List.all_eq_true.mp hCheck xs (prefix_family_complete n xs hx)
  exact (of_decide_eq_true hc) ht

/-- The finite filter is required only to be necessary. Both its test and
every positive clause retain the same complete prefix word. -/
theorem filtered_leaf_checked (next : Nat → State → List State)
    (initial : List State) (n : Nat) (q : Query State)
    (answers : List (List Nat)) (keep : List Nat → Bool)
    (hNecessary : ∀ xs, Eligible n xs →
      test q (run next xs initial) = true → keep xs = true)
    (hCheck : ((prefixFamily n).filter keep).all (fun xs =>
      decide (test q (run next xs initial) = true → xs ∈ answers)) = true) :
    Complete next initial n q answers := by
  intro xs hx ht
  have hm : xs ∈ (prefixFamily n).filter keep :=
    List.mem_filter.mpr ⟨prefix_family_complete n xs hx, hNecessary xs hx ht⟩
  exact (of_decide_eq_true (List.all_eq_true.mp hCheck xs hm)) ht

theorem split_checked (next : Nat → State → List State)
    (initial carrier : List State) (n : Nat) (parent : Query State)
    (answers : List (List Nat))
    (hCarrier : Supported next initial n carrier)
    (hBranches : ∀ a : Fin 19,
      (∃ j : Fin parent.count, PruneCheck next a.val carrier parent j) ∨
      (∃ child : Query State, ∃ childAnswers : List (List Nat),
        PullbackCheck next a.val carrier parent child ∧
        Complete next initial n child childAnswers ∧
        ∀ xs, xs ∈ childAnswers → xs ++ [a.val] ∈ answers)) :
    Complete next initial (n + 1) parent answers := by
  intro xs hx ht
  have hne : xs ≠ [] := by
    intro he
    have hh := hx.1
    rw [he] at hh
    simp only [List.length_nil] at hh
    omega
  obtain ⟨ys, a, he⟩ := nonempty_snoc xs hne
  subst xs
  obtain ⟨hy, ha, _⟩ := eligible_snoc n ys a hx
  have hp : Holds parent.spec
      (post (transition next) a (listMask (run next ys initial))) := by
    rw [← advance_mask]
    apply (test_exact parent _).mp
    simpa only [run_snoc] using ht
  rcases hBranches ⟨a, ha⟩ with hPrune | hChild
  · obtain ⟨j, hj⟩ := hPrune
    exact False.elim
      (prune_checked next a carrier (run next ys initial) parent j
        (hCarrier ys hy) hj hp)
  · obtain ⟨child, childAnswers, hPull, hComplete, hAppend⟩ := hChild
    have hh : Holds child.spec (listMask (run next ys initial)) :=
      pullback_checked next a carrier (run next ys initial) parent child
        (hCarrier ys hy) hPull hp
    exact hAppend ys (hComplete ys hy ((test_exact child _).mpr hh))

/-- Same-ID terminal incidence uses the accepted prefix theorem directly. -/
theorem same_index_test {Index : Type} (q : Query State)
    (family : Index → List State) (k : Index) :
    test q (family k) = true ↔
      matching q.spec (fun j => listMask (family j)) k :=
  by
    letI : DecidablePred q.spec.allowed := fun s =>
      show Decidable (q.allowed s = true) from inferInstance
    exact Iff.trans (test_exact q (family k))
      (matching_exact q.spec (fun j => listMask (family j)) k).symm

#print axioms pullback_checked
#print axioms prune_checked
#print axioms supported_succ
#print axioms prefix_family_complete
#print axioms leaf_checked
#print axioms filtered_leaf_checked
#print axioms split_checked
#print axioms same_index_test

end P196.OriginalCountObserver.FiniteFibreDecisionCertificate
