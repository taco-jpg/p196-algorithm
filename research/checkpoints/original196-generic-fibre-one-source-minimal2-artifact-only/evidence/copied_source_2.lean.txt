import P196.OriginalCountObserver.SubsetFibreInverse

namespace P196.OriginalCountObserver.SubsetFibrePrefixMatching

open P196.OriginalCountObserver.SubsetFibreInverse

universe u v w z

variable {State : Type u} {Clause : Type v} {Letter : Type w} {Index : Type z}

/-- Incidence union: all candidate IDs whose mask meets the supplied state predicate. -/
def support (family : Index → Mask State) (clause : Mask State) : Mask Index :=
  fun k => ∃ a, clause a ∧ family k a

/-- Every positive clause is intersected at the same candidate index. -/
def matching (f : Fibre State Clause) (family : Index → Mask State) : Mask Index :=
  fun k => (¬ support family (fun a => ¬ f.allowed a) k) ∧
    ∀ i, support family (f.hit i) k

theorem matching_exact (f : Fibre State Clause) (family : Index → Mask State)
    [DecidablePred f.allowed] (k : Index) :
    matching f family k ↔ Holds f (family k) :=
  Iff.intro
    (fun h =>
      And.intro
        (fun a ha =>
          if hAllowed : f.allowed a then hAllowed
          else False.elim (h.1 (Exists.intro a (And.intro hAllowed ha))))
        (fun i =>
          Exists.elim (h.2 i) (fun a ha =>
            Exists.intro a (And.intro ha.2 ha.1))))
    (fun h =>
      And.intro
        (fun hForbidden =>
          Exists.elim hForbidden (fun a ha => ha.1 (h.1 a ha.2)))
        (fun i =>
          Exists.elim (h.2 i) (fun a ha =>
            Exists.intro a (And.intro ha.2 ha.1))))

/-- All matching words are retained, including distinct words with equal reached masks. -/
def selectedWord (edge : Letter → State → State → Prop) (start : Mask State)
    (words : Index → List Letter) (f : Fibre State Clause) (word : List Letter) : Prop :=
  ∃ k, words k = word ∧
    matching f (fun j => postWord edge (words j) start) k

theorem selected_word_exact (edge : Letter → State → State → Prop) (start : Mask State)
    (words : Index → List Letter) (f : Fibre State Clause) [DecidablePred f.allowed]
    (word : List Letter) :
    selectedWord edge start words f word ↔
      (∃ k, words k = word) ∧ Holds f (postWord edge word start) :=
  Iff.intro
    (fun h =>
      Exists.elim h (fun k hk =>
        And.intro (Exists.intro k hk.1)
          (Eq.subst (motive := fun w => Holds f (postWord edge w start)) hk.1
            ((matching_exact f (fun j => postWord edge (words j) start) k).1 hk.2))))
    (fun h =>
      Exists.elim h.1 (fun k hk =>
        Exists.intro k
          (And.intro hk
            ((matching_exact f (fun j => postWord edge (words j) start) k).2
              (Eq.subst (motive := fun w => Holds f (postWord edge w start))
                hk.symm h.2)))))

def FirstAllowed (first : Letter → Prop) : List Letter → Prop
  | [] => True
  | a :: _ => first a

def oneWord (first : Letter → Prop) (i : { a : Letter // first a }) : List Letter :=
  [i.val]

def twoWord (first : Letter → Prop)
    (i : { a : Letter // first a } × Letter) : List Letter :=
  [i.1.val, i.2]

/-- The full admissible family at every positive length; no state-product closure is assumed. -/
def prefixWord (first : Letter → Prop) (n : Nat)
    (i : { a : Letter // first a } × { tail : List Letter // tail.length = n }) :
    List Letter :=
  i.1.val :: i.2.val

theorem prefix_family_complete (first : Letter → Prop) (n : Nat)
    (word : List Letter) :
    (∃ i, prefixWord first n i = word) ↔
      FirstAllowed first word ∧ word.length = Nat.succ n :=
  Iff.intro
    (fun h =>
      Exists.elim h (fun i hi =>
        Eq.subst
          (motive := fun w => FirstAllowed first w ∧ w.length = Nat.succ n) hi
          (And.intro i.1.property (congrArg Nat.succ i.2.property))))
    (fun h => by
      cases word with
      | nil =>
          have hLength : (0 : Nat) = Nat.succ n := h.2
          exact Nat.noConfusion hLength
      | cons a tail =>
          exact Exists.intro (⟨a, h.1⟩, ⟨tail, Nat.succ.inj h.2⟩) rfl)

theorem one_prefix_complete (first : Letter → Prop) (word : List Letter) :
    (∃ i, oneWord first i = word) ↔ FirstAllowed first word ∧ word.length = 1 :=
  Iff.intro
    (fun h =>
      Exists.elim h (fun i hi =>
        Eq.subst (motive := fun w => FirstAllowed first w ∧ w.length = 1) hi
          (And.intro i.property rfl)))
    (fun h => by
      cases word with
      | nil =>
          have hLength : (0 : Nat) = 1 := h.2
          exact Nat.noConfusion hLength
      | cons a rest =>
          cases rest with
          | nil =>
              exact Exists.intro ⟨a, h.1⟩ rfl
          | cons b tail =>
              have hLength : Nat.succ (Nat.succ tail.length) = Nat.succ 0 := h.2
              exact Nat.noConfusion (Nat.succ.inj hLength))

theorem two_prefix_complete (first : Letter → Prop) (word : List Letter) :
    (∃ i, twoWord first i = word) ↔ FirstAllowed first word ∧ word.length = 2 :=
  Iff.intro
    (fun h =>
      Exists.elim h (fun i hi =>
        Eq.subst (motive := fun w => FirstAllowed first w ∧ w.length = 2) hi
          (And.intro i.1.property rfl)))
    (fun h => by
      cases word with
      | nil =>
          have hLength : (0 : Nat) = 2 := h.2
          exact Nat.noConfusion hLength
      | cons a rest =>
          cases rest with
          | nil =>
              have hLength : Nat.succ 0 = Nat.succ (Nat.succ 0) := h.2
              exact Nat.noConfusion (Nat.succ.inj hLength)
          | cons b tail =>
              cases tail with
              | nil =>
                  exact Exists.intro (⟨a, h.1⟩, b) rfl
              | cons c rest =>
                  have hLength :
                      Nat.succ (Nat.succ (Nat.succ rest.length)) =
                        Nat.succ (Nat.succ 0) := h.2
                  exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj hLength)))

/-- Exact one-letter terminal solver; no global reachable-product premise is needed. -/
theorem one_prefix_solver_exact (edge : Letter → State → State → Prop)
    (start : Mask State) (first : Letter → Prop) (f : Fibre State Clause)
    [DecidablePred f.allowed] (word : List Letter) :
    selectedWord edge start (oneWord first) f word ↔
      (FirstAllowed first word ∧ word.length = 1) ∧
        Holds f (postWord edge word start) :=
  Iff.intro
    (fun h =>
      let hs := (selected_word_exact edge start (oneWord first) f word).1 h
      And.intro ((one_prefix_complete first word).1 hs.1) hs.2)
    (fun h =>
      (selected_word_exact edge start (oneWord first) f word).2
        (And.intro ((one_prefix_complete first word).2 h.1) h.2))

/-- Exact two-letter terminal solver on the full first-letter-by-second-letter family. -/
theorem two_prefix_solver_exact (edge : Letter → State → State → Prop)
    (start : Mask State) (first : Letter → Prop) (f : Fibre State Clause)
    [DecidablePred f.allowed] (word : List Letter) :
    selectedWord edge start (twoWord first) f word ↔
      (FirstAllowed first word ∧ word.length = 2) ∧
        Holds f (postWord edge word start) :=
  Iff.intro
    (fun h =>
      let hs := (selected_word_exact edge start (twoWord first) f word).1 h
      And.intro ((two_prefix_complete first word).1 hs.1) hs.2)
    (fun h =>
      (selected_word_exact edge start (twoWord first) f word).2
        (And.intro ((two_prefix_complete first word).2 h.1) h.2))

/-- The same exact incidence solver applies to every complete positive-length prefix family. -/
theorem prefix_solver_exact (edge : Letter → State → State → Prop)
    (start : Mask State) (first : Letter → Prop) (n : Nat) (f : Fibre State Clause)
    [DecidablePred f.allowed] (word : List Letter) :
    selectedWord edge start (prefixWord first n) f word ↔
      (FirstAllowed first word ∧ word.length = Nat.succ n) ∧
        Holds f (postWord edge word start) :=
  Iff.intro
    (fun h =>
      let hs := (selected_word_exact edge start (prefixWord first n) f word).1 h
      And.intro ((prefix_family_complete first n word).1 hs.1) hs.2)
    (fun h =>
      (selected_word_exact edge start (prefixWord first n) f word).2
        (And.intro ((prefix_family_complete first n word).2 h.1) h.2))

theorem empty_matching_prunes (f : Fibre State Clause) (family : Index → Mask State)
    [DecidablePred f.allowed] (hEmpty : ∀ k, ¬ matching f family k) :
    ∀ k, ¬ Holds f (family k) :=
  fun k h => hEmpty k ((matching_exact f family k).2 h)

/-- A candidate-ID prefilter is exact if it retains every solution of the fibre. -/
theorem prefilter_exact (f : Fibre State Clause) (family : Index → Mask State)
    [DecidablePred f.allowed] (keep : Mask Index)
    (hNecessary : ∀ k, Holds f (family k) → keep k) (k : Index) :
    (keep k ∧ matching f family k) ↔ Holds f (family k) :=
  Iff.intro
    (fun h => (matching_exact f family k).1 h.2)
    (fun h => And.intro (hNecessary k h) ((matching_exact f family k).2 h))

/-- Membership in both allowed echo blocks is necessary; neither block must be a singleton. -/
theorem two_echo_prefilter_exact (f : Fibre State Clause) (family : Index → Mask State)
    [DecidablePred f.allowed] (left right : Index → State)
    (hLeft : ∀ k, family k (left k)) (hRight : ∀ k, family k (right k)) (k : Index) :
    ((f.allowed (left k) ∧ f.allowed (right k)) ∧ matching f family k) ↔
      Holds f (family k) :=
  prefilter_exact f family (fun j => f.allowed (left j) ∧ f.allowed (right j))
    (fun j h => And.intro (h.1 (left j) (hLeft j)) (h.1 (right j) (hRight j))) k

theorem prefiltered_selected_word_exact
    (edge : Letter → State → State → Prop) (start : Mask State)
    (words : Index → List Letter) (f : Fibre State Clause) [DecidablePred f.allowed]
    (keep : Mask Index)
    (hNecessary : ∀ k, Holds f (postWord edge (words k) start) → keep k)
    (word : List Letter) :
    (∃ k, words k = word ∧ keep k ∧
      matching f (fun j => postWord edge (words j) start) k) ↔
      (∃ k, words k = word) ∧ Holds f (postWord edge word start) :=
  Iff.intro
    (fun h =>
      Exists.elim h (fun k hk =>
        And.intro (Exists.intro k hk.1)
          (Eq.subst (motive := fun w => Holds f (postWord edge w start)) hk.1
            ((prefilter_exact f (fun j => postWord edge (words j) start)
              keep hNecessary k).1 hk.2))))
    (fun h =>
      Exists.elim h.1 (fun k hk =>
        Exists.intro k
          (And.intro hk
            ((prefilter_exact f (fun j => postWord edge (words j) start)
              keep hNecessary k).2
              (Eq.subst (motive := fun w => Holds f (postWord edge w start))
                hk.symm h.2)))))

#print axioms matching_exact
#print axioms selected_word_exact
#print axioms one_prefix_solver_exact
#print axioms two_prefix_solver_exact
#print axioms prefix_solver_exact
#print axioms empty_matching_prunes
#print axioms prefilter_exact
#print axioms two_echo_prefilter_exact
#print axioms prefiltered_selected_word_exact

end P196.OriginalCountObserver.SubsetFibrePrefixMatching
