import Std

namespace P196.OriginalCountObserver.SubsetFibreInverse

universe u v w

abbrev Mask (State : Type u) := State → Prop

structure Fibre (State : Type u) (Clause : Type v) where
  allowed : Mask State
  hit : Clause → Mask State

variable {State : Type u} {Clause : Type v} {Letter : Type w}

def Holds (f : Fibre State Clause) (s : Mask State) : Prop :=
  (∀ a, s a → f.allowed a) ∧ ∀ i, ∃ a, s a ∧ f.hit i a

def post (edge : Letter → State → State → Prop)
    (letter : Letter) (s : Mask State) : Mask State :=
  fun b => ∃ a, s a ∧ edge letter a b

def preAllowed (edge : Letter → State → State → Prop)
    (letter : Letter) (allowed : Mask State) : Mask State :=
  fun a => ∀ b, edge letter a b → allowed b

def preHit (edge : Letter → State → State → Prop)
    (letter : Letter) (allowed clause : Mask State) : Mask State :=
  fun a => preAllowed edge letter allowed a ∧
    ∃ b, edge letter a b ∧ clause b

def inverse (edge : Letter → State → State → Prop)
    (letter : Letter) (f : Fibre State Clause) : Fibre State Clause where
  allowed := preAllowed edge letter f.allowed
  hit := fun i => preHit edge letter f.allowed (f.hit i)

/-- Exact one-letter inverse, with every hit witness restricted to allowed predecessors. -/
theorem inverse_fibre_exact (edge : Letter → State → State → Prop)
    (letter : Letter) (f : Fibre State Clause) (s : Mask State) :
    Holds (inverse edge letter f) s ↔ Holds f (post edge letter s) :=
  Iff.intro
    (fun h =>
      And.intro
        (fun b hb =>
          Exists.elim hb (fun a ha => h.1 a ha.1 b ha.2))
        (fun i =>
          Exists.elim (h.2 i) (fun a ha =>
            Exists.elim ha.2.2 (fun b hb =>
              Exists.intro b
                (And.intro (Exists.intro a (And.intro ha.1 hb.1)) hb.2)))))
    (fun h =>
      And.intro
        (fun a ha b hab => h.1 b (Exists.intro a (And.intro ha hab)))
        (fun i =>
          Exists.elim (h.2 i) (fun b hb =>
            Exists.elim hb.1 (fun a ha =>
              Exists.intro a
                (And.intro ha.1
                  (And.intro
                    (fun c hac => h.1 c (Exists.intro a (And.intro ha.1 hac)))
                    (Exists.intro b (And.intro ha.2 hb.2))))))))

/-- Allowed target states plus one singleton hit clause for each target member. -/
def exactFibre (target : Mask State) : Fibre State { b : State // target b } where
  allowed := target
  hit := fun i b => b = i.val

theorem exact_fibre_iff (target s : Mask State) :
    Holds (exactFibre target) s ↔ ∀ b, s b ↔ target b :=
  Iff.intro
    (fun h b =>
      Iff.intro
        (fun hb => h.1 b hb)
        (fun hb =>
          Exists.elim (h.2 ⟨b, hb⟩) (fun a ha => by
            have hab : a = b := ha.2
            exact hab ▸ ha.1)))
    (fun h =>
      And.intro
        (fun b hb => (h b).1 hb)
        (fun i =>
          Exists.intro i.val (And.intro ((h i.val).2 i.property) rfl)))

theorem inverse_target_exact (edge : Letter → State → State → Prop)
    (letter : Letter) (target s : Mask State) :
    Holds (inverse edge letter (exactFibre target)) s ↔
      ∀ b, post edge letter s b ↔ target b :=
  Iff.trans (inverse_fibre_exact edge letter (exactFibre target) s)
    (exact_fibre_iff target (post edge letter s))

/-- Forward reading order is the list order. -/
def postWord (edge : Letter → State → State → Prop) :
    List Letter → Mask State → Mask State
  | [], s => s
  | letter :: rest, s => postWord edge rest (post edge letter s)

/-- Backward constraints are composed in the corresponding reverse evaluation order. -/
def inverseWord (edge : Letter → State → State → Prop) :
    List Letter → Fibre State Clause → Fibre State Clause
  | [], f => f
  | letter :: rest, f => inverse edge letter (inverseWord edge rest f)

theorem inverse_word_exact (edge : Letter → State → State → Prop)
    (word : List Letter) (f : Fibre State Clause) (s : Mask State) :
    Holds (inverseWord edge word f) s ↔ Holds f (postWord edge word s) := by
  induction word generalizing s with
  | nil => exact Iff.rfl
  | cons letter rest ih =>
      exact Iff.trans
        (inverse_fibre_exact edge letter (inverseWord edge rest f) s)
        (ih (post edge letter s))

theorem inverse_word_target_exact (edge : Letter → State → State → Prop)
    (word : List Letter) (target s : Mask State) :
    Holds (inverseWord edge word (exactFibre target)) s ↔
      ∀ b, postWord edge word s b ↔ target b :=
  Iff.trans (inverse_word_exact edge word (exactFibre target) s)
    (exact_fibre_iff target (postWord edge word s))

/-- Restriction is exact for a candidate already contained in the supplied reachable union. -/
def restrictFibre (f : Fibre State Clause) (reachable : Mask State) :
    Fibre State Clause where
  allowed := fun a => f.allowed a ∧ reachable a
  hit := fun i a => f.hit i a ∧ reachable a

theorem restrict_fibre_exact (f : Fibre State Clause)
    (reachable s : Mask State) (hSub : ∀ a, s a → reachable a) :
    Holds (restrictFibre f reachable) s ↔ Holds f s :=
  Iff.intro
    (fun h =>
      And.intro
        (fun a ha => (h.1 a ha).1)
        (fun i =>
          Exists.elim (h.2 i) (fun a ha =>
            Exists.intro a (And.intro ha.1 ha.2.1))))
    (fun h =>
      And.intro
        (fun a ha => And.intro (h.1 a ha) (hSub a ha))
        (fun i =>
          Exists.elim (h.2 i) (fun a ha =>
            Exists.intro a (And.intro ha.1 (And.intro ha.2 (hSub a ha.1))))))

theorem empty_hit_impossible (f : Fibre State Clause) (i : Clause)
    (hEmpty : ∀ a, ¬ f.hit i a) (s : Mask State) :
    ¬ Holds f s :=
  fun h => Exists.elim (h.2 i) (fun a ha => hEmpty a ha.2)

#print axioms inverse_fibre_exact
#print axioms inverse_target_exact
#print axioms inverse_word_target_exact
#print axioms restrict_fibre_exact
#print axioms empty_hit_impossible

end P196.OriginalCountObserver.SubsetFibreInverse
