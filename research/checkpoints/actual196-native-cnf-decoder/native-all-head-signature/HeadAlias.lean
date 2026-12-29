import HeadObservation
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage
open Agent107.FoldedTransducer Agent107.FoldedDFA Agent107.FoldedDFA.Encoding
open NativeVendor Fusion196.Forward ProductTest FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

/-- The semantic signature is exact membership, not a particular raw
    subset-state name. All masks (including arbitrary predicates) factor
    through it, and singleton-complement probes recover every member. -/
def Heads {A : Type} (O : HeadObs A) (u : Word) : List (Option Nat) :=
  O.finish (seen O u.pairs) u.center

def allMask (hs : List (Option Nat)) (m : Option Nat → Prop) : Prop :=
  ∀ h ∈ hs, m h

theorem mask_complete (a b : List (Option Nat)) :
    (∀ m : Option Nat → Prop, allMask a m ↔ allMask b m) ↔
      ∀ h, h ∈ a ↔ h ∈ b := by
  constructor
  · intro H h
    constructor
    · intro ha
      exact (H (fun k => k ∈ b)).2 (fun _ hk => hk) h ha
    · intro hb
      exact (H (fun k => k ∈ a)).1 (fun _ hk => hk) h hb
  · intro H m
    constructor
    · intro ha h hb
      exact ha h ((H h).2 hb)
    · intro hb h ha
      exact hb h ((H h).1 ha)

theorem singleton_complete (a b : List (Option Nat)) :
    (∀ j, allMask a (fun h => h ≠ j) ↔ allMask b (fun h => h ≠ j)) ↔
      ∀ h, h ∈ a ↔ h ∈ b := by
  constructor
  · intro H h
    constructor
    · intro ha
      apply Classical.byContradiction
      intro hb
      have hb' : allMask b (fun k => k ≠ h) := by
        intro k hk he
        exact hb (he ▸ hk)
      exact (H h).2 hb' h ha rfl
    · intro hb
      apply Classical.byContradiction
      intro ha
      have ha' : allMask a (fun k => k ≠ h) := by
        intro k hk he
        exact ha (he ▸ hk)
      exact (H h).1 ha' h hb rfl
  · intro H j
    exact (mask_complete a b).2 H _

theorem first_mask_exact (u : Word) (m : Option Nat → Prop) :
    allMask (Heads obs1 u) m ↔ ∀ v, Link u v → m v.pairs.head? := by
  constructor
  · intro H v hv
    exact H _ ((first_head_exact u _).2 ⟨v,hv,rfl⟩)
  · intro H h hh
    obtain ⟨v,hv,rfl⟩ := (first_head_exact u h).1 hh
    exact H v hv

theorem second_mask_exact (u : Word) (m : Option Nat → Prop) :
    allMask (Heads obs2 u) m ↔ ∀ v, Link u v → ∀ z, Link v z → m z.pairs.head? := by
  constructor
  · intro H v hv z hz
    exact H _ ((second_head_exact u _).2 ⟨v,z,hv,hz,rfl⟩)
  · intro H h hh
    obtain ⟨v,z,hv,hz,rfl⟩ := (second_head_exact u h).1 hh
    exact H v hv z hz

def HeadResidual {A : Type} (O : HeadObs A) (xs ys : List Nat) : Prop :=
  ∀ (tail : List Nat) (c h : Option Nat),
    h ∈ Heads O ⟨xs++tail,c⟩ ↔ h ∈ Heads O ⟨ys++tail,c⟩

theorem residual_complete {A : Type} (O : HeadObs A) (xs ys : List Nat) :
    HeadResidual O xs ys ↔ ∀ (tail : List Nat) (c : Option Nat) (m : Option Nat → Prop),
      allMask (Heads O ⟨xs++tail,c⟩) m ↔ allMask (Heads O ⟨ys++tail,c⟩) m := by
  constructor
  · intro H tail c m
    exact (mask_complete _ _).2 (H tail c) m
  · intro H tail c
    exact (mask_complete _ _).1 (H tail c)

theorem first_raw_alias : seen obs1 [7,9] = seen obs1 [7] := by decide +kernel

theorem second_raw_after_letter (q : Nat) :
    obs2.step (seen obs2 [7,9]) q = obs2.step (seen obs2 [7]) q := by
  by_cases h : q<19
  · have htable : ∀ a : Fin 19,
      obs2.step (seen obs2 [7,9]) a.val = obs2.step (seen obs2 [7]) a.val := by decide +kernel
    exact htable ⟨q,h⟩
  · change (seen obs2 [7,9]).flatMap (fun a => rowMove obs1 a q) =
      (seen obs2 [7]).flatMap (fun a => rowMove obs1 a q)
    have he : ∀ a, rowMove obs1 a q = [] := by simp [rowMove,h]
    exact (List.flatMap_eq_nil_iff.mpr fun a _ => he a).trans
      (List.flatMap_eq_nil_iff.mpr fun a _ => he a).symm

theorem second_terminal_alias (c : Option Nat) :
    obs2.finish (seen obs2 [7,9]) c = obs2.finish (seen obs2 [7]) c := by
  by_cases hc : CenterValid c
  · have htable : ∀ z : Fin 11,
      obs2.finish (seen obs2 [7,9]) (slotCenter z.val) =
        obs2.finish (seen obs2 [7]) (slotCenter z.val) := by decide +kernel
    simpa only [slot_code c hc] using htable ⟨centerCode c,centerCode_lt c hc⟩
  · change (seen obs2 [7,9]).flatMap (fun a => rowFinish obs1 a c) =
      (seen obs2 [7]).flatMap (fun a => rowFinish obs1 a c)
    have he : ∀ a, rowFinish obs1 a c = [] := by simp [rowFinish,hc]
    exact (List.flatMap_eq_nil_iff.mpr fun a _ => he a).trans
      (List.flatMap_eq_nil_iff.mpr fun a _ => he a).symm

theorem seen_append {A : Type} (O : HeadObs A) (xs ys : List Nat) :
    seen O (xs++ys) = obsRun O (seen O xs) ys := by
  simp [seen,obsRun,List.foldl_append]

theorem first_full_alias : HeadResidual obs1 [7,9] [7] := by
  intro tail c h
  unfold Heads
  rw [seen_append,seen_append,first_raw_alias]

theorem second_full_alias : HeadResidual obs2 [7,9] [7] := by
  intro tail c h
  unfold Heads
  cases tail with
  | nil => simp only [List.append_nil,second_terminal_alias]
  | cons q qs =>
    rw [seen_append,seen_append]
    change h ∈ obs2.finish (obsRun obs2 (obs2.step (seen obs2 [7,9]) q) qs) c ↔
      h ∈ obs2.finish (obsRun obs2 (obs2.step (seen obs2 [7]) q) qs) c
    rw [second_raw_after_letter]

theorem input99_base_alias : learner54.run learner54.start [7,9] = learner54.run learner54.start [7] := by decide +kernel

def q99 (i : Nat) : Nat := if i=0 ∨ i=4 then 7 else if i=2 then 18 else 9
theorem q99_adm : Admissible 5 q99 := by
  refine ⟨by decide,by decide,?_,?_,?_⟩
  · intro i hi
    have hh : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
    rcases hh with rfl|rfl|rfl|rfl|rfl <;> decide
  · intro i hi
    have hh : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
    rcases hh with rfl|rfl|rfl|rfl|rfl <;> decide
  · intro i hi he
    have hh : i=2 := by omega
    subst i
    decide

theorem input99_link : Link ⟨[7,9],some 18⟩ ⟨[15,9],some 16⟩ :=
  ⟨5,q99,q99_adm,by decide +kernel,by decide +kernel⟩

theorem input99_forbidden : ¬ learner54.accepts ⟨[15,9],some 16⟩ := by
  intro h
  have hn : learner54.final (learner54.run learner54.start [15,9]) (some 16) = false := by decide +kernel
  exact Bool.false_ne_true (hn.symm.trans h)

/-- Uniform number-of-masks and number-of-states obstruction for refinements
    whose state is determined by the base state and the exact semantic
    one- and two-step head predicate residuals. Does not cover arbitrary
    decorated/nonminimal representations of the same predicates. -/
theorem no_semantic_head2_repair {N : Nat} (M : DFA N)
    (hobs : ∀ xs ys : List Nat,
      learner54.run learner54.start xs = learner54.run learner54.start ys →
      HeadResidual obs1 xs ys → HeadResidual obs2 xs ys →
      M.run M.start xs = M.run M.start ys) : checkSparseRepair M = false := by
  cases h : checkSparseRepair M with
  | false => rfl
  | true =>
    rw [checkSparseRepair_eq,checkRepair_iff] at h
    have ha : M.accepts ⟨[7,9],some 18⟩ := by
      change M.final (M.run M.start [7,9]) (some 18) = true
      rw [hobs _ _ input99_base_alias first_full_alias second_full_alias]
      exact h.2.1
    have hb : M.accepts ⟨[15,9],some 16⟩ :=
      ((image_inclusion M).2 ⟨h.1,h.2.1⟩) _ ((exact_image M _).2 (Or.inr ⟨_,ha,input99_link⟩))
    exact False.elim (input99_forbidden ((learner_maximal M).1 h.2.2 _ hb))

theorem seed75_head2_separate : ¬ HeadResidual obs2 [7,5] [7] := by
  intro H
  have h := H [] (some 18) (some 5)
  have ha : some 5 ∈ Heads obs2 ⟨[7,5],some 18⟩ := by decide +kernel
  have hb : some 5 ∉ Heads obs2 ⟨[7],some 18⟩ := by decide +kernel
  exact hb (h.mp ha)

theorem actual_head2_separate : ¬ HeadResidual obs2 [10,3,15] [15] := by
  intro H
  have h := H [] (some 16) (some 2)
  have ha : some 2 ∈ Heads obs2 ⟨[10,3,15],some 16⟩ := by decide +kernel
  have hb : some 2 ∉ Heads obs2 ⟨[15],some 16⟩ := by decide +kernel
  exact hb (h.mp ha)

#print axioms mask_complete
#print axioms singleton_complete
#print axioms first_mask_exact
#print axioms second_mask_exact
#print axioms residual_complete
#print axioms first_raw_alias
#print axioms second_raw_after_letter
#print axioms second_terminal_alias
#print axioms seen_append
#print axioms first_full_alias
#print axioms second_full_alias
#print axioms input99_base_alias
#print axioms q99_adm
#print axioms input99_link
#print axioms input99_forbidden
#print axioms no_semantic_head2_repair
#print axioms seed75_head2_separate
#print axioms actual_head2_separate
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage
