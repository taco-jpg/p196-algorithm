import PrebadData
import ProductCounter
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage
open Agent107.FoldedTransducer Agent107.FoldedDFA FinitePrefixCertificate Fusion196.Forward
open DecimalDigits FoldedDecimal ProductTest
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
theorem learner_seed : learner54.accepts ⟨[7],some 18⟩ := rfl
theorem learner_bad18 : learner54.accepts ⟨[9],none⟩ := rfl
theorem learner_image_safe : Safe (image learner54) := filter_image_safe table54
theorem learner_maximal {N : Nat} (M : DFA N) : Safe (image M) ↔ Includes M learner54 :=
  safety_filter table54 M
theorem learner_not_safe : ¬ Safe learner54 := by
  intro h
  let q : Nat → Nat := fun _ => 9
  have ha : Admissible 2 q := by
    refine ⟨by decide,by decide,fun _ _ => by simp [q],fun _ _ => rfl,?_⟩
    intro i hi he
    omega
  have hb : BadWord 2 q := Or.inl (fun _ _ => by simp [q])
  exact h 2 q ha learner_bad18 hb
theorem learner_clash : checkCounter learner54 learner54 ⟨[],some 12⟩ [] = true := by decide +kernel
theorem learner_not_closed : ¬ Closed learner54 := by
  intro hc
  have h := checkCounter_sound learner54 learner54 _ _ learner_clash
  exact h.2 ((image_inclusion learner54).2 ⟨hc,learner_seed⟩ _ h.1)
theorem learner_repair_false : checkSparseRepair learner54 = false := by
  cases h : checkSparseRepair learner54 with
  | false => rfl
  | true =>
    rw [checkSparseRepair_eq,checkRepair_iff] at h
    exact False.elim (learner_not_closed h.1)
def clashCols (i : Nat) : Nat := if i=0 ∨ i=4 then 5 else if i=2 then 18 else 0
theorem clash_admissible : Admissible 5 clashCols := by
  refine ⟨by decide,by decide,?_,?_,?_⟩
  · intro i hi
    have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
    rcases h with rfl|rfl|rfl|rfl|rfl <;> decide
  · intro i hi
    have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
    rcases h with rfl|rfl|rfl|rfl|rfl <;> decide
  · intro i hi he
    have h : i=2 := by omega
    subst i
    decide
theorem clash_link : Link ⟨[5,0],some 18⟩ ⟨[10,1],some 16⟩ :=
  ⟨5,clashCols,clash_admissible,by decide +kernel,by decide +kernel⟩
theorem clash_forbidden : ¬ learner54.accepts ⟨[10,1],some 16⟩ := by
  intro h
  have he : learner54.final (learner54.run learner54.start [10,1]) (some 16) = false := by decide +kernel
  exact Bool.false_ne_true (he.symm.trans h)
theorem clash_same_state : learner54.run learner54.start [5,0] = learner54.run learner54.start [7] := by decide +kernel
theorem repair_conflict {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe (image M))
    (hseed : M.accepts ⟨[7],some 18⟩) :
    M.run M.start [5,0] ≠ M.run M.start [7] := by
  intro he
  have hacc : M.accepts ⟨[5,0],some 18⟩ := by
    change M.final (M.run M.start [5,0]) (some 18) = true
    rwa [he]
  have hnext : M.accepts ⟨[10,1],some 16⟩ := ((image_inclusion M).2 ⟨hc,hseed⟩) _
    ((exact_image M _).2 (Or.inr ⟨_,hacc,clash_link⟩))
  exact clash_forbidden ((learner_maximal M).1 hs _ hnext)
theorem same_skeleton_no_repair (M : DFA 54) (hstep : ∀ a q, M.step a q = learner54.step a q) :
    checkSparseRepair M = false := by
  have hrun (a : Fin 54) (xs : List Nat) : M.run a xs = learner54.run a xs := by
    induction xs generalizing a with
    | nil => rfl
    | cons q qs ih => rw [DFA.run_cons,DFA.run_cons,hstep,ih]
  cases h : checkSparseRepair M with
  | false => rfl
  | true =>
    rw [checkSparseRepair_eq,checkRepair_iff] at h
    have hn := repair_conflict M h.1 h.2.2 h.2.1
    have he : M.start = learner54.start := Fin.ext rfl
    rw [hrun,hrun,he] at hn
    exact False.elim (hn clash_same_state)
#print axioms learner_seed
#print axioms learner_bad18
#print axioms learner_image_safe
#print axioms learner_maximal
#print axioms learner_not_safe
#print axioms learner_clash
#print axioms learner_not_closed
#print axioms learner_repair_false
#print axioms clash_admissible
#print axioms clash_link
#print axioms clash_forbidden
#print axioms clash_same_state
#print axioms repair_conflict
#print axioms same_skeleton_no_repair
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage
