import Depth3CompactExact
import FiniteHeadSignature
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedTransducer Agent107.FoldedDFA Fusion196.Forward
open FinitePrefixCertificate ProductTest TerminalGraph FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 40000

theorem head12_probe (w : Word) : head12.accepts w ↔ (headProbe (some 12)).accepts w := by
  have hstep : ∀ a q, head12.step a q = (headProbe (some 12)).step a q := by
    intro a q
    simp [head12,headProbe]
  have hrun : ∀ a xs, head12.run a xs = (headProbe (some 12)).run a xs := by
    intro a xs
    induction xs generalizing a with
    | nil => rfl
    | cons q qs ih => rw [DFA.run_cons,DFA.run_cons,hstep,ih]
  have hf : ∀ (a : Fin 3) (c : Option Nat), head12.final a c = (headProbe (some 12)).final a c := by
    intro a c
    by_cases h : a.val=0
    · simp [head12,headProbe,h]
    · simp [head12,headProbe,h]
  unfold DFA.accepts
  rw [hrun,hf]
  rfl

theorem head12_exact (w : Word) : head12.accepts w ↔ w.pairs.head? ≠ some 12 :=
  (head12_probe w).trans (probe_exact (some 12) w)

theorem min2_head_exact (w : Word) : min2.accepts w ↔ allMask (Heads obs2 w) (· ≠ some 12) := by
  rw [second_mask_exact,selector2_exact]
  constructor
  · intro H v hv z hz
    exact (head12_exact z).1 ((selector1_exact v).1 (H v hv) z hz)
  · intro H v hv
    exact (selector1_exact v).2 fun z hz => (head12_exact z).2 (H v hv z hz)

theorem min3_head_exact (w : Word) : min3.accepts w ↔ allMask (Heads obs3 w) (· ≠ some 12) := by
  rw [selector3_exact]
  constructor
  · intro H h hh
    obtain ⟨v,z,t,hv,hz,ht,rfl⟩ := (third_head_exact w h).1 hh
    exact ((second_mask_exact v _).1 ((min2_head_exact v).1 (H v hv))) z hz t ht
  · intro H v hv
    apply (min2_head_exact v).2
    apply (second_mask_exact v (fun h : Option Nat => h ≠ some 12)).2
    intro z hz t ht
    exact H _ ((third_head_exact w _).2 ⟨v,z,t,hv,hz,ht,rfl⟩)

theorem min3_seed : min3.accepts ⟨[7],some 18⟩ :=
  (min3_head_exact _).2 third_mask_split.1

theorem min3_alias_excluded : ¬ min3.accepts ⟨[7,9],some 18⟩ :=
  fun H => third_mask_split.2 ((min3_head_exact _).1 H)

theorem joint_split99 : compact.run compact.start [7,9] ≠ compact.run compact.start [7] := by decide +kernel
theorem joint_split75 : compact.run compact.start [7,5] ≠ compact.run compact.start [7] := by decide +kernel
theorem joint_split50 : compact.run compact.start [5,0] ≠ compact.run compact.start [7] := by decide +kernel
theorem joint_split67 : compact.run compact.start [6,7] ≠ compact.run compact.start [7] := by decide +kernel
theorem joint_split_oldactual : compact.run compact.start [10,3,15] ≠ compact.run compact.start [15] := by decide +kernel
theorem joint_split_second_alias : compact.run compact.start [12,15] ≠ compact.run compact.start [15] := by decide +kernel
theorem joint_new_alias :
    compact.run compact.start [2,17,14,4,7,12] = compact.run compact.start [6,13] := by decide +kernel

def qThird (i : Nat) : Nat :=
  if i=0 ∨ i=11 then 2 else if i=1 ∨ i=10 then 17 else
  if i=2 ∨ i=9 then 14 else if i=3 ∨ i=8 then 4 else if i=4 ∨ i=7 then 7 else 12

theorem qThird_adm : Admissible 12 qThird := by
  refine ⟨by decide,by decide,?_,?_,?_⟩
  · intro i hi
    have hh : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 := by omega
    rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · intro i hi
    have hh : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 := by omega
    rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · intro i hi he
    omega

theorem joint_new_link : Link ⟨[2,17,14,4,7,12],none⟩ ⟨[5,15,9,9,15,5],none⟩ :=
  ⟨12,qThird,qThird_adm,by decide +kernel,by decide +kernel⟩

theorem joint_forbidden : ¬ learner54.accepts ⟨[5,15,9,9,15,5],none⟩ := by
  intro h
  have hn : learner54.final (learner54.run learner54.start [5,15,9,9,15,5]) none = false := by decide +kernel
  exact Bool.false_ne_true (hn.symm.trans h)

theorem compact_image_safe : Safe (image compact) := by
  intro L q ha hw
  exact learner_image_safe L q ha (image_mono (fun w h => (compact_language w).1 h) _ hw)

theorem compact_seed : compact.accepts ⟨[7],some 18⟩ :=
  (compact_language _).2 learner_seed

theorem compact_clash : checkCounter compact compact ⟨[5,15,9,9,15,5],none⟩
    [.row 12 3,.row 34 22,.row 23 22,.row 1 6,.row 12 6,.row 34 22] = true := by decide +kernel

theorem compact_not_closed : ¬ Closed compact := by
  intro hc
  have h := checkCounter_sound compact compact _ _ compact_clash
  exact h.2 ((image_inclusion compact).2 ⟨hc,compact_seed⟩ _ h.1)

theorem third_conflict {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe (image M))
    (hseed : M.accepts ⟨[7],some 18⟩) :
    M.run M.start [2,17,14,4,7,12] ≠ M.run M.start [6,13] := by
  intro he
  have hi := (image_inclusion M).2 ⟨hc,hseed⟩
  have h15 : M.accepts ⟨[15],some 16⟩ := hi _ ((exact_image M _).2 (Or.inr ⟨_,hseed,seed_actual_link⟩))
  have h613 : M.accepts ⟨[6,13],none⟩ := hi _ ((exact_image M _).2 (Or.inr ⟨_,h15,actual_second_link⟩))
  have hbad : M.accepts ⟨[2,17,14,4,7,12],none⟩ := by
    change M.final (M.run M.start [2,17,14,4,7,12]) none = true
    rwa [he]
  have hb := hi _ ((exact_image M _).2 (Or.inr ⟨_,hbad,joint_new_link⟩))
  exact joint_forbidden ((learner_maximal M).1 hs _ hb)

theorem compact_no_relabel (M : DFA 223) (hstep : ∀ a q, M.step a q = compact.step a q) :
    checkSparseRepair M = false := by
  have hrun (a : Fin 223) (xs : List Nat) : M.run a xs = compact.run a xs := by
    induction xs generalizing a with
    | nil => rfl
    | cons q qs ih => rw [DFA.run_cons,DFA.run_cons,hstep,ih]
  cases h : checkSparseRepair M with
  | false => rfl
  | true =>
    rw [checkSparseRepair_eq,checkRepair_iff] at h
    have hn := third_conflict M h.1 h.2.2 h.2.1
    have hz : M.start = compact.start := Fin.ext rfl
    rw [hrun,hrun,hz] at hn
    exact False.elim (hn joint_new_alias)

theorem compact_greatest_seed_excluded : ¬ (greatestRepair compact).accepts ⟨[7],some 18⟩ := by
  intro H
  have hn := third_conflict (greatestRepair compact) (greatestRepair_closed compact)
    (greatestRepair_image_safe compact compact_image_safe) H
  exact hn joint_new_alias

/-- This exact compact witness also defeats any state refinement that depends
    solely on these three selected component states, regardless of budget. -/
theorem no_joint_profile_repair {N : Nat} (M : DFA N)
    (hobs : ∀ xs ys : List Nat,
      learner54.run learner54.start xs = learner54.run learner54.start ys →
      min3.run min3.start xs = min3.run min3.start ys →
      min2.run min2.start xs = min2.run min2.start ys → M.run M.start xs = M.run M.start ys) :
    checkSparseRepair M = false := by
  cases h : checkSparseRepair M with
  | false => rfl
  | true =>
    rw [checkSparseRepair_eq,checkRepair_iff] at h
    have he := congrArg decode joint_new_alias
    rw [compact_profile,compact_profile] at he
    exact False.elim ((third_conflict M h.1 h.2.2 h.2.1)
      (hobs _ _ (congrArg Prod.fst he) (congrArg (fun t => t.2.1) he) (congrArg (fun t => t.2.2) he)))

#print axioms head12_probe
#print axioms head12_exact
#print axioms min2_head_exact
#print axioms min3_head_exact
#print axioms min3_seed
#print axioms min3_alias_excluded
#print axioms joint_split99
#print axioms joint_split75
#print axioms joint_split50
#print axioms joint_split67
#print axioms joint_split_oldactual
#print axioms joint_split_second_alias
#print axioms joint_new_alias
#print axioms qThird_adm
#print axioms joint_new_link
#print axioms joint_forbidden
#print axioms compact_image_safe
#print axioms compact_seed
#print axioms compact_clash
#print axioms compact_not_closed
#print axioms third_conflict
#print axioms compact_no_relabel
#print axioms compact_greatest_seed_excluded
#print axioms no_joint_profile_repair
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
