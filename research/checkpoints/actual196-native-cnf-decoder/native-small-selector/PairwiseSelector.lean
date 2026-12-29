import CompactCandidate
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage
open Agent107.FoldedDFA Agent107.FoldedTransducer FinitePrefixCertificate Fusion196.Forward ProductTest
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
def head3Tr : Array (Array Nat) := #[
#[1,1,1,1,1,1,2,1,1,1,3,1,1,1,1,1,1,1,1],
#[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],
#[4,4,4,4,4,4,4,4,4,2,1,1,1,1,1,1,1,1,1],
#[1,1,1,1,1,1,1,1,5,1,1,1,1,1,1,1,1,6,4],
#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4],
#[1,7,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4],
#[1,7,4,4,4,4,4,4,4,1,3,4,4,4,4,4,4,4,4],
#[1,1,1,1,1,1,1,1,5,4,1,1,1,1,1,1,1,6,4]
]
def head3Final : Array (Array Bool) := #[
#[true,true,true,true,false,true,true,true,true,true,true],
#[true,true,true,true,true,true,true,true,true,true,true],
#[false,false,false,false,false,false,true,true,true,true,true],
#[true,true,true,true,true,true,true,true,true,true,false],
#[false,false,false,false,false,false,false,false,false,false,false],
#[false,true,false,false,false,false,true,false,false,false,false],
#[false,true,false,false,false,false,true,false,false,false,false],
#[true,true,true,true,true,true,true,true,true,true,false]
]
def head3Observer : DFA 8 := arrDFA (by decide) head3Tr head3Final 1
theorem head3_seed : head3Observer.accepts ⟨[7],some 18⟩ := rfl
theorem head3_first : head3Observer.accepts ⟨[5,0],some 18⟩ := rfl
theorem head3_second : ¬ head3Observer.accepts ⟨[6,7],some 18⟩ := by
  intro h
  have he : head3Observer.final (head3Observer.run head3Observer.start [6,7]) (some 18) = false := by decide +kernel
  exact Bool.false_ne_true (he.symm.trans h)
theorem head3_split_aliases : head3Observer.run head3Observer.start [6,7] ≠ head3Observer.run head3Observer.start [5,0] := by decide +kernel
def pairRows : Array (Fin 9 × Fin 8) := #[(0,0),(1,1),(2,1),(2,2),(3,1),(4,3),(5,1),(5,4),(6,5),(7,6),(8,7)]
def pairTr : Array (Array Nat) := #[
#[1,1,1,1,1,2,3,1,1,4,5,1,1,1,1,1,1,1,1],
#[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],
#[6,6,6,6,6,6,6,6,6,2,1,1,1,1,1,1,1,1,1],
#[7,7,7,7,7,7,7,7,7,3,1,1,1,1,1,1,1,1,1],
#[1,1,1,1,1,1,1,1,1,4,6,6,6,6,6,6,6,6,6],
#[1,1,1,1,1,1,1,1,8,1,1,1,1,1,1,1,1,9,7],
#[6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6],
#[7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7],
#[1,10,7,7,7,7,7,7,7,7,5,7,7,7,7,7,7,7,7],
#[1,10,7,7,7,7,7,7,7,1,5,7,7,7,7,7,7,7,7],
#[1,1,1,1,1,1,1,1,8,7,1,1,1,1,1,1,1,9,7]
]
def pairDecode (a : Fin 11) : Fin 9 × Fin 8 := pairRows[a.val]!
def pair11 : DFA 11 where
  positive := by decide
  step := arrStep (by decide) pairTr 1
  final a c := min2.final (pairDecode a).1 c
theorem pair_init : pairDecode pair11.start = (min2.start,head3Observer.start) := by decide +kernel
theorem pair_empty : pairDecode 1 = (1,1) := by decide +kernel
theorem pair_step_small : ∀ (a : Fin 11) (q : Fin 19), pairDecode (pair11.step a q.val) =
    (min2.step (pairDecode a).1 q.val,head3Observer.step (pairDecode a).2 q.val) := by decide +kernel
theorem pair_step_all (a : Fin 11) (q : Nat) : pairDecode (pair11.step a q) =
    (min2.step (pairDecode a).1 q,head3Observer.step (pairDecode a).2 q) := by
  by_cases h : q<19
  · exact pair_step_small a ⟨q,h⟩
  · change pairDecode (arrStep (by decide : 0<11) pairTr 1 a q) =
      (arrStep (by decide : 0<9) minTr2 1 (pairDecode a).1 q,
        arrStep (by decide : 0<8) head3Tr 1 (pairDecode a).2 q)
    simp [arrStep,h,pair_empty]
theorem pair_run (a : Fin 11) (xs : List Nat) : pairDecode (pair11.run a xs) =
    (min2.run (pairDecode a).1 xs,head3Observer.run (pairDecode a).2 xs) := by
  induction xs generalizing a with
  | nil => rfl
  | cons q qs ih => rw [DFA.run_cons,DFA.run_cons,DFA.run_cons,ih,pair_step_all]
theorem pair_language (w : Word) : pair11.accepts w ↔ min2.accepts w := by
  unfold DFA.accepts
  change min2.final (pairDecode (pair11.run pair11.start w.pairs)).1 w.center = true ↔ _
  rw [pair_run,pair_init]
theorem pair_seed_first : pair11.run pair11.start [7] ≠ pair11.run pair11.start [5,0] := by decide +kernel
theorem pair_seed_second : pair11.run pair11.start [7] ≠ pair11.run pair11.start [6,7] := by decide +kernel
theorem pair_first_second : pair11.run pair11.start [5,0] ≠ pair11.run pair11.start [6,7] := by decide +kernel
theorem pair_next_alias : pair11.run pair11.start [7,5] = pair11.run pair11.start [7] := by decide +kernel
def pairRepair : DFA (54*11) := join learner54 pair11
theorem pairRepair_safe_image : Safe (image pairRepair) := join_safe_image _ _ learner_image_safe
theorem pairRepair_seed_excluded : ¬ (TerminalGraph.greatestRepair pairRepair).accepts ⟨[7],some 18⟩ := by
  intro h
  have hn := family_repair_conflict (TerminalGraph.greatestRepair pairRepair) (TerminalGraph.greatestRepair_closed pairRepair)
    (TerminalGraph.greatestRepair_image_safe pairRepair pairRepair_safe_image) h 0
  apply hn
  change (join learner54 pair11).run (join learner54 pair11).start [7,5] =
    (join learner54 pair11).run (join learner54 pair11).start [7]
  rw [join_start,join_run,join_run,pair_next_alias]
  rw [show learner54.run learner54.start [7,5] = learner54.run learner54.start [7] from family_input_state 0]
#print axioms head3_seed
#print axioms head3_first
#print axioms head3_second
#print axioms head3_split_aliases
#print axioms pair_init
#print axioms pair_empty
#print axioms pair_step_small
#print axioms pair_step_all
#print axioms pair_run
#print axioms pair_language
#print axioms pair_seed_first
#print axioms pair_seed_second
#print axioms pair_first_second
#print axioms pair_next_alias
#print axioms pairRepair_safe_image
#print axioms pairRepair_seed_excluded
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage
