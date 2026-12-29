import P196.FoldedDFAMonitor.NativeEncodingCompleteness.SafetyWitness

/-!
A three-parameter necessary condition for original Closed/Safe actual196
invariants. The first repeated input needs a boundary-corrected output: its
physical carry path does not reset at the end of [7,1,13].
This source is uncompiled. It supplies no unbounded-state or P196 conclusion.
-/
namespace Agent104.DFASafety.Original196PumpedThreeAliasNecessaryCondition0001
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
open Agent104.DFASafety.NativeEncodingCompleteness

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Literal block repetition; all parameters count additional blocks. -/
def blocks (xs : List Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => blocks xs n ++ xs

def firstInput (n : Nat) : List Nat :=
  [7, 1] ++ blocks [13, 7, 1] n ++ [13]

def firstOutput (n : Nat) : List Nat :=
  [14, 3] ++ blocks [6, 15, 3] n ++ [7]

def secondInput (m : Nat) : List Nat :=
  [5, 17, 5] ++ blocks [5, 17, 5] m

def secondOutput (m : Nat) : List Nat :=
  [11, 14, 11] ++ blocks [11, 14, 11] m

def badInput (k : Nat) : List Nat :=
  [11, 11, 0, 11] ++ blocks [11, 11, 0, 11] k

/-- The counts are independent; zero in each position is the saved clause. -/
def ThreeAliases {N : Nat} (M : DFA N) (n m k : Nat) : Prop :=
  M.run M.start [5, 10, 7, 4] = M.run M.start (firstInput n) ∧
  M.run M.start (firstOutput n) = M.run M.start (secondInput m) ∧
  M.run M.start (secondOutput m) = M.run M.start (badInput k)

/-- The first eleven outputs in the saved actual196 canonical path. -/
private def firstElevenWords : List Word := [
  ⟨[15], some 16⟩,
  ⟨[6, 13], none⟩,
  ⟨[13, 7], none⟩,
  ⟨[4, 11], some 14⟩,
  ⟨[9, 3], some 10⟩,
  ⟨[18, 7], some 0⟩,
  ⟨[9, 16, 7], none⟩,
  ⟨[10, 6, 14], some 14⟩,
  ⟨[1, 7, 11, 10], none⟩,
  ⟨[2, 15, 3, 2], none⟩,
  ⟨[5, 10, 7, 4], none⟩]

/-- This closed check uses the unchanged original full-word update. -/
private theorem firstEleven_checked :
    checkForwardChain ⟨[7], some 18⟩ firstElevenWords = true := by
  decide

private theorem forced_word {N : Nat} (M : DFA N) (closed : Closed M)
    (seed : M.accepts ⟨[7], some 18⟩) :
    M.accepts ⟨[5, 10, 7, 4], none⟩ := by
  exact forwardChain_accepted M closed ⟨[7], some 18⟩ firstElevenWords
    firstEleven_checked seed ⟨[5, 10, 7, 4], none⟩ (by decide)

private theorem repeat_product {N : Nat} (M : DFA N)
    (s : State) (xs ys : List Nat)
    (cycle : ∀ a b : Fin N, ProductReachable M s a b →
      ProductReachable M s (M.run a xs) (M.run b ys))
    (n : Nat) (a b : Fin N) (h : ProductReachable M s a b) :
    ProductReachable M s (M.run a (blocks xs n)) (M.run b (blocks ys n)) := by
  induction n with
  | zero => simpa only [blocks, DFA.run_nil] using h
  | succ n ih =>
      simpa only [blocks, DFA.run_append] using cycle _ _ ih

/-- The repeatable three-edge segment returns to physical state 3. -/
private theorem first_cycle {N : Nat} (M : DFA N)
    (a b : Fin N) (h : ProductReachable M Table.state3 a b) :
    ProductReachable M Table.state3
      (M.run a [13, 7, 1]) (M.run b [6, 15, 3]) := by
  have h1 := product_edge M
    ⟨Table.state3, 13, 6, Table.state23⟩ (by decide) _ _ h
  have h2 := product_edge M
    ⟨Table.state23, 7, 15, Table.state2⟩ (by decide) _ _ h1
  have h3 := product_edge M
    ⟨Table.state2, 1, 3, Table.state3⟩ (by decide) _ _ h2
  exact h3

/-- The first acceptance transfer holds at every repeated-block length. -/
theorem first_transfer {N : Nat} (M : DFA N) (closed : Closed M)
    (n : Nat) (accepted : M.accepts ⟨firstInput n, none⟩) :
    M.accepts ⟨firstOutput n, none⟩ := by
  have h0 := product_initial M 0 (by decide)
  have h1 := product_edge M
    ⟨Table.state0, 7, 14, Table.state2⟩ (by decide) _ _ h0
  have h2 := product_edge M
    ⟨Table.state2, 1, 3, Table.state3⟩ (by decide) _ _ h1
  have hn := repeat_product M Table.state3 [13, 7, 1] [6, 15, 3]
    (first_cycle M) n _ _ h2
  have hlast := product_edge M
    ⟨Table.state3, 13, 7, Table.state24⟩ (by decide) _ _ hn
  have ha : M.final
      (M.step (M.run (M.run M.start [7, 1]) (blocks [13, 7, 1] n)) 13) none = true := by
    simpa only [DFA.accepts, firstInput, DFA.run_append, DFA.run_singleton] using accepted
  have hout := product_terminal M closed
    ⟨Table.state24, none, none, none⟩ (by decide) _ _ hlast ha
  simpa only [DFA.accepts, firstOutput, DFA.run_append,
    DFA.run_singleton, Option.toList_none, DFA.run_nil] using hout

/-- The second block returns to the zero-carry started state. -/
private theorem second_cycle {N : Nat} (M : DFA N)
    (a b : Fin N) (h : ProductReachable M Table.state2 a b) :
    ProductReachable M Table.state2
      (M.run a [5, 17, 5]) (M.run b [11, 14, 11]) := by
  have h1 := product_edge M
    ⟨Table.state2, 5, 11, Table.state3⟩ (by decide) _ _ h
  have h2 := product_edge M
    ⟨Table.state3, 17, 14, Table.state23⟩ (by decide) _ _ h1
  have h3 := product_edge M
    ⟨Table.state23, 5, 11, Table.state2⟩ (by decide) _ _ h2
  exact h3

/-- This acceptance transfer is compatible with simple block repetition. -/
theorem second_transfer {N : Nat} (M : DFA N) (closed : Closed M)
    (m : Nat) (accepted : M.accepts ⟨secondInput m, none⟩) :
    M.accepts ⟨secondOutput m, none⟩ := by
  have h0 := product_initial M 0 (by decide)
  have h1 := product_edge M
    ⟨Table.state0, 5, 11, Table.state3⟩ (by decide) _ _ h0
  have h2 := product_edge M
    ⟨Table.state3, 17, 14, Table.state23⟩ (by decide) _ _ h1
  have h3 := product_edge M
    ⟨Table.state23, 5, 11, Table.state2⟩ (by decide) _ _ h2
  have hm := repeat_product M Table.state2 [5, 17, 5] [11, 14, 11]
    (second_cycle M) m _ _ h3
  have ha : M.final
      (M.run (M.run M.start [5, 17, 5]) (blocks [5, 17, 5] m)) none = true := by
    simpa only [DFA.accepts, secondInput, DFA.run_append] using accepted
  have hout := product_terminal M closed
    ⟨Table.state2, none, none, none⟩ (by decide) _ _ hm ha
  simpa only [DFA.accepts, secondOutput, DFA.run_append,
    Option.toList_none, DFA.run_nil] using hout

private theorem bad_cycle {N : Nat} (M : DFA N)
    (a : Fin N) (h : MonitorReachable M a .m2) :
    MonitorReachable M (M.run a [11, 11, 0, 11]) .m2 := by
  have h1 : MonitorReachable M (M.step a 11) .m2 :=
    monitor_product_edge M a .m2 11 h (by decide)
  have h2 : MonitorReachable M (M.step (M.step a 11) 11) .m2 :=
    monitor_product_edge M _ .m2 11 h1 (by decide)
  have h3 : MonitorReachable M (M.step (M.step (M.step a 11) 11) 0) .m2 :=
    monitor_product_edge M _ .m2 0 h2 (by decide)
  have h4 : MonitorReachable M
      (M.step (M.step (M.step (M.step a 11) 11) 0) 11) .m2 :=
    monitor_product_edge M _ .m2 11 h3 (by decide)
  exact h4

private theorem repeat_bad {N : Nat} (M : DFA N)
    (k : Nat) (a : Fin N) (h : MonitorReachable M a .m2) :
    MonitorReachable M (M.run a (blocks [11, 11, 0, 11] k)) .m2 := by
  induction k with
  | zero => simpa only [blocks, DFA.run_nil] using h
  | succ k ih =>
      simpa only [blocks, DFA.run_append] using bad_cycle M _ ih

/-- Every member of the exceptional all-0/11 family is forbidden by Safe. -/
theorem bad_family_rejected {N : Nat} (M : DFA N) (safe : Safe M)
    (k : Nat) : ¬ M.accepts ⟨badInput k, none⟩ := by
  have h0 := monitor_product_initial M
  have h1 : MonitorReachable M (M.step M.start 11) .m2 :=
    monitor_product_edge M _ .m0 11 h0 (by decide)
  have h2 : MonitorReachable M (M.run M.start [11, 11]) .m2 :=
    monitor_product_edge M _ .m2 11 h1 (by decide)
  have h3 : MonitorReachable M (M.run M.start [11, 11, 0]) .m2 :=
    monitor_product_edge M _ .m2 0 h2 (by decide)
  have h4 : MonitorReachable M (M.run M.start [11, 11, 0, 11]) .m2 :=
    monitor_product_edge M _ .m2 11 h3 (by decide)
  have hk := repeat_bad M k _ h4
  have hf := monitor_product_terminal M safe _ .m2 none hk trivial (by decide)
  intro accepted
  have ha : M.final
      (M.run (M.run M.start [11, 11, 0, 11]) (blocks [11, 11, 0, 11] k)) none = true := by
    simpa only [DFA.accepts, badInput, DFA.run_append] using accepted
  exact Bool.noConfusion (ha.symm.trans hf)

/-- Every original invariant satisfies all three-parameter clauses.
This does not assert pairwise distinction of an infinite family of states. -/
theorem necessary_distinction {N : Nat} (M : DFA N)
    (closed : Closed M) (safe : Safe M)
    (seed : M.accepts ⟨[7], some 18⟩) (n m k : Nat) :
    ¬ ThreeAliases M n m k := by
  intro aliases
  have forced := forced_word M closed seed
  have first_alias : M.accepts ⟨firstInput n, none⟩ := by
    change M.final (M.run M.start [5, 10, 7, 4]) none = true at forced
    change M.final (M.run M.start (firstInput n)) none = true
    rw [aliases.1] at forced
    exact forced
  have first_output := first_transfer M closed n first_alias
  have second_alias : M.accepts ⟨secondInput m, none⟩ := by
    change M.final (M.run M.start (firstOutput n)) none = true at first_output
    change M.final (M.run M.start (secondInput m)) none = true
    rw [aliases.2.1] at first_output
    exact first_output
  have second_output := second_transfer M closed m second_alias
  have bad_accept : M.accepts ⟨badInput k, none⟩ := by
    change M.final (M.run M.start (secondOutput m)) none = true at second_output
    change M.final (M.run M.start (badInput k)) none = true
    rw [aliases.2.2] at second_output
    exact second_output
  exact bad_family_rejected M safe k bad_accept

#print axioms first_transfer
#print axioms second_transfer
#print axioms bad_family_rejected
#print axioms necessary_distinction
end Agent104.DFASafety.Original196PumpedThreeAliasNecessaryCondition0001
