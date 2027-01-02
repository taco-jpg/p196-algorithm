import P196.OriginalCountObserver.NineOutputPortGrammar
namespace P196.OriginalCountObserver.NineOutputPortGrammarAudit
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalForwardImage
open P196.OriginalCountObserver.NineOutputPortGrammar
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

example : Port = Fin 44 := rfl
example (i : Port) : State := portState i
example (i : Port) : List (Nat × Port) := nextPorts i
example (s : State) : Prop := PhysicalPort s
example (i : Port) : Nat := component i
example : FinishRow = (Option Nat × Option Nat × Option Nat) := rfl
example (i : Port) : List FinishRow := finishRows i
example (i j : Port) (xs : List Nat) : Prop := NineWalk i xs j
example (s : State) (xs : List Nat) (t : State) : Prop := NineSuffix s xs t
example (s : State) (xs : List Nat) (n : Nat)
    (t : State) (c z : Option Nat) : Prop := FinishedNineSuffix s xs n t c z

theorem checked_pair_path_nines_iff (s : State) (xs : List Nat) (n : Nat)
    (t : State) (hs : PhysicalPort s) :
    PairPath s xs (List.replicate n 9) t ↔
      xs.length = n ∧ NineSuffix s xs t :=
  pair_path_nines_iff s xs n t hs

theorem checked_nonempty_original_prefix_port (b : Nat) (hb : b ≤ 1)
    (xs ys : List Nat) (t : State)
    (hp : PairPath (initial b) xs ys t) (hne : ys ≠ []) :
    PhysicalPort t :=
  nonempty_original_prefix_port b hb xs ys t hp hne

theorem checked_nine_walk_component {i j : Port} {xs : List Nat}
    (hp : NineWalk i xs j) : component i = component j :=
  nine_walk_component hp

theorem checked_component_connected_iff (i j : Port) :
    component i = component j ↔
      ∃ xs : List Nat, NineWalk i xs j ∧ xs.length ≤ 7 :=
  component_connected_iff i j

theorem checked_every_port_recurrent (i : Port) :
    ∃ xs : List Nat, xs ≠ [] ∧ xs.length ≤ 8 ∧
      PairPath (portState i) xs (List.replicate xs.length 9) (portState i) :=
  every_port_recurrent i

theorem checked_nine_finish_iff (i : Port) (c e z : Option Nat) :
    (Terminal (portState i) c ∧
      terminalExtra (portState i) c = e ∧
      terminalCenter (portState i) c = z ∧
      (e = none ∨ e = some 9)) ↔
      (c,e,z) ∈ finishRows i :=
  nine_finish_iff i c e z

theorem checked_finished_nines_iff (s : State) (xs : List Nat) (n : Nat)
    (t : State) (c z : Option Nat) (hs : PhysicalPort s) :
    (∃ ys : List Nat, PairPath s xs ys t ∧ Terminal t c ∧
      ys ++ (terminalExtra t c).toList = List.replicate n 9 ∧
      terminalCenter t c = z) ↔
    FinishedNineSuffix s xs n t c z :=
  finished_nines_iff s xs n t c z hs

theorem checked_finished_nine_component {i j : Port} {xs : List Nat}
    (c e z : Option Nat) (hp : NineWalk i xs j)
    (ht : (c,e,z) ∈ finishRows j) :
    component i = component j ∧ component i < 6 :=
  finished_nine_component c e z hp ht

theorem checked_original_nine_tail_realization (b : Nat) (hb : b ≤ 1)
    (front cap xs : List Nat) (s t : State) (n : Nat) (c z : Option Nat)
    (hcap : cap ≠ []) (hp : PairPath (initial b) front cap s)
    (ht : FinishedNineSuffix s xs n t c z) :
    Ready (⟨front ++ xs,c⟩ : Word) ∧
      stepWord (⟨front ++ xs,c⟩ : Word) =
        ⟨cap ++ List.replicate n 9,z⟩ :=
  original_nine_tail_realization b hb front cap xs s t n c z hcap hp ht

#print axioms P196.OriginalCountObserver.NineOutputPortGrammarAudit.checked_pair_path_nines_iff
#print axioms P196.OriginalCountObserver.NineOutputPortGrammarAudit.checked_nonempty_original_prefix_port
#print axioms P196.OriginalCountObserver.NineOutputPortGrammarAudit.checked_nine_walk_component
#print axioms P196.OriginalCountObserver.NineOutputPortGrammarAudit.checked_component_connected_iff
#print axioms P196.OriginalCountObserver.NineOutputPortGrammarAudit.checked_every_port_recurrent
#print axioms P196.OriginalCountObserver.NineOutputPortGrammarAudit.checked_nine_finish_iff
#print axioms P196.OriginalCountObserver.NineOutputPortGrammarAudit.checked_finished_nines_iff
#print axioms P196.OriginalCountObserver.NineOutputPortGrammarAudit.checked_finished_nine_component
#print axioms P196.OriginalCountObserver.NineOutputPortGrammarAudit.checked_original_nine_tail_realization
end P196.OriginalCountObserver.NineOutputPortGrammarAudit
