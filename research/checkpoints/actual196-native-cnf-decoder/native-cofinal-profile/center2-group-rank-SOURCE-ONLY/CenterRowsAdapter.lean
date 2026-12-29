import OutputTerminalProfile
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000

/-- Finite deterministic observer with the output CENTER as base finish,
    independent of all emitted pair symbols. The generic preObs engine
    already proves exact physical Link semantics. -/
def centerObs0 : HeadObs (Fin 1) where
  start := 0
  step _ _ := 0
  finish _ c := [c]

def concreteKey {K : Nat} (a : Nat × Fin K) : Nat := a.1*K+a.2.val

def canonicalCenterMove {K : Nat} (O : HeadObs (Fin K)) (S : List (Nat × Fin K)) (q : Nat) : List (Nat × Fin K) :=
  canonicalList concreteKey (S.flatMap fun a => rowMove O a q)

def canonicalCenterFinish {K : Nat} (O : HeadObs (Fin K)) (S : List (Nat × Fin K)) (c : Option Nat) : List (Option Nat) :=
  canonicalList headKey (S.flatMap fun a => rowFinish O a c)

structure CenterRows {K R : Nat} (O : HeadObs (Fin K)) (D : DFA R) where
  rows : Fin R → List (Nat × Fin K)
  initial : rows D.start=[(0,O.start)]
  exact : ∀ a q, rows (D.step a q)=canonicalCenterMove O (rows a) q

theorem center_rows_run {K R : Nat} (O : HeadObs (Fin K)) (D : DFA R) (T : CenterRows O D)
    (a : Fin R) (S : List (Nat × Fin K)) (hS : ∀ x, x∈T.rows a ↔ x∈S)
    (xs : List Nat) (z : Nat × Fin K) :
    z∈T.rows (D.run a xs) ↔ z∈obsRun (preObs O) S xs := by
  induction xs generalizing a S with
  | nil => exact hS z
  | cons q qs ih =>
    rw [DFA.run_cons]
    change z∈T.rows (D.run (D.step a q) qs) ↔ z∈obsRun (preObs O) (S.flatMap (fun a => rowMove O a q)) qs
    apply ih
    intro y
    rw [T.exact,canonicalCenterMove,canonicalList_mem]
    simp only [List.mem_flatMap]
    exact exists_congr (fun x => and_congr (hS x) Iff.rfl)

theorem center_rows_finish {K R : Nat} (O : HeadObs (Fin K)) (D : DFA R) (T : CenterRows O D) (w : Word) (h : Option Nat) :
    h∈canonicalCenterFinish O (T.rows (D.run D.start w.pairs)) w.center ↔ h∈Heads (preObs O) w := by
  rw [canonicalCenterFinish,canonicalList_mem]
  change h∈(T.rows (D.run D.start w.pairs)).flatMap (fun a => rowFinish O a w.center) ↔
    h∈(seen (preObs O) w.pairs).flatMap (fun a => rowFinish O a w.center)
  simp only [List.mem_flatMap]
  exact exists_congr (fun a => and_congr (center_rows_run O D T D.start [(0,O.start)] (fun x => by rw [T.initial]) w.pairs a) Iff.rfl)

/-- A finite transition table's word action agrees with that used by the
    already verified generic multivalued observation consumer. -/
def observedDFA {K : Nat} (D : DFA K) (signature : Fin K → Option Nat → List (Option Nat)) : HeadObs (Fin K) where
  start := D.start
  step := D.step
  finish := signature

theorem observed_run {K : Nat} (D : DFA K) (signature : Fin K → Option Nat → List (Option Nat))
    (a : Fin K) (xs : List Nat) : obsRun (observedDFA D signature) a xs=D.run a xs := by
  induction xs generalizing a with
  | nil => rfl
  | cons q qs ih => exact ih _

theorem center0_exact (w : Word) (h : Option Nat) : h∈Heads centerObs0 w ↔ w.center=h := by
  change h∈[w.center] ↔ w.center=h
  simp [eq_comm]

#print axioms center_rows_run
#print axioms center_rows_finish
#print axioms observed_run
#print axioms center0_exact
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage
