function renderSavedResiduePotentialLean(data, certificate) {
  const option = x => x === null ? "none" : "(some " + x + ")";
  const es=data.edges.map(e=>"  ⟨"+[e.source,e.target,e.input,e.output].join(", ")+ "⟩").join(",\n");
  const ts=data.terminalRows.map(t=>"  ⟨"+t.source+", "+option(t.center)+", "+option(t.extra)+", "+option(t.outputCenter)+"⟩").join(",\n");
  return `import P196.FoldedDFAMonitor.FinitePrefixCertificate.Core

/-! New arithmetic implementation certificate for the exact saved 46-state table.
No Ready/stepWord literal or previously established arithmetic theorem is rerun.
The correspondence of this literal table to the canonical transducer is an
external source binding, not an additional axiom of this file. -/
namespace Agent104.DFASafety.NativeRefinements.SavedTableResiduePotential0001
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

structure Edge where
  source : Nat
  target : Nat
  input : Nat
  output : Nat
  deriving DecidableEq

structure Terminal where
  source : Nat
  center : Option Nat
  extra : Option Nat
  outputCenter : Option Nat
  deriving DecidableEq

def potential : Array Nat := #[${certificate.potential.join(", ")}]
def pot (q : Nat) : Nat := potential.getD q 0

def edges : List Edge := [
${es}
]
def terminalRows : List Terminal := [
${ts}
]

private theorem initial_potential_checked : pot 0 = 0 ∧ pot 1 = 0 := by
  decide +kernel

theorem edges_potential_checked :
    edges.all (fun e => decide (
      e.source < 46 ∧ e.target < 46 ∧
      (pot e.target + 2 * e.input) % 9 = (pot e.source + e.output) % 9)) = true := by
  decide +kernel

theorem terminals_potential_checked :
    terminalRows.all (fun t => decide (
      t.source < 46 ∧
      (t.center.getD 0) % 2 = 0 ∧
      (t.outputCenter.getD 0) % 2 = 0 ∧
      (pot t.source + t.extra.getD 0 + (t.outputCenter.getD 0) / 2) % 9 =
        (t.center.getD 0) % 9)) = true := by
  decide +kernel

private theorem edge_charge (e : Edge) (he : e ∈ edges) :
    (pot e.target + 2 * e.input) % 9 = (pot e.source + e.output) % 9 := by
  have h := of_decide_eq_true (List.all_eq_true.mp edges_potential_checked e he)
  exact h.2.2

private theorem terminal_charge (t : Terminal) (ht : t ∈ terminalRows) :
    (pot t.source + t.extra.getD 0 + (t.outputCenter.getD 0) / 2) % 9 =
      (t.center.getD 0) % 9 ∧
    (t.center.getD 0) % 2 = 0 := by
  have h := of_decide_eq_true (List.all_eq_true.mp terminals_potential_checked t ht)
  exact ⟨h.2.2.2, h.2.1⟩

inductive Path : Nat → Nat → List Nat → List Nat → Prop
  | nil (s : Nat) : Path s s [] []
  | cons (e : Edge) (he : e ∈ edges) {t : Nat} {xs ys : List Nat}
      (rest : Path e.target t xs ys) :
      Path e.source t (e.input :: xs) (e.output :: ys)

private theorem path_charge {s t : Nat} {xs ys : List Nat}
    (hp : Path s t xs ys) :
    (pot t + 2 * xs.sum) % 9 = (pot s + ys.sum) % 9 := by
  induction hp with
  | nil s => simp
  | @cons e he t xs ys rest ih =>
      have h := edge_charge e he
      simp only [List.sum_cons]
      omega

/-- Any length of accepted saved-table path has the existing numeric
doubling residue, including the exact extra-pair and doubled-center convention. -/
theorem completed_path_mod9 {initial stop : Nat} {xs ys : List Nat}
    (hinit : initial = 0 ∨ initial = 1)
    (hp : Path initial stop xs ys)
    (t : Terminal) (ht : t ∈ terminalRows) (hstop : t.source = stop) :
    (ys.sum + t.extra.getD 0 + (t.outputCenter.getD 0) / 2) % 9 =
      (2 * (xs.sum + (t.center.getD 0) / 2)) % 9 := by
  have hpath := path_charge hp
  have hi : pot initial = 0 := by
    rcases hinit with h0 | h1
    · rw [h0]
      exact initial_potential_checked.1
    · rw [h1]
      exact initial_potential_checked.2
  rw [hi, Nat.zero_add] at hpath
  rcases terminal_charge t ht with ⟨hterminal, heven⟩
  rw [hstop] at hterminal
  omega

#print axioms edges_potential_checked
#print axioms terminals_potential_checked
#print axioms completed_path_mod9
end Agent104.DFASafety.NativeRefinements.SavedTableResiduePotential0001
`;
}