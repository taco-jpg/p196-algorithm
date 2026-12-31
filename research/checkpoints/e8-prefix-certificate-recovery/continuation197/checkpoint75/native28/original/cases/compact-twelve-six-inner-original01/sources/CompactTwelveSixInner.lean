import CompactCheck
import OddEndsSpec

/-! A free-odd physical terminal and powers of one spatial edge.
The three/seven-column loops are not claimed to have primitive periods.
No exterior Border or original donor connection is supplied.
OddEndsSpec contains the eight literal historical definitions only. -/
namespace Rec0Rotation.CompactTwelveSixInner
open Agent120.Neutral W20Spatial
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def innerPort (t : Nat) : W20Spatial.Port :=
  if t % 2 = 0 then ⟨1, 1, 3⟩ else ⟨0, 0, 0⟩
def innerColumn (t : Nat) : Nat := if t % 2 = 0 then 12 else 6
def terminalRow (t : Nat) : List Nat :=
  match t % 4 with | 0 => [12] | 3 => [6] | _ => []
def innerProfile : W20Spatial.Profile := fun i => innerPort i.val
def spatialColumn : W20Spatial.Column := fun i => innerColumn i.val
def terminalRows : W20Spatial.Time → List Nat := fun i => terminalRow i.val

def innerRow (n t : Nat) : List Nat :=
  List.replicate n (innerColumn t) ++ terminalRow t ++
    List.replicate n (innerColumn t)

private theorem four_ends (i : Fin 4) :
    OddReturn.EndAt i.val (innerPort i.val) (terminalRow i.val)
      (terminalRow (i.val + 1)) := by
  have hi := i.isLt
  have h : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
  rcases h with h | h | h | h
  all_goals
    simp [OddReturn.EndAt, OddReturn.payload, OddReturn.pull, OddReturn.push,
      Valid, Legal, W20ScalarT240.clock, innerPort, terminalRow, norm, pairs, h]

private theorem terminal_step (t : Nat) :
    OddReturn.EndAt t (innerPort t) (terminalRow t) (terminalRow (t + 1)) := by
  have h := four_ends ⟨t % 4, by omega⟩
  have htwo : (t % 4) % 2 = t % 2 := by omega
  have hnext : (t % 4 + 1) % 4 = (t + 1) % 4 := by omega
  simpa only [OddReturn.EndAt, OddReturn.payload, OddReturn.pull, OddReturn.push,
    Valid, Legal, W20ScalarT240.clock, innerPort, terminalRow,
    Nat.mod_mod, htwo, hnext] using h

/-- Original EndAt and its canonical center, including the 239-to-zero seam. -/
theorem physical_terminal :
    OddReturn.Closes innerProfile terminalRows ∧ OddReturn.Ends innerProfile := by
  have hc : OddReturn.Closes innerProfile terminalRows := by
    intro i
    have ht : terminalRow (tick i).val = terminalRow (i.val + 1) := by
      have hm : (tick i).val % 4 = (i.val + 1) % 4 := by
        unfold tick
        dsimp only
        omega
      unfold terminalRow
      rw [hm]
    change OddReturn.EndAt i.val (innerPort i.val) (terminalRow i.val)
      (terminalRow (tick i).val)
    rw [ht]
    exact terminal_step i.val
  have he : terminalRows = OddReturn.center innerProfile := by
    funext i
    have ht : i.val % 2 = (i.val % 4) % 2 := by omega
    have hp : (OddReturn.prev i).val % 2 = (i.val % 4 + 1) % 2 := by
      unfold OddReturn.prev
      dsimp only
      omega
    have hphase : i.val % 4 = 0 ∨ i.val % 4 = 1 ∨
        i.val % 4 = 2 ∨ i.val % 4 = 3 := by omega
    rcases hphase with hphase | hphase | hphase | hphase
    all_goals
      simp [terminalRows, terminalRow, OddReturn.center,
        innerProfile, innerPort, ht, hp, hphase]
  refine ⟨hc, ?_⟩
  unfold OddReturn.Ends
  rw [← he]
  exact hc

private theorem four_links (i : Fin 4) :
    Step i.val (innerPort i.val) (innerColumn i.val)
      (innerColumn (i.val + 1)) (innerPort i.val) := by
  have hi := i.isLt
  have h : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
  rcases h with h | h | h | h
  all_goals
    simp [Step, Valid, Legal, Emit, W20Spatial.Bind,
      W20ScalarT240.clock, W20ScalarT240.advance, innerPort, innerColumn, h]

/-- The complete port profile returns after one actual spatial edge. -/
theorem column_link : Link innerProfile spatialColumn innerProfile := by
  intro i
  have h := four_links ⟨i.val % 4, by omega⟩
  have htwo : (i.val % 4) % 2 = i.val % 2 := by omega
  have hnext : (i.val % 4 + 1) % 2 = (tick i).val % 2 := by
    unfold tick
    dsimp only
    omega
  change Step i.val (innerPort i.val) (innerColumn i.val)
    (innerColumn (tick i).val) (innerPort i.val)
  simpa only [Step, Valid, Legal, Emit, W20Spatial.Bind,
    W20ScalarT240.clock, W20ScalarT240.advance,
    innerPort, innerColumn, Nat.mod_mod, htwo, hnext] using h

private theorem four_rows :
    ∀ b : Bool, ∀ i : Fin 4,
      let n := if b then 7 else 3
      compactOK i.val (innerPort i.val) (innerRow n i.val) = true ∧
      compactStep i.val (innerPort i.val) (innerRow n i.val) =
        innerRow n (i.val + 1) ∧
      (innerRow n i.val).reverse = innerRow n i.val ∧
      (innerRow n i.val).length =
        (if i.val % 4 = 0 ∨ i.val % 4 = 3 then 2*n+1 else 2*n) ∧
      (innerRow n i.val).head? = some (innerColumn i.val) ∧
      (innerRow n i.val).all (fun x => decide (x ≤ 18)) = true := by
  decide +kernel

/-- Exact physical three/seven-column rows: widths7/6 or15/14, head12/6. -/
theorem three_seven_physical (n : Nat) (hn : n = 3 ∨ n = 7) (t : Nat) :
    compactOK t (innerPort t) (innerRow n t) = true ∧
    compactStep t (innerPort t) (innerRow n t) = innerRow n (t + 1) ∧
    (innerRow n t).reverse = innerRow n t ∧
    (innerRow n t).length =
      (if t % 4 = 0 ∨ t % 4 = 3 then 2*n+1 else 2*n) ∧
    (innerRow n t).head? = some (innerColumn t) ∧
    (innerRow n t).all (fun x => decide (x ≤ 18)) = true := by
  have htwo : (t % 4) % 2 = t % 2 := by omega
  have hnext4 : (t % 4 + 1) % 4 = (t + 1) % 4 := by omega
  have hnext2 : (t % 4 + 1) % 2 = (t + 1) % 2 := by omega
  rcases hn with rfl | rfl
  · have h := four_rows false ⟨t % 4, by omega⟩
    try dsimp only at h
    simpa only [compactOK, compactStep,
      innerRow, innerPort, innerColumn, terminalRow,
      Nat.mod_mod, htwo, hnext4, hnext2] using h
  · have h := four_rows true ⟨t % 4, by omega⟩
    try dsimp only at h
    simpa only [compactOK, compactStep,
      innerRow, innerPort, innerColumn, terminalRow,
      Nat.mod_mod, htwo, hnext4, hnext2] using h

/-- Period four is for the same actual rows and the same supplied ports. -/
theorem inner_period (n t : Nat) :
    innerRow n (t + 4) = innerRow n t ∧ innerPort (t + 4) = innerPort t := by
  have hfour : (t + 4) % 4 = t % 4 := by omega
  have htwo : (t + 4) % 2 = t % 2 := by omega
  constructor
  · unfold innerRow innerColumn terminalRow
    rw [hfour, htwo]
  · unfold innerPort
    rw [htwo]

#print axioms physical_terminal
#print axioms column_link
#print axioms three_seven_physical
#print axioms inner_period
end Rec0Rotation.CompactTwelveSixInner
