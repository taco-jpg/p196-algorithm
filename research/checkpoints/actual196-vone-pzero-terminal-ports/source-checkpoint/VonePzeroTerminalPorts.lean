import P196.Actual196NongrowthAdjacency.VoneNextGrowingFiveColumnHistory

/-! SOURCE_ONLY_UNCOMPILED.
Terminal algebra for three SAME nongrowing predecessor tails in the
p=0, q=1 growing history. The terminal bound is an explicit premise.
The actual-history consumer remains a separate proof obligation.
-/
namespace P196.Actual196NongrowthAdjacency.VonePzeroTerminalPorts
open SevenColumn
open P196.Actual196NongrowthAdjacency.VoneNextGrowingFiveColumnHistory
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem three_nongrowing_terminal_ports
    (w u z r last B D H nx ny nz : Nat)
    (wBit : w<2) (uBit : u<2) (zBit : z<2) (rBit : r<2)
    (nxBit : nx<2) (nyBit : ny<2) (nzBit : nz<2)
    (order : u≤w) (bBound : B<19) (dBound : D<19) (hBound : H<19)
    (terminalBound : H≤10)
    (cases : LastCases w u z 1 last r)
    (reverse1 : SevenColumn.carry B nx=1-w)
    (emitted1 : last=lowDigit B 0+lowDigit B nx)
    (reverse2 : SevenColumn.carry D ny=w)
    (emitted2 : B=lowDigit D 0+lowDigit D ny)
    (reverse3 : SevenColumn.carry H nz=1)
    (emitted3 : D=lowDigit H 0+lowDigit H nz) :
    w=1 ∧ u=0 ∧ z=1 ∧ r=1 ∧ last=18 ∧
    B=9 ∧ D=9 ∧ H=9 ∧ nx=0 ∧ ny=1 ∧ nz=1 := by
  have high : 9≤H := by
    have original := reverse3
    simp only [SevenColumn.carry] at original
    omega
  rcases (show H=9 ∨ H=10 by omega) with terminalValue | terminalValue
  · have terminalPorts : D=9 ∧ nz=1 := by
      have originalReverse := reverse3
      have originalEmission := emitted3
      rw [terminalValue] at originalReverse originalEmission
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at
        originalReverse originalEmission
      omega
    have dNine : D=9 := terminalPorts.1
    have wOne : w=1 := by
      apply Classical.byContradiction
      intro notOne
      have wZero : w=0 := by omega
      have secondReverse := reverse2
      have secondEmission := emitted2
      have firstEmission := emitted1
      rw [dNine,wZero] at secondReverse
      rw [dNine] at secondEmission
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at
        secondReverse secondEmission firstEmission
      have terminalCases := cases
      unfold LastCases at terminalCases
      rcases terminalCases with c | c | c | c <;> omega
    have secondReverse := reverse2
    have secondEmission := emitted2
    have firstReverse := reverse1
    have firstEmission := emitted1
    rw [dNine,wOne] at secondReverse
    rw [dNine] at secondEmission
    rw [wOne] at firstReverse
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at
      secondReverse secondEmission firstReverse firstEmission
    unfold LastCases at cases
    rcases cases with c | c | c | c <;> omega
  · have thirdEmission := emitted3
    have secondReverse := reverse2
    have secondEmission := emitted2
    have firstReverse := reverse1
    rw [terminalValue] at thirdEmission
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at
      thirdEmission secondReverse secondEmission firstReverse
    omega

#print axioms three_nongrowing_terminal_ports
end P196.Actual196NongrowthAdjacency.VonePzeroTerminalPorts
