import P196.Actual196NongrowthAdjacency.VonePzeroTerminalPorts
open SevenColumn
open P196.Actual196NongrowthAdjacency.VoneNextGrowingFiveColumnHistory
open P196.Actual196NongrowthAdjacency.VonePzeroTerminalPorts
set_option autoImplicit false
set_option Elab.async false

example
    (w last : Nat) (wBit : w<2) (s1 s2 s3 : List Nat)
    (first : NoOverflow [10+w,last] s1 1 0)
    (second : NoOverflow s1 s2 0 0)
    (third : NoOverflow s2 s3 1 0) :
    ∃ B D H nx ny nz,
      B<19 ∧ D<19 ∧ H<19 ∧ nx<2 ∧ ny<2 ∧ nz<2 ∧
      s1=[4+w,B] ∧ s2=[2,D] ∧ s3=[0,H] ∧
      SevenColumn.carry B nx=1-w ∧ last=lowDigit B 0+lowDigit B nx ∧
      SevenColumn.carry D ny=w ∧ B=lowDigit D 0+lowDigit D ny ∧
      SevenColumn.carry H nz=1 ∧ D=lowDigit H 0+lowDigit H nz := by
  exact P196.Actual196NongrowthAdjacency.VonePzeroTerminalPorts.three_nongrowing_suffixes w last wBit s1 s2 s3 first second third
#print axioms P196.Actual196NongrowthAdjacency.VonePzeroTerminalPorts.three_nongrowing_suffixes

example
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
  exact P196.Actual196NongrowthAdjacency.VonePzeroTerminalPorts.three_nongrowing_terminal_ports w u z r last B D H nx ny nz wBit uBit zBit rBit nxBit nyBit nzBit order bBound dBound hBound terminalBound cases reverse1 emitted1 reverse2 emitted2 reverse3 emitted3
#print axioms P196.Actual196NongrowthAdjacency.VonePzeroTerminalPorts.three_nongrowing_terminal_ports

example (w u z q last r : Nat) :
    P196.Actual196NongrowthAdjacency.VoneNextGrowingFiveColumnHistory.LastCases w u z q last r ↔
    ((u=0 ∧ z=0 ∧ last=9*r ∧ r≤q) ∨
  (u=1 ∧ z=0 ∧ w=1 ∧ last=1+9*r) ∨
  (u=0 ∧ z=1 ∧ last=9+9*r ∧ q≤r) ∨
  (u=1 ∧ z=1 ∧ w=1 ∧ q=0 ∧ r=1 ∧ last=9)) := by rfl
