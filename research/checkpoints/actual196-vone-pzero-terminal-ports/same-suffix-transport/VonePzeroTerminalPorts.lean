import P196.Actual196NongrowthAdjacency.VoneNextGrowingFiveColumnHistory

/-! SOURCE_ONLY_UNCOMPILED.
Terminal algebra for three SAME nongrowing predecessor tails in the
p=0, q=1 growing history. The terminal bound is an explicit premise.
The actual-history consumer remains a separate proof obligation.
-/
namespace P196.Actual196NongrowthAdjacency.VonePzeroTerminalPorts
open SevenColumn
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open P196.Actual196NongrowthAdjacency.TenThreeZeroFourThirteenHistory
open P196.Actual196NongrowthAdjacency.VoneNextGrowingFiveColumnHistory
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem three_nongrowing_suffixes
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
  obtain ⟨a,x,tail1,word1,aBound,xBit,reverse1,emitted1,rest1⟩ :=
    fourThirteenOld[nongrowing_uncons] first
  obtain ⟨value1,port1,lower1⟩ := nongrowing_inverse_unique (10+w) a 1 0 x
    (by omega) (by omega) (by omega) aBound (by decide) xBit reverse1 emitted1
  have aValue : a=4+w := by
    rcases (show w=0 ∨ w=1 by omega) with hw | hw <;> omega
  have xValue : x=1-w := by
    rcases (show w=0 ∨ w=1 by omega) with hw | hw <;> omega
  rw [lower1,xValue] at rest1
  obtain ⟨B,nx,endTail1,wordB,bBound,nxBit,reverseB,emittedB,end1⟩ :=
    fourThirteenOld[nongrowing_uncons] rest1
  have s1Word : s1=[4+w,B] := by
    cases end1
    rw [word1,wordB,aValue]
  rw [s1Word] at second
  obtain ⟨b,y,tail2,word2,bFirstBound,yBit,reverse2,emitted2,rest2⟩ :=
    fourThirteenOld[nongrowing_uncons] second
  obtain ⟨value2,port2,lower2⟩ := nongrowing_inverse_unique (4+w) b 0 0 y
    (by omega) (by omega) (by omega) bFirstBound (by decide) yBit reverse2 emitted2
  have bValue : b=2 := by
    rcases (show w=0 ∨ w=1 by omega) with hw | hw <;> omega
  have yValue : y=w := by
    rcases (show w=0 ∨ w=1 by omega) with hw | hw <;> omega
  rw [lower2,yValue] at rest2
  obtain ⟨D,ny,endTail2,wordD,dBound,nyBit,reverseD,emittedD,end2⟩ :=
    fourThirteenOld[nongrowing_uncons] rest2
  have s2Word : s2=[2,D] := by
    cases end2
    rw [word2,wordD,bValue]
  rw [s2Word] at third
  obtain ⟨c,z,tail3,word3,cBound,zBit,reverse3,emitted3,rest3⟩ :=
    fourThirteenOld[nongrowing_uncons] third
  obtain ⟨value3,port3,lower3⟩ := nongrowing_inverse_unique 2 c 1 0 z
    (by decide) (by decide) (by decide) cBound (by decide) zBit reverse3 emitted3
  have cValue : c=0 := value3
  have zValue : z=1 := port3
  rw [lower3,zValue] at rest3
  obtain ⟨H,nz,endTail3,wordH,hBound,nzBit,reverseH,emittedH,end3⟩ :=
    fourThirteenOld[nongrowing_uncons] rest3
  have s3Word : s3=[0,H] := by
    cases end3
    rw [word3,wordH,cValue]
  exact ⟨B,D,H,nx,ny,nz,bBound,dBound,hBound,nxBit,nyBit,nzBit,
    s1Word,s2Word,s3Word,reverseB,emittedB,reverseD,emittedD,reverseH,emittedH⟩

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

#print axioms three_nongrowing_suffixes
#print axioms three_nongrowing_terminal_ports
end P196.Actual196NongrowthAdjacency.VonePzeroTerminalPorts
