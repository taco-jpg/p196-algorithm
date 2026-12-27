import P196.NeutralNineCap.EightBulkLocalColumns
import P196.NeutralNineCap.EightBulkEvenTerminalBoundary
import P196.NeutralNineCap.EightBulkWidthTwoScalarObstruction

/-! Actual phase-eight suffix alternatives for the SAME complete
positive 304*k return. The proof uses the original edges 7..14 and
their actual forward and reverse carries. No six-clock observation,
adjacent-cell equality, or complete return realization is assumed.

SOURCE REPAIR ONLY: source f7a52f1a failed original run 51941212303.
This successor repairs its observed arithmetic and tactic errors.
The successor is uncompiled; no endpoint in this module is accepted.
-/
namespace NeutralNineCap.EightBulkPhaseEightSuffixRestriction

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkEvenTerminalBoundary
open NeutralNineCap.EightBulkWidthTwoScalarObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

macro "existingPhaseEightPorts" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkRotation
    `NeutralNineCap.EightBulkRotation.port_facts))

macro "existingPhaseEightWidth" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPrefixReturn
    `NeutralNineCap.EightBulkPrefixReturn.periodic_width))

macro "existingPhaseEightEdge" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPrefixReturn
    `NeutralNineCap.EightBulkPrefixReturn.periodic_edge))

macro "existingPhaseEightCellBound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.cell_bound))

macro "existingPhaseEightLowBound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.low_bound))

macro "existingPhaseEightLowSucc" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.low_succ))

macro "existingPhaseEightHighSucc" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.high_succ))

macro "existingPhaseEightAppendGet" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.append_get_right))

macro "existingPhaseEightMiddleGet" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.middle_get))

macro "existingPhaseEightZipGet" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.zip_get))

macro "existingPhaseEightZipTerminal" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkEvenTerminalBoundary
    `NeutralNineCap.EightBulkEvenTerminalBoundary.zip_prefix_terminal))

private theorem reverse_head_at_last (Q : List Nat) (j : Nat)
    (hlen : Q.length=j+1) :
    Q.reverse.headD 0=cell Q j := by
  cases hr : Q.reverse with
  | nil =>
    have hn : Q=[] := by
      have hh := congrArg List.reverse hr
      simpa only [List.reverse_reverse,List.reverse_nil] using hh
    have hz : Q.length=0 := congrArg List.length hn
    omega
  | cons a P =>
    have hs : Q=P.reverse++[a] := by
      have hh := congrArg List.reverse hr
      simpa only [List.reverse_reverse,List.reverse_cons] using hh
    have hp : P.reverse.length=j := by
      have hh := congrArg List.length hs
      simp only [List.length_append,List.length_cons,List.length_nil] at hh
      omega
    change a=cell Q j
    rw [hs,←hp]
    have hg := existingPhaseEightAppendGet P.reverse [a] 0
    simpa only [cell,Nat.add_zero] using hg.symm

/-- The odd raw terminal is at the complete source length. It is not an
application of the interior theorem outside that theorem's range. -/

private theorem odd_terminal_exit_zero
    (F : PeriodicCapGluing.CapFrame) (Q Z : List Nat) (b : Nat)
    (hli : F.lowIn≤1) (h : Accept F Q Z) (hlen : Q.length=Z.length)
    (hf : F.lowHead0=[b] ∧ F.lowHead1=[b+1] ∧
      F.highLeft0=[] ∧ F.highLeft1=[] ∧
      F.highRight0=[b] ∧ F.highRight1=[b] ∧
      F.targetLeft=[] ∧ F.targetRight=[b+b]) :
    exitCarry Q F.lowIn=0 := by
  have he : exitCarry Q F.lowIn≤1 := exit_bound Q F.lowIn hli h.1
  have hpad : (if exitCarry Q F.lowIn=0 then F.lowHead0 else F.lowHead1)=
      [b+exitCarry Q F.lowIn] := by
    have hb : exitCarry Q F.lowIn=0 ∨ exitCarry Q F.lowIn=1 := by omega
    rcases hb with hb | hb
    · simpa only [hb,ite_true,Nat.add_zero] using hf.1
    · simpa only [hb,Nat.one_ne_zero,ite_false] using hf.2.1
  have hwin : frameWindow F Q=
      window Q F.lowIn F.highIn [b+exitCarry Q F.lowIn] [] [b] := by
    simp only [frameWindow,hpad,hf.2.2.1,hf.2.2.2.1,
      hf.2.2.2.2.1,hf.2.2.2.2.2.1,ite_self]
  have hout : window Q F.lowIn F.highIn [b+exitCarry Q F.lowIn] [] [b]=
      Z++[b+b] := by
    have hh := h.2.2.1
    rw [hwin,hf.2.2.2.2.2.2.1,hf.2.2.2.2.2.2.2,List.nil_append] at hh
    exact hh
  have hdigits : (digits Q F.lowIn).length=
      (digits Q.reverse F.highIn).reverse.length := by
    simp only [digits_length,List.length_reverse]
  have hz := existingPhaseEightZipTerminal (digits Q F.lowIn)
    (digits Q.reverse F.highIn).reverse (b+exitCarry Q F.lowIn) b [] [] hdigits
  change ((window Q F.lowIn F.highIn [b+exitCarry Q F.lowIn] [] [b]).drop
    (digits Q F.lowIn).length).headD 0=(b+exitCarry Q F.lowIn)+b at hz
  simp only [digits_length] at hz
  rw [hout,hlen,List.drop_left] at hz
  change b+b=(b+exitCarry Q F.lowIn)+b at hz
  omega


/-- A raw odd terminal coordinate is read by the complete zip. -/
private theorem odd_raw_terminal_cell (Q : List Nat) (li hi a b : Nat) :
    (window Q li hi [a] [] [b]).getD Q.length 0=a+b := by
  have ha : Q.length<(digits Q li++[a]).length := by
    simp only [List.length_append,digits_length,List.length_cons,List.length_nil]
    omega
  have hb : Q.length<((digits Q.reverse hi).reverse++[b]).length := by
    simp only [List.length_append,digits_length,List.length_reverse,
      List.length_cons,List.length_nil]
    omega
  have hz := existingPhaseEightZipGet (digits Q li++[a])
    ((digits Q.reverse hi).reverse++[b]) Q.length ha hb
  have hl : (digits Q li++[a]).getD Q.length 0=a := by
    have hh := existingPhaseEightAppendGet (digits Q li) [a] 0
    simpa only [digits_length,Nat.add_zero] using hh
  have hr : ((digits Q.reverse hi).reverse++[b]).getD Q.length 0=b := by
    have hh := existingPhaseEightAppendGet (digits Q.reverse hi).reverse [b] 0
    simpa only [digits_length,List.length_reverse,Nat.add_zero] using hh
  change (List.zipWith Nat.add (digits Q li++[a])
    ((digits Q.reverse hi).reverse++[b])).getD Q.length 0=a+b
  rw [hz,hl,hr]


/-- A finite necessary suffix alternative. All carries in these premises
are the carries later supplied by the same physical rows. -/
private theorem phase_eight_scalar_cases
    (A L H : Nat → Nat → Nat)
    (hA : ∀ u i, A u i≤18)
    (hL : ∀ u i, L u i≤1)
    (hlow : ∀ u i, i≤3 → L u (i+1)=(A u i+L u i)/10)
    (hhigh : ∀ u i, i≤3 → H u i=(A u i+H u (i+1))/10)
    (h8 : H 8 4=0) (h9 : H 9 4=0)
    (h10 : H 10 4=1) (h11 : H 11 4=0)
    (h12 : H 12 4=1) (h13 : H 13 4=0)
    (hodd : ∀ u, u=9 ∨ u=11 ∨ u=13 → ∀ i, i≤3 →
      A (u+1) i=(A u i+L u i)%10+(A u i+H u (i+1))%10)
    (heven : ∀ u, u=8 ∨ u=10 ∨ u=12 → ∀ i, 1≤i → i≤3 →
      A (u+1) i=(A u i+L u i)%10+(A u (i-1)+H u i)%10)
    (hd8 : A 8 3=10)
    (exit9 : L 9 4=0) (exit11 : L 11 4=0) (exit13 : L 13 4=0)
    (term10 : 5=L 10 4+(A 10 3+1)%10)
    (term12 : 2=L 12 4+(A 12 3+1)%10)
    (term14 : 1=L 14 4+A 14 3%10) :
    (((A 8 2=1 ∨ A 8 2=10) ∧ (A 8 1=4 ∨ A 8 1=13) ∧
        A 8 0≠A 8 1) ∨
      (A 8 1=9 ∧ (A 8 2=5 ∨ A 8 2=10) ∧ A 8 0≠A 8 1) ∨
      ((A 8 1=5 ∨ A 8 1=14) ∧ (A 8 2=5 ∨ A 8 2=14))) := by
  have lo103 : L 10 4=(A 10 3+L 10 3)/10 := hlow 10 3 (by omega)
  have lo123 : L 12 4=(A 12 3+L 12 3)/10 := hlow 12 3 (by omega)
  have lo143 : L 14 4=(A 14 3+L 14 3)/10 := hlow 14 3 (by omega)
  have fiber10 := terminal_fiber 5 1 (A 10 3) (L 10 3)
    (by omega) (hA 10 3) (hL 10 3) (by simpa only [lo103] using term10)
  have fiber12 := terminal_fiber 2 1 (A 12 3) (L 12 3)
    (by omega) (hA 12 3) (hL 12 3) (by simpa only [lo123] using term12)
  have fiber14 := terminal_fiber 1 0 (A 14 3) (L 14 3)
    (by omega) (hA 14 3) (hL 14 3) (by simpa only [Nat.add_zero,lo143] using term14)
  have d10 : A 10 3=4 ∨ A 10 3=13 := by
    simpa [terminalBase] using fiber10.2
  have d12 : A 12 3=1 ∨ A 12 3=10 := by
    simpa [terminalBase] using fiber12.2
  have d14 : A 14 3=1 ∨ A 14 3=10 := by
    simpa [terminalBase] using fiber14.2
  have lo93 : L 9 4=(A 9 3+L 9 3)/10 := hlow 9 3 (by omega)
  have lo113 : L 11 4=(A 11 3+L 11 3)/10 := hlow 11 3 (by omega)
  have lo133 : L 13 4=(A 13 3+L 13 3)/10 := hlow 13 3 (by omega)
  have odd9 : A 10 3=(A 9 3+L 9 3)%10+
      (A 9 3+H 9 4)%10 :=
    hodd 9 (Or.inl rfl) 3 (by omega)
  have odd11 : A 12 3=(A 11 3+L 11 3)%10+
      (A 11 3+H 11 4)%10 :=
    hodd 11 (Or.inr (Or.inl rfl)) 3 (by omega)
  have odd13 : A 14 3=(A 13 3+L 13 3)%10+
      (A 13 3+H 13 4)%10 :=
    hodd 13 (Or.inr (Or.inr rfl)) 3 (by omega)
  rw [h9] at odd9
  rw [h11] at odd11
  rw [h13] at odd13
  have bound93 := hL 9 3
  have bound113 := hL 11 3
  have bound133 := hL 13 3
  have last9 :
      (A 9 3=2 ∧ L 9 3=0 ∧ A 10 3=4) ∨
      (A 9 3=6 ∧ L 9 3=1 ∧ A 10 3=13) := by
    clear hA hL hlow hhigh h8 h9 h10 h11 h12 h13
    clear hodd heven hd8 exit11 exit13 term10 term12 term14 lo103 lo123
    clear lo143 fiber10 fiber12 fiber14 d12 d14 lo113 lo133 odd11 odd13
    clear bound113 bound133
    omega
  have last11 : A 11 3=0 ∨ A 11 3=5 := by
    clear hA hL hlow hhigh h8 h9 h10 h11 h12 h13
    clear hodd heven hd8 exit9 exit13 term10 term12 term14 lo103 lo123
    clear lo143 fiber10 fiber12 fiber14 d10 d14 lo93 lo133 odd9 odd13
    clear bound93 bound133 last9
    omega
  have last13 : A 13 3=0 ∨ A 13 3=5 := by
    clear hA hL hlow hhigh h8 h9 h10 h11 h12 h13
    clear hodd heven hd8 exit9 exit11 term10 term12 term14 lo103 lo123
    clear lo143 fiber10 fiber12 fiber14 d10 d12 lo93 lo113 odd9 odd11
    clear bound93 bound113 last9 last11
    omega

  have hi103 : H 10 3=(A 10 3+1)/10 := by
    simpa only [h10] using hhigh 10 3 (by omega)
  have ev103 : A 11 3=(A 10 3+L 10 3)%10+
      (A 10 2+H 10 3)%10 :=
    heven 10 (Or.inr (Or.inl rfl)) 3 (by omega) (by omega)
  have bound103 := hL 10 3
  have d11 : A 11 3=5 := by
    clear hA hL hlow hhigh h8 h9 h10 h11 h12 h13
    clear hodd heven hd8 exit9 exit11 exit13 term10 term12 term14 lo103
    clear lo123 lo143 fiber10 fiber12 fiber14 d12 d14 lo93 lo113 lo133
    clear odd9 odd11 odd13 bound93 bound113 bound133 last9 last13 hi103
    omega
  have exact12 : A 12 3=10 ∧ L 11 3=0 := by
    clear hA hL hlow hhigh h8 h9 h10 h11 h12 h13
    clear hodd heven hd8 exit9 exit11 exit13 term10 term12 term14 lo103
    clear lo123 lo143 fiber10 fiber12 fiber14 d10 d14 lo93 lo113 lo133
    clear odd9 odd13 bound93 bound133 last9 last11 last13 hi103 ev103 bound103
    omega
  have hi123 : H 12 3=1 := by
    clear hA hL hlow h8 h9 h10 h11 h13 hodd heven
    clear hd8 exit9 exit11 exit13 term10 term12 term14 lo103 lo123 lo143
    clear fiber10 fiber12 fiber14 d10 d12 d14 lo93 lo113 lo133 odd9
    clear odd11 odd13 bound93 bound113 bound133 last9 last11 last13 hi103 ev103
    clear bound103 d11
    have hh : H 12 3=(A 12 3+H 12 4)/10 := hhigh 12 3 (by omega)
    omega
  have ev123 : A 13 3=(A 12 3+L 12 3)%10+
      (A 12 2+H 12 3)%10 :=
    heven 12 (Or.inr (Or.inr rfl)) 3 (by omega) (by omega)
  have bound123 := hL 12 3
  have lo122 : L 12 3=(A 12 2+L 12 2)/10 := hlow 12 2 (by omega)
  have q12 : A 12 2=4 ∨ A 12 2=9 ∨ A 12 2=13 := by
    clear hlow hhigh h8 h9 h10 h11 h12 h13 hodd heven
    clear hd8 exit9 exit11 exit13 term10 term12 term14 lo103 lo123 lo143
    clear fiber10 fiber12 fiber14 d10 d12 d14 lo93 lo113 lo133 odd9
    clear odd11 odd13 bound93 bound113 bound133 last9 last11 hi103 ev103 bound103
    clear d11
    rcases last13 with hz | hf
    · have he : 0=(A 12 2+L 12 2)/10+(A 12 2+1)%10 := by omega
      have ff := terminal_fiber 0 1 (A 12 2) (L 12 2)
        (by omega) (hA 12 2) (hL 12 2) he
      have hs : A 12 2=0 ∨ A 12 2=9 := by simpa [terminalBase] using ff.2
      have hb := hL 12 2
      omega
    · have he : 5=(A 12 2+L 12 2)/10+(A 12 2+1)%10 := by omega
      have ff := terminal_fiber 5 1 (A 12 2) (L 12 2)
        (by omega) (hA 12 2) (hL 12 2) he
      have hs : A 12 2=4 ∨ A 12 2=13 := by simpa [terminalBase] using ff.2
      omega
  have hi113 : H 11 3=0 := by
    clear hA hL hlow h8 h9 h10 h12 h13 hodd heven
    clear hd8 exit9 exit11 exit13 term10 term12 term14 lo103 lo123 lo143
    clear fiber10 fiber12 fiber14 d10 d12 d14 lo93 lo113 lo133 odd9
    clear odd11 odd13 bound93 bound113 bound133 last9 last11 last13 hi103 ev103
    clear bound103 exact12 hi123 ev123 bound123 lo122 q12
    have hh : H 11 3=(A 11 3+H 11 4)/10 := hhigh 11 3 (by omega)
    omega
  have lo112 : L 11 3=(A 11 2+L 11 2)/10 := hlow 11 2 (by omega)
  have od112 : A 12 2=(A 11 2+L 11 2)%10+(A 11 2+H 11 3)%10 :=
    hodd 11 (Or.inr (Or.inl rfl)) 2 (by omega)
  have bound112 := hL 11 2
  have q11 : A 11 2=2 ∨ A 11 2=4 ∨ A 11 2=6 := by
    clear hA hL hlow hhigh h8 h9 h10 h11 h12 h13
    clear hodd heven hd8 exit9 exit11 exit13 term10 term12 term14 lo103
    clear lo123 lo143 fiber10 fiber12 fiber14 d10 d12 d14 lo93 lo113
    clear lo133 odd9 odd11 odd13 bound93 bound113 bound133 last9 last11 last13
    clear hi103 ev103 bound103 d11 hi123 ev123 bound123 lo122
    omega

  have lo102 : L 10 3=(A 10 2+L 10 2)/10 := hlow 10 2 (by omega)
  have q10 : A 10 2=1 ∨ A 10 2=10 := by
    clear hlow hhigh h8 h9 h10 h11 h12 h13 hodd heven
    clear hd8 exit9 exit11 exit13 term10 term12 term14 lo103 lo123 lo143
    clear fiber10 fiber12 fiber14 d12 d14 lo93 lo113 lo133 odd9 odd11
    clear odd13 bound93 bound113 bound133 last9 last11 last13 exact12 hi123 ev123
    clear bound123 lo122 q12 hi113 lo112 od112 bound112 q11
    rcases d10 with hd | hd
    · have he : 1=(A 10 2+L 10 2)/10+(A 10 2+0)%10 := by omega
      have ff := terminal_fiber 1 0 (A 10 2) (L 10 2)
        (by omega) (hA 10 2) (hL 10 2) he
      simpa [terminalBase] using ff.2
    · have he : 2=(A 10 2+L 10 2)/10+(A 10 2+1)%10 := by omega
      have ff := terminal_fiber 2 1 (A 10 2) (L 10 2)
        (by omega) (hA 10 2) (hL 10 2) he
      simpa [terminalBase] using ff.2
  have hi93 : H 9 3=0 := by
    clear hA hL hlow h8 h10 h11 h12 h13 hodd heven
    clear hd8 exit9 exit11 exit13 term10 term12 term14 lo103 lo123 lo143
    clear fiber10 fiber12 fiber14 d10 d12 d14 lo93 lo113 lo133 odd9
    clear odd11 odd13 bound93 bound113 bound133 last11 last13 hi103 ev103 bound103
    clear d11 exact12 hi123 ev123 bound123 lo122 q12 hi113 lo112 od112
    clear bound112 q11 lo102 q10
    have hh : H 9 3=(A 9 3+H 9 4)/10 := hhigh 9 3 (by omega)
    omega
  have lo92 : L 9 3=(A 9 2+L 9 2)/10 := hlow 9 2 (by omega)
  have od92 : A 10 2=(A 9 2+L 9 2)%10+(A 9 2+H 9 3)%10 :=
    hodd 9 (Or.inl rfl) 2 (by omega)
  have bound92 := hL 9 2
  have traces :
      (A 9 3=2 ∧ A 10 3=4 ∧
        ((A 9 2=0 ∧ L 9 2=1 ∧ A 10 2=1) ∨
         (A 9 2=5 ∧ L 9 2=0 ∧ A 10 2=10))) ∨
      (A 9 3=6 ∧ A 10 3=13 ∧
        ((A 9 2=10 ∧ L 9 2=1 ∧ A 10 2=1) ∨
         (A 9 2=15 ∧ L 9 2=0 ∧ A 10 2=10))) := by
    clear hA hL hlow hhigh h8 h9 h10 h11 h12 h13
    clear hodd heven hd8 exit9 exit11 exit13 term10 term12 term14 lo103
    clear lo123 lo143 fiber10 fiber12 fiber14 d10 d12 d14 lo93 lo113
    clear lo133 odd9 odd11 odd13 bound93 bound113 bound133 last11 last13 hi103
    clear ev103 bound103 d11 exact12 hi123 ev123 bound123 lo122 q12 hi113
    clear lo112 od112 bound112 q11 lo102
    rcases last9 with htwo | hsix
    · left
      omega
    · right
      omega

  have hi83 : H 8 3=1 := by
    clear hA hL hlow h9 h10 h11 h12 h13 hodd heven
    clear exit9 exit11 exit13 term10 term12 term14 lo103 lo123 lo143 fiber10
    clear fiber12 fiber14 d10 d12 d14 lo93 lo113 lo133 odd9 odd11
    clear odd13 bound93 bound113 bound133 last9 last11 last13 hi103 ev103 bound103
    clear d11 exact12 hi123 ev123 bound123 lo122 q12 hi113 lo112 od112
    clear bound112 q11 lo102 q10 hi93 lo92 od92 bound92 traces
    have hh : H 8 3=(A 8 3+H 8 4)/10 := hhigh 8 3 (by omega)
    omega
  have lo82 : L 8 3=(A 8 2+L 8 2)/10 := hlow 8 2 (by omega)
  have hi82 : H 8 2=(A 8 2+1)/10 := by
    simpa only [hi83] using hhigh 8 2 (by omega)
  have ev83 : A 9 3=(A 8 3+L 8 3)%10+(A 8 2+H 8 3)%10 :=
    heven 8 (Or.inl rfl) 3 (by omega) (by omega)
  have bound83 := hL 8 3
  have c8 : (A 9 3=2 ∧ (A 8 2=1 ∨ A 8 2=10)) ∨
      (A 9 3=6 ∧ (A 8 2=5 ∨ A 8 2=14)) := by
    clear hlow hhigh h8 h9 h10 h11 h12 h13 hodd heven
    clear exit9 exit11 exit13 term10 term12 term14 lo103 lo123 lo143 fiber10
    clear fiber12 fiber14 d10 d12 d14 lo93 lo113 lo133 odd9 odd11
    clear odd13 bound93 bound113 bound133 last11 last13 hi103 ev103 bound103 d11
    clear exact12 hi123 ev123 bound123 lo122 q12 hi113 lo112 od112 bound112
    clear q11 lo102 q10 hi93 lo92 od92 bound92 traces hi82
    rcases last9 with ht | hs
    · left
      have he : 2=(A 8 2+L 8 2)/10+(A 8 2+1)%10 := by omega
      have ff := terminal_fiber 2 1 (A 8 2) (L 8 2)
        (by omega) (hA 8 2) (hL 8 2) he
      have hh : A 8 2=1 ∨ A 8 2=10 := by simpa [terminalBase] using ff.2
      exact ⟨ht.1,hh⟩
    · right
      have he : 6=(A 8 2+L 8 2)/10+(A 8 2+1)%10 := by omega
      have ff := terminal_fiber 6 1 (A 8 2) (L 8 2)
        (by omega) (hA 8 2) (hL 8 2) he
      have hh : A 8 2=5 ∨ A 8 2=14 := by simpa [terminalBase] using ff.2
      exact ⟨hs.1,hh⟩
  have lo81 : L 8 2=(A 8 1+L 8 1)/10 := hlow 8 1 (by omega)
  have ev82 : A 9 2=(A 8 2+L 8 2)%10+(A 8 1+H 8 2)%10 :=
    heven 8 (Or.inl rfl) 2 (by omega) (by omega)
  have bound81 := hL 8 1
  have bound82 := hL 8 2
  have boundA81 := hA 8 1
  have pairs :
      ((A 8 2=1 ∨ A 8 2=10) ∧ (A 8 1=4 ∨ A 8 1=13)) ∨
      (A 8 1=9 ∧ (A 8 2=5 ∨ A 8 2=10)) ∨
      ((A 8 1=5 ∨ A 8 1=14) ∧ (A 8 2=5 ∨ A 8 2=14)) := by
    clear hlow hhigh h8 h9 h10 h11 h12 h13 hodd heven
    clear hd8 exit9 exit11 exit13 term10 term12 term14 lo103 lo123 lo143
    clear fiber10 fiber12 fiber14 d10 d12 d14 lo93 lo113 lo133 odd9
    clear odd11 odd13 bound93 bound113 bound133 last9 last11 last13 hi103 ev103
    clear bound103 d11 exact12 hi123 ev123 bound123 lo122 q12 hi113 lo112
    clear od112 bound112 q11 lo102 q10 hi93 lo92 od92 bound92 hi83
    clear lo82 ev83 bound83
    rcases c8 with ⟨hd,hc | hc⟩ | ⟨hd,hc | hc⟩
    · have hh : H 8 2=0 := by omega
      have ht : A 9 2=5 := by omega
      have he : 4=(A 8 1+L 8 1)/10+(A 8 1+0)%10 := by omega
      have ff := terminal_fiber 4 0 (A 8 1) (L 8 1)
        (by omega) (hA 8 1) (hL 8 1) he
      have hb : A 8 1=4 ∨ A 8 1=13 := by
        simpa [terminalBase] using ff.2
      exact Or.inl ⟨Or.inl hc,hb⟩
    · have hh : H 8 2=1 := by omega
      have ht : A 9 2=0 ∨ A 9 2=5 := by omega
      rcases ht with ht | ht
      · have he : 0=(A 8 1+L 8 1)/10+(A 8 1+1)%10 := by omega
        have ff := terminal_fiber 0 1 (A 8 1) (L 8 1)
          (by omega) (hA 8 1) (hL 8 1) he
        have hs : A 8 1=0 ∨ A 8 1=9 := by
          simpa [terminalBase] using ff.2
        have hb : A 8 1=9 := by omega
        exact Or.inr (Or.inl ⟨hb,Or.inr hc⟩)
      · have he : 5=(A 8 1+L 8 1)/10+(A 8 1+1)%10 := by omega
        have ff := terminal_fiber 5 1 (A 8 1) (L 8 1)
          (by omega) (hA 8 1) (hL 8 1) he
        have hb : A 8 1=4 ∨ A 8 1=13 := by
          simpa [terminalBase] using ff.2
        exact Or.inl ⟨Or.inr hc,hb⟩
    · have hh : H 8 2=0 := by omega
      have ht : A 9 2=10 ∨ A 9 2=15 := by omega
      rcases ht with ht | ht
      · have he : 5=(A 8 1+L 8 1)/10+(A 8 1+0)%10 := by omega
        have ff := terminal_fiber 5 0 (A 8 1) (L 8 1)
          (by omega) (hA 8 1) (hL 8 1) he
        have hb : A 8 1=5 ∨ A 8 1=14 := by
          simpa [terminalBase] using ff.2
        exact Or.inr (Or.inr ⟨hb,Or.inl hc⟩)
      · have mod82 : (A 8 2+L 8 2)%10=5+L 8 2 := by
          have bits82 : L 8 2=0 ∨ L 8 2=1 := by omega
          rcases bits82 with bit82 | bit82 <;> simp [hc,bit82]
        have edge92 : 15=5+L 8 2+A 8 1%10 := by
          simpa only [ht,mod82,hh,Nat.add_zero] using ev82
        have rem81 : A 8 1%10<10 := Nat.mod_lt _ (by decide)
        have hb : A 8 1=9 := by omega
        exact Or.inr (Or.inl ⟨hb,Or.inl hc⟩)
    · have hh : H 8 2=1 := by omega
      have mod82 : (A 8 2+L 8 2)%10=4+L 8 2 := by
        have bits82 : L 8 2=0 ∨ L 8 2=1 := by omega
        rcases bits82 with bit82 | bit82 <;> simp [hc,bit82]
      have edge92 : A 9 2=4+L 8 2+(A 8 1+1)%10 := by
        simpa only [mod82,hh] using ev82
      have rem81 : (A 8 1+1)%10<10 := Nat.mod_lt _ (by decide)
      have ht : A 9 2=10 := by omega
      have he : 6=(A 8 1+L 8 1)/10+(A 8 1+1)%10 := by omega
      have ff := terminal_fiber 6 1 (A 8 1) (L 8 1)
        (by omega) (hA 8 1) (hL 8 1) he
      have hb : A 8 1=5 ∨ A 8 1=14 := by
        simpa [terminalBase] using ff.2
      exact Or.inr (Or.inr ⟨hb,Or.inr hc⟩)

  have lo80 : L 8 1=(A 8 0+L 8 0)/10 := hlow 8 0 (by omega)
  have hi81 : H 8 1=(A 8 1+H 8 2)/10 := hhigh 8 1 (by omega)
  have ev81 : A 9 1=(A 8 1+L 8 1)%10+(A 8 0+H 8 1)%10 :=
    heven 8 (Or.inl rfl) 1 (by omega) (by omega)
  have lo91 : L 9 2=(A 9 1+L 9 1)/10 := hlow 9 1 (by omega)
  have hi92 : H 9 2=(A 9 2+H 9 3)/10 := hhigh 9 2 (by omega)
  have od91 : A 10 1=(A 9 1+L 9 1)%10+(A 9 1+H 9 2)%10 :=
    hodd 9 (Or.inl rfl) 1 (by omega)
  have lo101 : L 10 2=(A 10 1+L 10 1)/10 := hlow 10 1 (by omega)
  have hi102 : H 10 2=(A 10 2+H 10 3)/10 := hhigh 10 2 (by omega)
  have ev102 : A 11 2=(A 10 2+L 10 2)%10+(A 10 1+H 10 2)%10 :=
    heven 10 (Or.inr (Or.inl rfl)) 2 (by omega) (by omega)
  have bound80 := hL 8 0
  have bound91 := hL 9 1
  have bound101 := hL 10 1
  have bound102 := hL 10 2
  have equal_pair : A 8 0=A 8 1 → A 8 1=5 ∨ A 8 1=14 := by
    clear hA hL hlow hhigh h8 h9 h10 h11 h12 h13
    clear hodd heven hd8 exit9 exit11 exit13 term10 term12 term14 lo103
    clear lo123 lo143 fiber10 fiber12 fiber14 d10 d12 d14 lo93 lo113
    clear lo133 odd9 odd11 odd13 bound93 bound113 bound133 last9 last11 last13
    clear ev103 bound103 d11 exact12 hi123 ev123 bound123 lo122 q12 hi113
    clear lo112 od112 bound112 lo102 q10 lo92 od92 bound92 hi83 lo82
    clear ev83 bound83 boundA81
    intro heq
    rcases pairs with ⟨hc,hb⟩ | ⟨hb,hc⟩ | ⟨hb,hc⟩
    · have b9 : A 9 1=8 := by
        rcases hc with hc | hc <;> rcases hb with hb | hb <;> omega
      have tail9 : A 9 2=5 ∧ A 10 2=10 ∧ A 10 3=4 := by
        rcases hc with hc | hc <;> omega
      have hr9 : H 9 2=0 := by omega
      have b10 : A 10 1=16+L 9 1 := by omega
      have hl10 : L 10 2=1 := by omega
      have hr10 : H 10 3=0 ∧ H 10 2=1 := by omega
      have hlarge : 8≤A 11 2 := by omega
      omega
    · rcases hc with hc | hc
      · have tail9 : A 9 2=15 ∧ L 9 2=0 ∧
            A 10 2=10 ∧ A 10 3=13 := by omega
        have b9 : A 9 1=9 := by omega
        have hl9 : L 9 1=0 := by omega
        have hr9 : H 9 2=1 := by omega
        have b10 : A 10 1=9 := by omega
        have hr10 : H 10 3=1 ∧ H 10 2=1 := by omega
        have hsmall : A 11 2≤1 := by omega
        omega
      · have tail9 : A 9 2=0 ∧ L 9 2=1 ∧
            A 10 2=1 ∧ A 10 3=4 := by omega
        have b9 : A 9 1=9 := by omega
        have hl9 : L 9 1=1 := by omega
        have hr9 : H 9 2=0 := by omega
        have b10 : A 10 1=9 := by omega
        have hr10 : H 10 3=0 ∧ H 10 2=0 := by omega
        have hlarge : 10≤A 11 2 := by omega
        omega
    · exact hb

  clear hA hL hlow hhigh h8 h9 h10 h11 h12 h13
  clear hodd heven hd8 exit9 exit11 exit13 term10 term12 term14 lo103
  clear lo123 lo143 fiber10 fiber12 fiber14 d10 d12 d14 lo93 lo113
  clear lo133 odd9 odd11 odd13 bound93 bound113 bound133 last9 last11 last13
  clear hi103 ev103 bound103 d11 exact12 hi123 ev123 bound123 lo122 q12
  clear hi113 lo112 od112 bound112 q11 lo102 q10 hi93 lo92 od92
  clear bound92 traces hi83 lo82 hi82 ev83 bound83 c8 lo81 ev82
  clear bound81 bound82 boundA81 lo80 hi81 ev81 lo91 hi92 od91 lo101
  clear hi102 ev102 bound80 bound91 bound101 bound102
  rcases pairs with ⟨hc,hb⟩ | ⟨hb,hc⟩ | ⟨hb,hc⟩
  · exact Or.inl ⟨hc,hb,fun heq => by
      have hh := equal_pair heq
      omega⟩
  · exact Or.inr (Or.inl ⟨hb,hc,fun heq => by
      have hh := equal_pair heq
      omega⟩)
  · exact Or.inr (Or.inr ⟨hb,hc⟩)

/-- A cap coefficient indexed by positive distance from its right end.
The returning-width theorem identifies this index in every actual row. -/
def capCell (k : Nat) (R : Nat → List Nat) (u d : Nat) : Nat :=
  (periodicRow (304*k) R u).getD ((R 0).length-d) 0

/-- Necessary phase-eight alternatives for the last four actual cap
coefficients. The first two branches expressly prohibit equality of
the fourth-last and third-last coefficients. The third branch leaves
that equality undecided. No clock observation is a premise. -/
theorem returning_phase_eight_suffix_alternatives
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 4≤(R 0).length) :
    capCell k R 8 1=10 ∧
      (((capCell k R 8 2=1 ∨ capCell k R 8 2=10) ∧
          (capCell k R 8 3=4 ∨ capCell k R 8 3=13) ∧
          capCell k R 8 4≠capCell k R 8 3) ∨
        (capCell k R 8 3=9 ∧
          (capCell k R 8 2=5 ∨ capCell k R 8 2=10) ∧
          capCell k R 8 4≠capCell k R 8 3) ∨
        ((capCell k R 8 3=5 ∨ capCell k R 8 3=14) ∧
          (capCell k R 8 2=5 ∨ capCell k R 8 2=14))) := by
  let Q := fun u => fullRow k R u
  let j := 4+(R 0).length
  let A := fun u i => cell (Q u) (j+i)
  let L := fun u i => lowAt (Q u) (rightFrameAt u).lowIn (j+i)
  let H := fun u i => highAt (Q u) (rightFrameAt u).highIn (j+i)
  have hedge (u : Nat) : Accept (rightFrameAt u) (Q u) (Q (u+1)) :=
    existingPhaseEightEdge k R hk h u
  have hlen (u : Nat) : (Q u).length=j+4 := by
    have hb := (existingPhaseEightPorts u).1
    have hr := existingPhaseEightWidth k R hk h u
    simp only [Q,fullRow,List.length_append,hb,hr,j] <;> omega
  have hcrop (u : Nat) (hu : 8≤u ∧ u≤14) :
      (rightFrameAt u).targetLeft.length=0 := by
    have hc : u=8 ∨ u=9 ∨ u=10 ∨ u=11 ∨ u=12 ∨ u=13 ∨ u=14 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hA (u i : Nat) : A u i≤18 :=
    existingPhaseEightCellBound (Q u) (hedge u).1 (j+i)
  have hL (u i : Nat) : L u i≤1 :=
    existingPhaseEightLowBound (Q u) (hedge u).1 (rightFrameAt u).lowIn
      (j+i) (low_in_le u)
  have hlow (u i : Nat) (hi : i≤3) :
      L u (i+1)=(A u i+L u i)/10 := by
    have hh := existingPhaseEightLowSucc (Q u) (rightFrameAt u).lowIn (j+i)
      (by rw [hlen]; omega)
    simpa only [A,L,Nat.add_assoc] using hh
  have hhigh (u i : Nat) (hi : i≤3) :
      H u i=(A u i+H u (i+1))/10 := by
    have hh := existingPhaseEightHighSucc (Q u) (rightFrameAt u).highIn (j+i)
      (by rw [hlen]; omega)
    simpa only [A,H,Nat.add_assoc] using hh
  have hhighEnd (u : Nat) : H u 4=(rightFrameAt u).highIn := by
    change exitCarry ((Q u).drop (j+4)).reverse (rightFrameAt u).highIn=_
    rw [←hlen u,List.drop_length]
    rfl
  have hlowEnd (u : Nat) : L u 4=exitCarry (Q u) (rightFrameAt u).lowIn := by
    change exitCarry ((Q u).take (j+4)) (rightFrameAt u).lowIn=_
    rw [←hlen u,List.take_length]
  have hlast (u : Nat) : (Q u).reverse.headD 0=A u 3 :=
    reverse_head_at_last (Q u) (j+3) (by rw [hlen] <;> omega)
  have hodd (u : Nat) (hu : u=9 ∨ u=11 ∨ u=13)
      (i : Nat) (hi : i≤3) :
      A (u+1) i=(A u i+L u i)%10+(A u i+H u (i+1))%10 := by
    have hb : 8≤u ∧ u≤14 := by rcases hu with rfl | rfl | rfl <;> omega
    have hp : ¬u%2=0 := by rcases hu with rfl | rfl | rfl <;> omega
    have hs := right_cap_interior_step u (j+i) (Q u) (Q (u+1))
      (hedge u) (by dsimp [j]; omega) (by rw [hlen]; omega)
      (by rw [hcrop u hb]; omega) (by rw [hcrop u hb,Nat.sub_zero,hlen]; omega)
    simpa only [A,L,H,cell,hcrop u hb,Nat.sub_zero,hp,ite_false,Nat.add_assoc] using hs
  have heven (u : Nat) (hu : u=8 ∨ u=10 ∨ u=12)
      (i : Nat) (hi : 1≤i) (hi3 : i≤3) :
      A (u+1) i=(A u i+L u i)%10+(A u (i-1)+H u i)%10 := by
    have hb : 8≤u ∧ u≤14 := by rcases hu with rfl | rfl | rfl <;> omega
    have hp : u%2=0 := by rcases hu with rfl | rfl | rfl <;> omega
    have hj : j+i-1=j+(i-1) := by omega
    have hs := right_cap_interior_step u (j+i) (Q u) (Q (u+1))
      (hedge u) (by dsimp [j]; omega) (by rw [hlen]; omega)
      (by rw [hcrop u hb]; omega) (by rw [hcrop u hb,Nat.sub_zero,hlen]; omega)
    simpa only [A,L,H,cell,hcrop u hb,Nat.sub_zero,hp,ite_true,hj] using hs
  have oddExit (u : Nat) (hu : u=9 ∨ u=11 ∨ u=13) : L u 4=0 := by
    rw [hlowEnd]
    rcases hu with rfl | rfl | rfl
    · exact odd_terminal_exit_zero (rightFrameAt 9) (Q 9) (Q 10) 5
        (low_in_le 9) (hedge 9) (by rw [hlen,hlen])
        ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact odd_terminal_exit_zero (rightFrameAt 11) (Q 11) (Q 12) 5
        (low_in_le 11) (hedge 11) (by rw [hlen,hlen])
        ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact odd_terminal_exit_zero (rightFrameAt 13) (Q 13) (Q 14) 2
        (low_in_le 13) (hedge 13) (by rw [hlen,hlen])
        ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

  have rawLast8 : A 8 3=10+exitCarry (Q 7) (rightFrameAt 7).lowIn := by
    have he : exitCarry (Q 7) (rightFrameAt 7).lowIn≤1 :=
      exit_bound (Q 7) (rightFrameAt 7).lowIn (low_in_le 7) (hedge 7).1
    have fl0 : (rightFrameAt 7).lowHead0=[5] := rfl
    have fl1 : (rightFrameAt 7).lowHead1=[6] := rfl
    have fh0 : (rightFrameAt 7).highLeft0=[] := rfl
    have fh1 : (rightFrameAt 7).highLeft1=[] := rfl
    have fr0 : (rightFrameAt 7).highRight0=[5] := rfl
    have fr1 : (rightFrameAt 7).highRight1=[5] := rfl
    have hpad : (if exitCarry (Q 7) (rightFrameAt 7).lowIn=0
        then (rightFrameAt 7).lowHead0 else (rightFrameAt 7).lowHead1)=
        [5+exitCarry (Q 7) (rightFrameAt 7).lowIn] := by
      have hb : exitCarry (Q 7) (rightFrameAt 7).lowIn=0 ∨
          exitCarry (Q 7) (rightFrameAt 7).lowIn=1 := by omega
      rcases hb with hb | hb
      · simpa only [hb,ite_true,Nat.add_zero] using fl0
      · simpa only [hb,Nat.one_ne_zero,ite_false] using fl1
    have hhi : (rightFrameAt 7).highIn=0 := rfl
    have hwin : frameWindow (rightFrameAt 7) (Q 7)=
        window (Q 7) (rightFrameAt 7).lowIn 0
          [5+exitCarry (Q 7) (rightFrameAt 7).lowIn] [] [5] := by
      simp only [frameWindow,hpad,fh0,fh1,fr0,fr1,ite_self,hhi]
    have hraw : (frameWindow (rightFrameAt 7) (Q 7)).getD (Q 7).length 0=
        10+exitCarry (Q 7) (rightFrameAt 7).lowIn := by
      rw [hwin]
      have hh := odd_raw_terminal_cell (Q 7) (rightFrameAt 7).lowIn 0
        (5+exitCarry (Q 7) (rightFrameAt 7).lowIn) 5
      omega
    have hout := (hedge 7).2.2.1
    change frameWindow (rightFrameAt 7) (Q 7)=
      (rightFrameAt 7).targetLeft++Q 8++[] at hout
    have hc : (rightFrameAt 7).targetLeft.length=1 := rfl
    have hj : (rightFrameAt 7).targetLeft.length+(j+3)=(Q 7).length := by
      rw [hc,hlen]
      omega
    have hm := existingPhaseEightMiddleGet (rightFrameAt 7).targetLeft (Q 8) []
      (j+3) (by rw [hlen]; omega)
    rw [hj] at hm
    have hh := congrArg (fun W : List Nat => W.getD (Q 7).length 0) hout
    have ht : (frameWindow (rightFrameAt 7) (Q 7)).getD (Q 7).length 0=A 8 3 :=
      hh.trans hm
    exact ht.symm.trans hraw
  have term8 : 1=L 8 4+A 8 3%10 := by
    have ht := even_edge_last_output 8 (periodicRow (304*k) R 8) (Q 9)
      (by rw [existingPhaseEightWidth k R hk h 8]; omega) (hedge 8)
      (by rfl) (by rfl) (by change (Q 8).length=(Q 9).length; rw [hlen,hlen])
    change 5=4+exitCarry (Q 8) (rightFrameAt 8).lowIn+
      ((Q 8).reverse.headD 0+0)%10 at ht
    simp only [Nat.add_zero,←hlowEnd 8,hlast 8] at ht
    omega
  have hd8 : A 8 3=10 := by
    have hb7 := hL 7 4
    have hb8 := hL 8 3
    have he7 := hlowEnd 7
    have he8 : L 8 4=(A 8 3+L 8 3)/10 := hlow 8 3 (by omega)
    omega

  have term10 : 5=L 10 4+(A 10 3+1)%10 := by
    have ht := even_edge_last_output 10 (periodicRow (304*k) R 10) (Q 11)
      (by rw [existingPhaseEightWidth k R hk h 10]; omega) (hedge 10)
      (by rfl) (by rfl) (by change (Q 10).length=(Q 11).length; rw [hlen,hlen])
    change 5=0+exitCarry (Q 10) (rightFrameAt 10).lowIn+
      ((Q 10).reverse.headD 0+1)%10 at ht
    simpa only [Nat.zero_add,←hlowEnd 10,hlast 10] using ht
  have term12 : 2=L 12 4+(A 12 3+1)%10 := by
    have ht := even_edge_last_output 12 (periodicRow (304*k) R 12) (Q 13)
      (by rw [existingPhaseEightWidth k R hk h 12]; omega) (hedge 12)
      (by rfl) (by rfl) (by change (Q 12).length=(Q 13).length; rw [hlen,hlen])
    change 2=0+exitCarry (Q 12) (rightFrameAt 12).lowIn+
      ((Q 12).reverse.headD 0+1)%10 at ht
    simpa only [Nat.zero_add,←hlowEnd 12,hlast 12] using ht
  have term14 : 1=L 14 4+A 14 3%10 := by
    have ht := even_edge_last_output 14 (periodicRow (304*k) R 14) (Q 15)
      (by rw [existingPhaseEightWidth k R hk h 14]; omega) (hedge 14)
      (by rfl) (by rfl) (by change (Q 14).length=(Q 15).length; rw [hlen,hlen])
    change 5=4+exitCarry (Q 14) (rightFrameAt 14).lowIn+
      ((Q 14).reverse.headD 0+0)%10 at ht
    simp only [Nat.add_zero,←hlowEnd 14,hlast 14] at ht
    omega
  have hs := phase_eight_scalar_cases A L H hA hL hlow hhigh
    (by rw [hhighEnd] <;> rfl) (by rw [hhighEnd] <;> rfl)
    (by rw [hhighEnd] <;> rfl) (by rw [hhighEnd] <;> rfl)
    (by rw [hhighEnd] <;> rfl) (by rw [hhighEnd] <;> rfl)
    hodd heven hd8
    (oddExit 9 (Or.inl rfl)) (oddExit 11 (Or.inr (Or.inl rfl)))
    (oddExit 13 (Or.inr (Or.inr rfl))) term10 term12 term14
  have hcap (i : Nat) (hi : i≤3) : A 8 i=capCell k R 8 (4-i) := by
    have hb : (word 8).length=8 := (existingPhaseEightPorts 8).1
    have hj : j+i=(word 8).length+((R 0).length-(4-i)) := by
      dsimp [j]
      omega
    change (word 8++periodicRow (304*k) R 8).getD (j+i) 0=
      (periodicRow (304*k) R 8).getD ((R 0).length-(4-i)) 0
    rw [hj]
    exact existingPhaseEightAppendGet (word 8) (periodicRow (304*k) R 8)
      ((R 0).length-(4-i))
  have hc0 : A 8 0=capCell k R 8 4 := hcap 0 (by omega)
  have hc1 : A 8 1=capCell k R 8 3 := hcap 1 (by omega)
  have hc2 : A 8 2=capCell k R 8 2 := hcap 2 (by omega)
  have hc3 : A 8 3=capCell k R 8 1 := hcap 3 (by omega)
  rw [←hc0,←hc1,←hc2,←hc3]
  exact ⟨hd8,hs⟩

/-- If the exact adjacent phase-eight pair needed by the observation
bridge is equal, its last four values must be one of four explicit
tuples: [5,5,5,10], [5,5,14,10], [14,14,5,10], [14,14,14,10].
The theorem does not assert that any tuple occurs in a full return. -/
theorem returning_phase_eight_equal_pair_alternatives
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 4≤(R 0).length)
    (hpair : capCell k R 8 4=capCell k R 8 3) :
    capCell k R 8 1=10 ∧
      (capCell k R 8 4=5 ∨ capCell k R 8 4=14) ∧
      capCell k R 8 3=capCell k R 8 4 ∧
      (capCell k R 8 2=5 ∨ capCell k R 8 2=14) := by
  obtain ⟨hd,hs⟩ := returning_phase_eight_suffix_alternatives k R hk h hw
  rcases hs with hs | hs | hs
  · exact False.elim (hs.2.2 hpair)
  · exact False.elim (hs.2.2 hpair)
  · exact ⟨hd,by simpa only [hpair] using hs.1,hpair.symm,hs.2⟩


/-- Later actual terminals constrain the predecessor of an equal phase-eight
pair. This is a scalar implication, with all inlets and recurrences explicit. -/
private theorem equal_pair_predecessor_scalar
    (A L H : Nat → Nat → Nat) (z zlow : Nat)
    (hA : ∀ u i, A u i≤18) (hL : ∀ u i, L u i≤1)
    (hlow : ∀ u i, i≤3 → L u (i+1)=(A u i+L u i)/10)
    (hhigh : ∀ u i, i≤3 → H u i=(A u i+H u (i+1))/10)
    (h8 : H 8 4=0) (h9 : H 9 4=0)
    (h10 : H 10 4=1) (h11 : H 11 4=0)
    (h12 : H 12 4=1) (h13 : H 13 4=0)
    (h14 : H 14 4=0) (h16 : H 16 4=1) (h17 : H 17 4=0)
    (hodd : ∀ u, u=9 ∨ u=11 ∨ u=13 ∨ u=17 → ∀ i, i≤3 →
      A (u+1) i=(A u i+L u i)%10+(A u i+H u (i+1))%10)
    (heven : ∀ u, u=8 ∨ u=10 ∨ u=12 ∨ u=14 ∨ u=16 →
      ∀ i, 1≤i → i≤3 →
      A (u+1) i=(A u i+L u i)%10+(A u (i-1)+H u i)%10)
    (ha : A 8 0=A 8 1)
    (hb : A 8 1=5 ∨ A 8 1=14)
    (hc : A 8 2=5 ∨ A 8 2=14) (hd : A 8 3=10)
    (raw16 : A 16 3=10+L 15 4)
    (crop15 : A 16 2=(A 15 3+L 15 3)%10+A 15 3%10)
    (term14 : 1=L 14 4+A 14 3%10)
    (term16 : 2=L 16 4+(A 16 3+1)%10)
    (term18 : 1=L 18 4+A 18 3%10) (exit17 : L 17 4=0)
    (hz : z≤18) (hzlow : zlow≤1)
    (inlet8 : L 8 0=(z+zlow)/10)
    (edge80 : A 9 0=(A 8 0+L 8 0)%10+(z+H 8 0)%10) :
    z=1 ∨ z=10 := by
  have l80 := hL 8 0
  have l81 := hL 8 1
  have l82 := hL 8 2
  have l83 := hL 8 3
  have lo80 : L 8 1=(A 8 0+L 8 0)/10 := hlow 8 0 (by omega)
  have lo81 : L 8 2=(A 8 1+L 8 1)/10 := hlow 8 1 (by omega)
  have lo82 : L 8 3=(A 8 2+L 8 2)/10 := hlow 8 2 (by omega)
  have hi80 : H 8 0=(A 8 0+H 8 1)/10 := hhigh 8 0 (by omega)
  have hi81 : H 8 1=(A 8 1+H 8 2)/10 := hhigh 8 1 (by omega)
  have hi82 : H 8 2=(A 8 2+H 8 3)/10 := hhigh 8 2 (by omega)
  have hi83 : H 8 3=(A 8 3+H 8 4)/10 := hhigh 8 3 (by omega)
  have ev81 : A 9 1=(A 8 1+L 8 1)%10+
      (A 8 0+H 8 1)%10 :=
    heven 8 (Or.inl rfl) 1 (by omega) (by omega)
  have ev82 : A 9 2=(A 8 2+L 8 2)%10+
      (A 8 1+H 8 2)%10 :=
    heven 8 (Or.inl rfl) 2 (by omega) (by omega)
  have ev83 : A 9 3=(A 8 3+L 8 3)%10+
      (A 8 2+H 8 3)%10 :=
    heven 8 (Or.inl rfl) 3 (by omega) (by omega)
  have start9 : A 9 1=10 ∧ A 9 2=10 ∧ A 9 3=6 := by
    clear hA hL hlow hhigh h9 h10 h11 h12 h13 h14
    clear h16 h17 hodd heven raw16 crop15 term14 term16 term18 exit17
    clear hz hzlow inlet8 edge80 hi80
    rcases hb with hb | hb <;> rcases hc with hc | hc <;> omega

  have l90 := hL 9 0
  have l91 := hL 9 1
  have l92 := hL 9 2
  have l93 := hL 9 3
  have lo90 : L 9 1=(A 9 0+L 9 0)/10 := hlow 9 0 (by omega)
  have lo91 : L 9 2=(A 9 1+L 9 1)/10 := hlow 9 1 (by omega)
  have lo92 : L 9 3=(A 9 2+L 9 2)/10 := hlow 9 2 (by omega)
  have hi91 : H 9 1=(A 9 1+H 9 2)/10 := hhigh 9 1 (by omega)
  have hi92 : H 9 2=(A 9 2+H 9 3)/10 := hhigh 9 2 (by omega)
  have hi93 : H 9 3=(A 9 3+H 9 4)/10 := hhigh 9 3 (by omega)
  have od90 : A 10 0=(A 9 0+L 9 0)%10+
      (A 9 0+H 9 1)%10 :=
    hodd 9 (Or.inl rfl) 0 (by omega)
  have od91 : A 10 1=(A 9 1+L 9 1)%10+
      (A 9 1+H 9 2)%10 :=
    hodd 9 (Or.inl rfl) 1 (by omega)
  have od92 : A 10 2=(A 9 2+L 9 2)%10+
      (A 9 2+H 9 3)%10 :=
    hodd 9 (Or.inl rfl) 2 (by omega)
  have od93 : A 10 3=(A 9 3+L 9 3)%10+
      (A 9 3+H 9 4)%10 :=
    hodd 9 (Or.inl rfl) 3 (by omega)
  have row10 : A 10 1=1+L 9 1 ∧ A 10 2=1 ∧ A 10 3=13 := by
    clear hA hL hlow hhigh h8 h10 h11 h12 h13 h14
    clear h16 h17 hodd heven ha hb hc hd raw16 crop15
    clear term14 term16 term18 exit17 hz hzlow inlet8 edge80 l80 l81
    clear l82 l83 lo80 lo81 lo82 hi80 hi81 hi82 hi83 ev81
    clear ev82 ev83 l90 lo90 od90
    omega

  have l100 := hL 10 0
  have l101 := hL 10 1
  have l102 := hL 10 2
  have l103 := hL 10 3
  have lo100 : L 10 1=(A 10 0+L 10 0)/10 := hlow 10 0 (by omega)
  have lo101 : L 10 2=(A 10 1+L 10 1)/10 := hlow 10 1 (by omega)
  have lo102 : L 10 3=(A 10 2+L 10 2)/10 := hlow 10 2 (by omega)
  have hi101 : H 10 1=(A 10 1+H 10 2)/10 := hhigh 10 1 (by omega)
  have hi102 : H 10 2=(A 10 2+H 10 3)/10 := hhigh 10 2 (by omega)
  have hi103 : H 10 3=(A 10 3+H 10 4)/10 := hhigh 10 3 (by omega)
  have ev101 : A 11 1=(A 10 1+L 10 1)%10+
      (A 10 0+H 10 1)%10 :=
    heven 10 (Or.inr (Or.inl rfl)) 1 (by omega) (by omega)
  have ev102 : A 11 2=(A 10 2+L 10 2)%10+
      (A 10 1+H 10 2)%10 :=
    heven 10 (Or.inr (Or.inl rfl)) 2 (by omega) (by omega)
  have ev103 : A 11 3=(A 10 3+L 10 3)%10+
      (A 10 2+H 10 3)%10 :=
    heven 10 (Or.inr (Or.inl rfl)) 3 (by omega) (by omega)
  have row11 : A 11 2=2+L 9 1 ∧ A 11 3=5 := by
    clear hA hL hlow hhigh h8 h9 h11 h12 h13 h14
    clear h16 h17 hodd heven ha hb hc hd raw16 crop15
    clear term14 term16 term18 exit17 hz hzlow inlet8 edge80 l80 l81
    clear l82 l83 lo80 lo81 lo82 hi80 hi81 hi82 hi83 ev81
    clear ev82 ev83 start9 l90 l92 l93 lo90 lo91 lo92 hi91
    clear hi92 hi93 od90 od91 od92 od93 l100 lo100 hi101 ev101
    omega

  have l111 := hL 11 1
  have l112 := hL 11 2
  have l113 := hL 11 3
  have lo111 : L 11 2=(A 11 1+L 11 1)/10 := hlow 11 1 (by omega)
  have lo112 : L 11 3=(A 11 2+L 11 2)/10 := hlow 11 2 (by omega)
  have hi112 : H 11 2=(A 11 2+H 11 3)/10 := hhigh 11 2 (by omega)
  have hi113 : H 11 3=(A 11 3+H 11 4)/10 := hhigh 11 3 (by omega)
  have od111 : A 12 1=(A 11 1+L 11 1)%10+
      (A 11 1+H 11 2)%10 :=
    hodd 11 (Or.inr (Or.inl rfl)) 1 (by omega)
  have od112 : A 12 2=(A 11 2+L 11 2)%10+
      (A 11 2+H 11 3)%10 :=
    hodd 11 (Or.inr (Or.inl rfl)) 2 (by omega)
  have od113 : A 12 3=(A 11 3+L 11 3)%10+
      (A 11 3+H 11 4)%10 :=
    hodd 11 (Or.inr (Or.inl rfl)) 3 (by omega)
  have row12 : A 12 2=4+2*L 9 1+L 11 2 ∧ A 12 3=10 := by
    clear hA hL hlow hhigh h8 h9 h10 h12 h13 h14
    clear h16 h17 hodd heven ha hb hc hd raw16 crop15
    clear term14 term16 term18 exit17 hz hzlow inlet8 edge80 l80 l81
    clear l82 l83 lo80 lo81 lo82 hi80 hi81 hi82 hi83 ev81
    clear ev82 ev83 start9 l90 l92 l93 lo90 lo91 lo92 hi91
    clear hi92 hi93 od90 od91 od92 od93 row10 l100 l101 l102
    clear l103 lo100 lo101 lo102 hi101 hi102 hi103 ev101 ev102 ev103
    clear l111 lo111 od111
    omega

  have l121 := hL 12 1
  have l122 := hL 12 2
  have l123 := hL 12 3
  have lo121 : L 12 2=(A 12 1+L 12 1)/10 := hlow 12 1 (by omega)
  have lo122 : L 12 3=(A 12 2+L 12 2)/10 := hlow 12 2 (by omega)
  have hi122 : H 12 2=(A 12 2+H 12 3)/10 := hhigh 12 2 (by omega)
  have hi123 : H 12 3=(A 12 3+H 12 4)/10 := hhigh 12 3 (by omega)
  have ev122 : A 13 2=(A 12 2+L 12 2)%10+
      (A 12 1+H 12 2)%10 :=
    heven 12 (Or.inr (Or.inr (Or.inl rfl))) 2 (by omega) (by omega)
  have ev123 : A 13 3=(A 12 3+L 12 3)%10+
      (A 12 2+H 12 3)%10 :=
    heven 12 (Or.inr (Or.inr (Or.inl rfl))) 3 (by omega) (by omega)
  have d13 : A 13 3=5+2*L 9 1+L 11 2 := by
    clear hA hL hlow hhigh h8 h9 h10 h11 h13 h14
    clear h16 h17 hodd heven ha hb hc hd raw16 crop15
    clear term14 term16 term18 exit17 hz hzlow inlet8 edge80 l80 l81
    clear l82 l83 lo80 lo81 lo82 hi80 hi81 hi82 hi83 ev81
    clear ev82 ev83 start9 l90 l92 l93 lo90 lo91 lo92 hi91
    clear hi92 hi93 od90 od91 od92 od93 row10 l100 l101 l102
    clear l103 lo100 lo101 lo102 hi101 hi102 hi103 ev101 ev102 ev103
    clear row11 l111 l113 lo111 lo112 hi112 hi113 od111 od112 od113
    clear l121 lo121 hi122 ev122
    omega

  have l132 := hL 13 2
  have l133 := hL 13 3
  have lo132 : L 13 3=(A 13 2+L 13 2)/10 := hlow 13 2 (by omega)
  have hi133 : H 13 3=(A 13 3+H 13 4)/10 := hhigh 13 3 (by omega)
  have od132 : A 14 2=(A 13 2+L 13 2)%10+
      (A 13 2+H 13 3)%10 :=
    hodd 13 (Or.inr (Or.inr (Or.inl rfl))) 2 (by omega)
  have od133 : A 14 3=(A 13 3+L 13 3)%10+
      (A 13 3+H 13 4)%10 :=
    hodd 13 (Or.inr (Or.inr (Or.inl rfl))) 3 (by omega)
  have l142 := hL 14 2
  have l143 := hL 14 3
  have lo142 : L 14 3=(A 14 2+L 14 2)/10 := hlow 14 2 (by omega)
  have lo143 : L 14 4=(A 14 3+L 14 3)/10 := hlow 14 3 (by omega)
  have hi143 : H 14 3=(A 14 3+H 14 4)/10 := hhigh 14 3 (by omega)
  have ev143 : A 15 3=(A 14 3+L 14 3)%10+
      (A 14 2+H 14 3)%10 :=
    heven 14 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) 3 (by omega) (by omega)
  have d13bound : 5≤A 13 3 ∧ A 13 3≤8 := by
    clear hA hL hlow hhigh h8 h9 h10 h11 h12 h13
    clear h14 h16 h17 hodd heven ha hb hc hd raw16
    clear crop15 term14 term16 term18 exit17 hz hzlow inlet8 edge80 l80
    clear l81 l82 l83 lo80 lo81 lo82 hi80 hi81 hi82 hi83
    clear ev81 ev82 ev83 start9 l90 l92 l93 lo90 lo91 lo92
    clear hi91 hi92 hi93 od90 od91 od92 od93 row10 l100 l101
    clear l102 l103 lo100 lo101 lo102 hi101 hi102 hi103 ev101 ev102
    clear ev103 row11 l111 l113 lo111 lo112 hi112 hi113 od111 od112
    clear od113 row12 l121 l122 l123 lo121 lo122 hi122 hi123 ev122
    clear ev123 l132 l133 lo132 hi133 od132 od133 l142 l143 lo142
    clear lo143 hi143 ev143
    omega
  have d14shape : A 14 3=2*A 13 3+L 13 3 := by
    clear hA hL hlow hhigh h8 h9 h10 h11 h12 h14
    clear h16 h17 hodd heven ha hb hc hd raw16 crop15
    clear term14 term16 term18 exit17 hz hzlow inlet8 edge80 l80 l81
    clear l82 l83 lo80 lo81 lo82 hi80 hi81 hi82 hi83 ev81
    clear ev82 ev83 start9 l90 l91 l92 l93 lo90 lo91 lo92
    clear hi91 hi92 hi93 od90 od91 od92 od93 row10 l100 l101
    clear l102 l103 lo100 lo101 lo102 hi101 hi102 hi103 ev101 ev102
    clear ev103 row11 l111 l112 l113 lo111 lo112 hi112 hi113 od111
    clear od112 od113 row12 l121 l122 l123 lo121 lo122 hi122 hi123
    clear ev122 ev123 d13 l132 lo132 hi133 od132 l142 l143 lo142
    clear lo143 hi143 ev143
    omega
  have d14bound : 10≤A 14 3 ∧ A 14 3≤17 := by
    clear hA hL hlow hhigh h8 h9 h10 h11 h12 h13
    clear h14 h16 h17 hodd heven ha hb hc hd raw16
    clear crop15 term14 term16 term18 exit17 hz hzlow inlet8 edge80 l80
    clear l81 l82 l83 lo80 lo81 lo82 hi80 hi81 hi82 hi83
    clear ev81 ev82 ev83 start9 l90 l91 l92 l93 lo90 lo91
    clear lo92 hi91 hi92 hi93 od90 od91 od92 od93 row10 l100
    clear l101 l102 l103 lo100 lo101 lo102 hi101 hi102 hi103 ev101
    clear ev102 ev103 row11 l111 l112 l113 lo111 lo112 hi112 hi113
    clear od111 od112 od113 row12 l121 l122 l123 lo121 lo122 hi122
    clear hi123 ev122 ev123 d13 l132 lo132 hi133 od132 od133 l142
    clear l143 lo142 lo143 hi143 ev143
    omega
  have exit14 : L 14 4=1 := by
    clear hA hL hlow hhigh h8 h9 h10 h11 h12 h13
    clear h14 h16 h17 hodd heven ha hb hc hd raw16
    clear crop15 term14 term16 term18 exit17 hz hzlow inlet8 edge80 l80
    clear l81 l82 l83 lo80 lo81 lo82 hi80 hi81 hi82 hi83
    clear ev81 ev82 ev83 start9 l90 l91 l92 l93 lo90 lo91
    clear lo92 hi91 hi92 hi93 od90 od91 od92 od93 row10 l100
    clear l101 l102 l103 lo100 lo101 lo102 hi101 hi102 hi103 ev101
    clear ev102 ev103 row11 l111 l112 l113 lo111 lo112 hi112 hi113
    clear od111 od112 od113 row12 l121 l122 l123 lo121 lo122 hi122
    clear hi123 ev122 ev123 d13 l132 l133 lo132 hi133 od132 od133
    clear l142 lo142 hi143 ev143 d13bound d14shape
    omega
  have profile :
      L 9 1=0 ∧ L 11 2=0 ∧ A 10 1=1 ∧ A 11 2=2 ∧
      A 12 2=4 ∧ A 13 3=5 ∧ L 13 3=0 ∧ A 14 3=10 := by
    clear hA hL hlow hhigh h8 h9 h10 h11 h12 h13
    clear h14 h16 h17 hodd heven ha hb hc hd raw16
    clear crop15 term16 term18 exit17 hz hzlow inlet8 edge80 l80 l81
    clear l82 l83 lo80 lo81 lo82 hi80 hi81 hi82 hi83 ev81
    clear ev82 ev83 start9 l90 l92 l93 lo90 lo91 lo92 hi91
    clear hi92 hi93 od90 od91 od92 od93 l100 l101 l102 l103
    clear lo100 lo101 lo102 hi101 hi102 hi103 ev101 ev102 ev103 l111
    clear l113 lo111 lo112 hi112 hi113 od111 od112 od113 l121 l122
    clear l123 lo121 lo122 hi122 hi123 ev122 ev123 l132 lo132 hi133
    clear od132 od133 l142 l143 lo142 lo143 hi143 ev143 d13bound
    omega
  have q13small : A 13 2+L 13 2<10 := by
    clear hA hL hlow hhigh h8 h9 h10 h11 h12 h13
    clear h14 h16 h17 hodd heven ha hb hc hd raw16
    clear crop15 term14 term16 term18 exit17 hz hzlow inlet8 edge80 l80
    clear l81 l82 l83 lo80 lo81 lo82 hi80 hi81 hi82 hi83
    clear ev81 ev82 ev83 start9 l90 l91 l92 l93 lo90 lo91
    clear lo92 hi91 hi92 hi93 od90 od91 od92 od93 row10 l100
    clear l101 l102 l103 lo100 lo101 lo102 hi101 hi102 hi103 ev101
    clear ev102 ev103 row11 l111 l112 l113 lo111 lo112 hi112 hi113
    clear od111 od112 od113 row12 l121 l122 l123 lo121 lo122 hi122
    clear hi123 ev122 ev123 d13 l132 l133 hi133 od132 od133 l142
    clear l143 lo142 lo143 hi143 ev143 d13bound d14shape d14bound exit14
    omega
  have q13 : A 13 2=4+L 12 2+A 12 1%10 := by
    clear hA hL hlow hhigh h8 h9 h10 h11 h13 h14
    clear h16 h17 hodd heven ha hb hc hd raw16 crop15
    clear term14 term16 term18 exit17 hz hzlow inlet8 edge80 l80 l81
    clear l82 l83 lo80 lo81 lo82 hi80 hi81 hi82 hi83 ev81
    clear ev82 ev83 start9 l90 l91 l92 l93 lo90 lo91 lo92
    clear hi91 hi92 hi93 od90 od91 od92 od93 row10 l100 l101
    clear l102 l103 lo100 lo101 lo102 hi101 hi102 hi103 ev101 ev102
    clear ev103 row11 l111 l112 l113 lo111 lo112 hi112 hi113 od111
    clear od112 od113 l121 l123 lo122 ev123 d13 l132 l133 lo132
    clear hi133 od132 od133 l142 l143 lo142 lo143 hi143 ev143 d13bound
    clear d14shape d14bound exit14 q13small
    omega
  have q14 : A 14 2=2*A 13 2+L 13 2 := by
    clear hA hL hlow hhigh h8 h9 h10 h11 h12 h14
    clear h16 h17 hodd heven ha hb hc hd raw16 crop15
    clear term14 term16 term18 exit17 hz hzlow inlet8 edge80 l80 l81
    clear l82 l83 lo80 lo81 lo82 hi80 hi81 hi82 hi83 ev81
    clear ev82 ev83 start9 l90 l91 l92 l93 lo90 lo91 lo92
    clear hi91 hi92 hi93 od90 od91 od92 od93 row10 l100 l101
    clear l102 l103 lo100 lo101 lo102 hi101 hi102 hi103 ev101 ev102
    clear ev103 row11 l111 l112 l113 lo111 lo112 hi112 hi113 od111
    clear od112 od113 row12 l121 l122 l123 lo121 lo122 hi122 hi123
    clear ev122 ev123 d13 l132 l133 lo132 od133 l142 l143 lo142
    clear lo143 hi143 ev143 d13bound d14shape d14bound exit14 q13
    omega
  have d15 : A 15 3=(A 14 2+L 14 2)/10+(A 14 2+1)%10 := by
    clear hA hL hlow hhigh h8 h9 h10 h11 h12 h13
    clear h16 h17 hodd heven ha hb hc hd raw16 crop15
    clear term14 term16 term18 exit17 hz hzlow inlet8 edge80 l80 l81
    clear l82 l83 lo80 lo81 lo82 hi80 hi81 hi82 hi83 ev81
    clear ev82 ev83 start9 l90 l91 l92 l93 lo90 lo91 lo92
    clear hi91 hi92 hi93 od90 od91 od92 od93 row10 l100 l101
    clear l102 l103 lo100 lo101 lo102 hi101 hi102 hi103 ev101 ev102
    clear ev103 row11 l111 l112 l113 lo111 lo112 hi112 hi113 od111
    clear od112 od113 row12 l121 l122 l123 lo121 lo122 hi122 hi123
    clear ev122 ev123 d13 l132 l133 lo132 hi133 od132 od133 l142
    clear lo143 d13bound d14shape d14bound exit14 q13small q13 q14
    omega

  have l153 := hL 15 3
  have l154 := hL 15 4
  have lo153 : L 15 4=(A 15 3+L 15 3)/10 := hlow 15 3 (by omega)
  have l162 := hL 16 2
  have l163 := hL 16 3
  have lo162 : L 16 3=(A 16 2+L 16 2)/10 := hlow 16 2 (by omega)
  have lo163 : L 16 4=(A 16 3+L 16 3)/10 := hlow 16 3 (by omega)
  have hi163 : H 16 3=(A 16 3+H 16 4)/10 := hhigh 16 3 (by omega)
  have ev163 : A 17 3=(A 16 3+L 16 3)%10+
      (A 16 2+H 16 3)%10 :=
    heven 16 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) 3 (by omega) (by omega)
  have at16 : A 16 3=10 ∧ L 15 4=0 := by
    clear hA hL hlow hhigh h8 h9 h10 h11 h12 h13
    clear h14 h16 h17 hodd heven ha hb hc hd crop15
    clear term14 term18 exit17 hz hzlow inlet8 edge80 l80 l81 l82
    clear l83 lo80 lo81 lo82 hi80 hi81 hi82 hi83 ev81 ev82
    clear ev83 start9 l90 l91 l92 l93 lo90 lo91 lo92 hi91
    clear hi92 hi93 od90 od91 od92 od93 row10 l100 l101 l102
    clear l103 lo100 lo101 lo102 hi101 hi102 hi103 ev101 ev102 ev103
    clear row11 l111 l112 l113 lo111 lo112 hi112 hi113 od111 od112
    clear od113 row12 l121 l122 l123 lo121 lo122 hi122 hi123 ev122
    clear ev123 d13 l132 l133 lo132 hi133 od132 od133 l142 l143
    clear lo142 lo143 hi143 ev143 d13bound d14shape d14bound exit14 profile q13small
    clear q13 q14 d15 l153 lo153 l162 lo162 hi163 ev163
    omega
  have q16 : A 16 2=2*A 15 3+L 15 3 := by
    clear hA hL hlow hhigh h8 h9 h10 h11 h12 h13
    clear h14 h16 h17 hodd heven ha hb hc hd raw16
    clear term14 term16 term18 exit17 hz hzlow inlet8 edge80 l80 l81
    clear l82 l83 lo80 lo81 lo82 hi80 hi81 hi82 hi83 ev81
    clear ev82 ev83 start9 l90 l91 l92 l93 lo90 lo91 lo92
    clear hi91 hi92 hi93 od90 od91 od92 od93 row10 l100 l101
    clear l102 l103 lo100 lo101 lo102 hi101 hi102 hi103 ev101 ev102
    clear ev103 row11 l111 l112 l113 lo111 lo112 hi112 hi113 od111
    clear od112 od113 row12 l121 l122 l123 lo121 lo122 hi122 hi123
    clear ev122 ev123 d13 l132 l133 lo132 hi133 od132 od133 l142
    clear l143 lo142 lo143 hi143 ev143 d13bound d14shape d14bound exit14 profile
    clear q13small q13 q14 d15 l153 l154 l162 l163 lo162 lo163
    clear hi163 ev163
    omega

  have l173 := hL 17 3
  have lo173 : L 17 4=(A 17 3+L 17 3)/10 := hlow 17 3 (by omega)
  have od173 : A 18 3=(A 17 3+L 17 3)%10+
      (A 17 3+H 17 4)%10 :=
    hodd 17 (Or.inr (Or.inr (Or.inr rfl))) 3 (by omega)
  have lo183 : L 18 4=(A 18 3+L 18 3)/10 := hlow 18 3 (by omega)
  have fiber18 := terminal_fiber 1 0 (A 18 3) (L 18 3)
    (by omega) (hA 18 3) (hL 18 3)
    (by simpa only [Nat.add_zero,lo183] using term18)
  have last18 : A 18 3=1 ∨ A 18 3=10 := by
    simpa [terminalBase] using fiber18.2
  have last17 : A 17 3=0 ∨ A 17 3=5 := by
    clear hA hL hlow hhigh h8 h9 h10 h11 h12 h13
    clear h14 h16 hodd heven ha hb hc hd raw16 crop15
    clear term14 term16 term18 hz hzlow inlet8 edge80 l80 l81 l82
    clear l83 lo80 lo81 lo82 hi80 hi81 hi82 hi83 ev81 ev82
    clear ev83 start9 l90 l91 l92 l93 lo90 lo91 lo92 hi91
    clear hi92 hi93 od90 od91 od92 od93 row10 l100 l101 l102
    clear l103 lo100 lo101 lo102 hi101 hi102 hi103 ev101 ev102 ev103
    clear row11 l111 l112 l113 lo111 lo112 hi112 hi113 od111 od112
    clear od113 row12 l121 l122 l123 lo121 lo122 hi122 hi123 ev122
    clear ev123 d13 l132 l133 lo132 hi133 od132 od133 l142 l143
    clear lo142 lo143 hi143 ev143 d13bound d14shape d14bound exit14 profile q13small
    clear q13 q14 d15 l153 l154 lo153 l162 l163 lo162 lo163
    clear hi163 ev163 at16 q16 lo183 fiber18
    omega
  have q16cases : A 16 2=4 ∨ A 16 2=9 ∨ A 16 2=13 := by
    clear hlow hhigh h8 h9 h10 h11 h12 h13 h14 h17
    clear hodd heven ha hb hc hd raw16 crop15 term14 term16
    clear term18 exit17 hz hzlow inlet8 edge80 l80 l81 l82 l83
    clear lo80 lo81 lo82 hi80 hi81 hi82 hi83 ev81 ev82 ev83
    clear start9 l90 l91 l92 l93 lo90 lo91 lo92 hi91 hi92
    clear hi93 od90 od91 od92 od93 row10 l100 l101 l102 l103
    clear lo100 lo101 lo102 hi101 hi102 hi103 ev101 ev102 ev103 row11
    clear l111 l112 l113 lo111 lo112 hi112 hi113 od111 od112 od113
    clear row12 l121 l122 l123 lo121 lo122 hi122 hi123 ev122 ev123
    clear d13 l132 l133 lo132 hi133 od132 od133 l142 l143 lo142
    clear lo143 hi143 ev143 d13bound d14shape d14bound exit14 profile q13small q13
    clear q14 d15 l153 l154 lo153 l162 lo163 q16 l173 lo173
    clear od173 lo183 fiber18 last18
    rcases last17 with hzero | hfive
    · have he : 0=(A 16 2+L 16 2)/10+(A 16 2+1)%10 := by omega
      have ff := terminal_fiber 0 1 (A 16 2) (L 16 2)
        (by omega) (hA 16 2) (hL 16 2) he
      have hs : A 16 2=0 ∨ A 16 2=9 := by
        simpa [terminalBase] using ff.2
      omega
    · have he : 5=(A 16 2+L 16 2)/10+(A 16 2+1)%10 := by omega
      have ff := terminal_fiber 5 1 (A 16 2) (L 16 2)
        (by omega) (hA 16 2) (hL 16 2) he
      have hs : A 16 2=4 ∨ A 16 2=13 := by
        simpa [terminalBase] using ff.2
      omega
  have d15cases : A 15 3=2 ∨ A 15 3=4 ∨ A 15 3=6 := by
    clear hA hL hlow hhigh h8 h9 h10 h11 h12 h13
    clear h14 h16 h17 hodd heven ha hb hc hd raw16
    clear crop15 term14 term16 term18 exit17 hz hzlow inlet8 edge80 l80
    clear l81 l82 l83 lo80 lo81 lo82 hi80 hi81 hi82 hi83
    clear ev81 ev82 ev83 start9 l90 l91 l92 l93 lo90 lo91
    clear lo92 hi91 hi92 hi93 od90 od91 od92 od93 row10 l100
    clear l101 l102 l103 lo100 lo101 lo102 hi101 hi102 hi103 ev101
    clear ev102 ev103 row11 l111 l112 l113 lo111 lo112 hi112 hi113
    clear od111 od112 od113 row12 l121 l122 l123 lo121 lo122 hi122
    clear hi123 ev122 ev123 d13 l132 l133 lo132 hi133 od132 od133
    clear l142 l143 lo142 lo143 hi143 ev143 d13bound d14shape d14bound exit14
    clear profile q13small q13 q14 d15 l154 lo153 l162 l163 lo162
    clear lo163 hi163 ev163 at16 l173 lo173 od173 lo183 fiber18 last18
    clear last17
    omega
  have q14cases :
      A 14 2=1 ∨ A 14 2=10 ∨ A 14 2=3 ∨ A 14 2=12 ∨
      A 14 2=5 ∨ A 14 2=14 := by
    clear hlow hhigh h8 h9 h10 h11 h12 h13 h14 h16
    clear h17 hodd heven ha hb hc hd raw16 crop15 term14
    clear term16 term18 exit17 hz hzlow inlet8 edge80 l80 l81 l82
    clear l83 lo80 lo81 lo82 hi80 hi81 hi82 hi83 ev81 ev82
    clear ev83 start9 l90 l91 l92 l93 lo90 lo91 lo92 hi91
    clear hi92 hi93 od90 od91 od92 od93 row10 l100 l101 l102
    clear l103 lo100 lo101 lo102 hi101 hi102 hi103 ev101 ev102 ev103
    clear row11 l111 l112 l113 lo111 lo112 hi112 hi113 od111 od112
    clear od113 row12 l121 l122 l123 lo121 lo122 hi122 hi123 ev122
    clear ev123 d13 l132 l133 lo132 hi133 od132 od133 l142 l143
    clear lo142 lo143 hi143 ev143 d13bound d14shape d14bound exit14 profile q13small
    clear q13 q14 l153 l154 lo153 l162 l163 lo162 lo163 hi163
    clear ev163 at16 q16 l173 lo173 od173 lo183 fiber18 last18 last17
    clear q16cases
    rcases d15cases with ht | hf | hs
    · have ff := terminal_fiber 2 1 (A 14 2) (L 14 2)
        (by omega) (hA 14 2) (hL 14 2) (by omega)
      have hh : A 14 2=1 ∨ A 14 2=10 := by
        simpa [terminalBase] using ff.2
      omega
    · have ff := terminal_fiber 4 1 (A 14 2) (L 14 2)
        (by omega) (hA 14 2) (hL 14 2) (by omega)
      have hh : A 14 2=3 ∨ A 14 2=12 := by
        simpa [terminalBase] using ff.2
      omega
    · have ff := terminal_fiber 6 1 (A 14 2) (L 14 2)
        (by omega) (hA 14 2) (hL 14 2) (by omega)
      have hh : A 14 2=5 ∨ A 14 2=14 := by
        simpa [terminalBase] using ff.2
      omega
  have q13cases : A 13 2=5 ∨ A 13 2=6 ∨ A 13 2=7 := by
    clear hA hL hlow hhigh h8 h9 h10 h11 h12 h13
    clear h14 h16 h17 hodd heven ha hb hc hd raw16
    clear crop15 term14 term16 term18 exit17 hz hzlow inlet8 edge80 l80
    clear l81 l82 l83 lo80 lo81 lo82 hi80 hi81 hi82 hi83
    clear ev81 ev82 ev83 start9 l90 l91 l92 l93 lo90 lo91
    clear lo92 hi91 hi92 hi93 od90 od91 od92 od93 row10 l100
    clear l101 l102 l103 lo100 lo101 lo102 hi101 hi102 hi103 ev101
    clear ev102 ev103 row11 l111 l112 l113 lo111 lo112 hi112 hi113
    clear od111 od112 od113 row12 l121 l122 l123 lo121 lo122 hi122
    clear hi123 ev122 ev123 d13 l133 lo132 hi133 od132 od133 l142
    clear l143 lo142 lo143 hi143 ev143 d13bound d14shape d14bound exit14 profile
    clear d15 l153 l154 lo153 l162 l163 lo162 lo163 hi163 ev163
    clear at16 q16 l173 lo173 od173 lo183 fiber18 last18 last17 q16cases
    clear d15cases
    omega
  have b12cases :
      A 12 1=1 ∨ A 12 1=10 ∨ A 12 1=2 ∨ A 12 1=11 ∨
      A 12 1=3 ∨ A 12 1=12 := by
    clear hlow hhigh h8 h9 h10 h11 h12 h13 h14 h16
    clear h17 hodd heven ha hb hc hd raw16 crop15 term14
    clear term16 term18 exit17 hz hzlow inlet8 edge80 l80 l81 l82
    clear l83 lo80 lo81 lo82 hi80 hi81 hi82 hi83 ev81 ev82
    clear ev83 start9 l90 l91 l92 l93 lo90 lo91 lo92 hi91
    clear hi92 hi93 od90 od91 od92 od93 row10 l100 l101 l102
    clear l103 lo100 lo101 lo102 hi101 hi102 hi103 ev101 ev102 ev103
    clear row11 l111 l112 l113 lo111 lo112 hi112 hi113 od111 od112
    clear od113 row12 l121 l122 l123 lo122 hi122 hi123 ev122 ev123
    clear d13 l132 l133 lo132 hi133 od132 od133 l142 l143 lo142
    clear lo143 hi143 ev143 d13bound d14shape d14bound exit14 profile q13small q14
    clear d15 l153 l154 lo153 l162 l163 lo162 lo163 hi163 ev163
    clear at16 q16 l173 lo173 od173 lo183 fiber18 last18 last17 q16cases
    clear d15cases q14cases
    rcases q13cases with hf | hs | ht
    · have ff := terminal_fiber 1 0 (A 12 1) (L 12 1)
        (by omega) (hA 12 1) (hL 12 1) (by omega)
      have hh : A 12 1=1 ∨ A 12 1=10 := by
        simpa [terminalBase] using ff.2
      omega
    · have ff := terminal_fiber 2 0 (A 12 1) (L 12 1)
        (by omega) (hA 12 1) (hL 12 1) (by omega)
      have hh : A 12 1=2 ∨ A 12 1=11 := by
        simpa [terminalBase] using ff.2
      omega
    · have ff := terminal_fiber 3 0 (A 12 1) (L 12 1)
        (by omega) (hA 12 1) (hL 12 1) (by omega)
      have hh : A 12 1=3 ∨ A 12 1=12 := by
        simpa [terminalBase] using ff.2
      omega
  have b11small : A 11 1+L 11 1<10 := by
    clear hA hL hlow hhigh h8 h9 h10 h11 h12 h13
    clear h14 h16 h17 hodd heven ha hb hc hd raw16
    clear crop15 term14 term16 term18 exit17 hz hzlow inlet8 edge80 l80
    clear l81 l82 l83 lo80 lo81 lo82 hi80 hi81 hi82 hi83
    clear ev81 ev82 ev83 start9 l90 l91 l92 l93 lo90 lo91
    clear lo92 hi91 hi92 hi93 od90 od91 od92 od93 row10 l100
    clear l101 l102 l103 lo100 lo101 lo102 hi101 hi102 hi103 ev101
    clear ev102 ev103 row11 l111 l112 l113 lo112 hi112 hi113 od111
    clear od112 od113 row12 l121 l122 l123 lo121 lo122 hi122 hi123
    clear ev122 ev123 d13 l132 l133 lo132 hi133 od132 od133 l142
    clear l143 lo142 lo143 hi143 ev143 d13bound d14shape d14bound exit14 q13small
    clear q13 q14 d15 l153 l154 lo153 l162 l163 lo162 lo163
    clear hi163 ev163 at16 q16 l173 lo173 od173 lo183 fiber18 last18
    clear last17 q16cases d15cases q14cases q13cases b12cases
    omega
  have b11cases : A 11 1=1 ∨ A 11 1=5 ∨ A 11 1=6 := by
    clear hA hL hlow hhigh h8 h9 h10 h12 h13 h14
    clear h16 h17 hodd heven ha hb hc hd raw16 crop15
    clear term14 term16 term18 exit17 hz hzlow inlet8 edge80 l80 l81
    clear l82 l83 lo80 lo81 lo82 hi80 hi81 hi82 hi83 ev81
    clear ev82 ev83 start9 l90 l92 l93 lo90 lo91 lo92
    clear hi91 hi92 hi93 od90 od91 od92 od93 row10 l100 l102
    clear l103 lo100 lo101 lo102 hi101 hi102 hi103 ev102 ev103
    clear l112 l113 lo111 lo112 od112 od113 row12 l121 l122 l123
    clear lo121 lo122 hi122 hi123 ev122 ev123 d13 l132 l133 lo132
    clear hi133 od132 od133 l142 l143 lo142 lo143 hi143 ev143 d13bound
    clear d14shape d14bound exit14 q13small q13 q14 d15 l153 l154 lo153
    clear l162 l163 lo162 lo163 hi163 ev163 at16 q16 l173 lo173
    clear od173 lo183 fiber18 last18 last17 q16cases d15cases q14cases q13cases
    have high113zero : H 11 3=0 := by
      simpa [row11.2,h11] using hi113
    have high112zero : H 11 2=0 := by
      rw [hi112,row11.1,high113zero,Nat.add_zero]
      exact Nat.div_eq_of_lt (by omega)
    omega
  have a10cases :
      A 10 0=0 ∨ A 10 0=4 ∨ A 10 0=5 ∨ A 10 0=13 ∨ A 10 0=14 := by
    clear hlow hhigh h8 h9 h11 h12 h13 h14 h16 h17
    clear hodd heven ha hb hc hd raw16 crop15 term14 term16
    clear term18 exit17 hz hzlow inlet8 edge80 l80 l81 l82 l83
    clear lo80 lo81 lo82 hi80 hi81 hi82 hi83 ev81 ev82 ev83
    clear start9 l90 l91 l92 l93 lo90 lo91 lo92 hi91 hi92
    clear hi93 od90 od91 od92 od93 l100 l102 l103 lo101
    clear lo102 ev102 ev103 row11 l111 l112 l113 lo111 lo112 hi112
    clear hi113 od111 od112 od113 row12 l121 l122 l123 lo121 lo122
    clear hi122 hi123 ev122 ev123 d13 l132 l133 lo132 hi133 od132
    clear od133 l142 l143 lo142 lo143 hi143 ev143 d13bound d14shape d14bound
    clear exit14 q13small q13 q14 d15 l153 l154 lo153 l162 l163
    clear lo162 lo163 hi163 ev163 at16 q16 l173 lo173 od173 lo183
    clear fiber18 last18 last17 q16cases d15cases q14cases q13cases b12cases b11small
    rcases b11cases with ho | hf | hs
    · have he : 0=(A 10 0+L 10 0)/10+(A 10 0+0)%10 := by omega
      have ff := terminal_fiber 0 0 (A 10 0) (L 10 0)
        (by omega) (hA 10 0) (hL 10 0) he
      have hh : A 10 0=0 ∨ A 10 0=9 := by
        simpa [terminalBase] using ff.2
      omega
    · have he : 4=(A 10 0+L 10 0)/10+(A 10 0+0)%10 := by omega
      have ff := terminal_fiber 4 0 (A 10 0) (L 10 0)
        (by omega) (hA 10 0) (hL 10 0) he
      have hh : A 10 0=4 ∨ A 10 0=13 := by
        simpa [terminalBase] using ff.2
      omega
    · have he : 5=(A 10 0+L 10 0)/10+(A 10 0+0)%10 := by omega
      have ff := terminal_fiber 5 0 (A 10 0) (L 10 0)
        (by omega) (hA 10 0) (hL 10 0) he
      have hh : A 10 0=5 ∨ A 10 0=14 := by
        simpa [terminalBase] using ff.2
      omega
  have a9bound : A 9 0+L 9 0<10 := by
    clear hA hL hlow hhigh h8 h9 h10 h11 h12 h13
    clear h14 h16 h17 hodd heven ha hb hc hd raw16
    clear crop15 term14 term16 term18 exit17 hz hzlow inlet8 edge80 l80
    clear l81 l82 l83 lo80 lo81 lo82 hi80 hi81 hi82 hi83
    clear ev81 ev82 ev83 start9 l90 l91 l92 l93 lo91 lo92
    clear hi91 hi92 hi93 od90 od91 od92 od93 row10 l100 l101
    clear l102 l103 lo100 lo101 lo102 hi101 hi102 hi103 ev101 ev102
    clear ev103 row11 l111 l112 l113 lo111 lo112 hi112 hi113 od111
    clear od112 od113 row12 l121 l122 l123 lo121 lo122 hi122 hi123
    clear ev122 ev123 d13 l132 l133 lo132 hi133 od132 od133 l142
    clear l143 lo142 lo143 hi143 ev143 d13bound d14shape d14bound exit14 q13small
    clear q13 q14 d15 l153 l154 lo153 l162 l163 lo162 lo163
    clear hi163 ev163 at16 q16 l173 lo173 od173 lo183 fiber18 last18
    clear last17 q16cases d15cases q14cases q13cases b12cases b11small b11cases a10cases
    omega
  have a9small : A 9 0≤8 := by
    clear hA hL hlow hhigh h8 h10 h11 h12 h13 h14
    clear h16 h17 hodd heven ha hb hc hd raw16 crop15
    clear term14 term16 term18 exit17 hz hzlow inlet8 edge80 l80 l81
    clear l82 l83 lo80 lo81 lo82 hi80 hi81 hi82 hi83 ev81
    clear ev82 ev83 l91 l92 l93 lo90 lo91 lo92 od91 od92
    clear od93 row10 l100 l101 l102 l103 lo100 lo101 lo102 hi101
    clear hi102 hi103 ev101 ev102 ev103 row11 l111 l112 l113 lo111
    clear lo112 hi112 hi113 od111 od112 od113 row12 l121 l122 l123
    clear lo121 lo122 hi122 hi123 ev122 ev123 d13 l132 l133 lo132
    clear hi133 od132 od133 l142 l143 lo142 lo143 hi143 ev143 d13bound
    clear d14shape d14bound exit14 profile q13small q13 q14 d15 l153 l154
    clear lo153 l162 l163 lo162 lo163 hi163 ev163 at16 q16 l173
    clear lo173 od173 lo183 fiber18 last18 last17 q16cases d15cases q14cases q13cases
    clear b12cases b11small b11cases
    apply Classical.byContradiction
    intro hn
    have hh : A 9 0=9 := by omega
    omega
  have a9cases : A 9 0=1 ∨ A 9 0=2 ∨ A 9 0=6 := by
    clear hA hL hlow hhigh h8 h10 h11 h12 h13 h14
    clear h16 h17 hodd heven ha hb hc hd raw16 crop15
    clear term14 term16 term18 exit17 hz hzlow inlet8 edge80 l80 l81
    clear l82 l83 lo80 lo81 lo82 hi80 hi81 hi82 hi83 ev81
    clear ev82 ev83 l91 l92 l93 lo90 lo91 lo92 od91 od92
    clear od93 row10 l100 l101 l102 l103 lo100 lo101 lo102 hi101
    clear hi102 hi103 ev101 ev102 ev103 row11 l111 l112 l113 lo111
    clear lo112 hi112 hi113 od111 od112 od113 row12 l121 l122 l123
    clear lo121 lo122 hi122 hi123 ev122 ev123 d13 l132 l133 lo132
    clear hi133 od132 od133 l142 l143 lo142 lo143 hi143 ev143 d13bound
    clear d14shape d14bound exit14 profile q13small q13 q14 d15 l153 l154
    clear lo153 l162 l163 lo162 lo163 hi163 ev163 at16 q16 l173
    clear lo173 od173 lo183 fiber18 last18 last17 q16cases d15cases q14cases q13cases
    clear b12cases b11small b11cases
    omega
  have a9 : A 9 0=6 := by
    clear hA hL hlow hhigh h9 h10 h11 h12 h13 h14
    clear h16 h17 hodd heven raw16 crop15 term14 term16 term18 exit17
    clear hz hzlow inlet8 l81 l82 l83 lo80 lo81 lo82 ev81
    clear ev82 ev83 start9 l90 l91 l92 l93 lo90 lo91 lo92
    clear hi91 hi92 hi93 od90 od91 od92 od93 row10 l100 l101
    clear l102 l103 lo100 lo101 lo102 hi101 hi102 hi103 ev101 ev102
    clear ev103 row11 l111 l112 l113 lo111 lo112 hi112 hi113 od111
    clear od112 od113 row12 l121 l122 l123 lo121 lo122 hi122 hi123
    clear ev122 ev123 d13 l132 l133 lo132 hi133 od132 od133 l142
    clear l143 lo142 lo143 hi143 ev143 d13bound d14shape d14bound exit14 profile
    clear q13small q13 q14 d15 l153 l154 lo153 l162 l163 lo162
    clear lo163 hi163 ev163 at16 q16 l173 lo173 od173 lo183 fiber18
    clear last18 last17 q16cases d15cases q14cases q13cases b12cases b11small b11cases a10cases
    clear a9bound a9small
    rcases hb with hb | hb <;> omega
  clear hA hL hlow hhigh h9 h10 h11 h12 h13 h14
  clear h16 h17 hodd heven raw16 crop15 term14 term16 term18 exit17
  clear l81 l82 l83 lo80 lo81 lo82 ev81 ev82 ev83 start9
  clear l90 l91 l92 l93 lo90 lo91 lo92 hi91 hi92 hi93
  clear od90 od91 od92 od93 row10 l100 l101 l102 l103 lo100
  clear lo101 lo102 hi101 hi102 hi103 ev101 ev102 ev103 row11 l111
  clear l112 l113 lo111 lo112 hi112 hi113 od111 od112 od113 row12
  clear l121 l122 l123 lo121 lo122 hi122 hi123 ev122 ev123 d13
  clear l132 l133 lo132 hi133 od132 od133 l142 l143 lo142 lo143
  clear hi143 ev143 d13bound d14shape d14bound exit14 profile q13small q13 q14
  clear d15 l153 l154 lo153 l162 l163 lo162 lo163 hi163 ev163
  clear at16 q16 l173 lo173 od173 lo183 fiber18 last18 last17 q16cases
  clear d15cases q14cases q13cases b12cases b11small b11cases a10cases a9bound a9small a9cases
  rcases hb with hb | hb
  · have he : 1=(z+zlow)/10+(z+0)%10 := by omega
    have ff := terminal_fiber 1 0 z zlow (by omega) hz hzlow he
    simpa [terminalBase] using ff.2
  · have he : 2=(z+zlow)/10+(z+1)%10 := by omega
    have ff := terminal_fiber 2 1 z zlow (by omega) hz hzlow he
    simpa [terminalBase] using ff.2

/-- A plateau of all four terminal phase-eight cap coefficients is impossible.
This is stronger than refusing to assume that plateau, but it does not supply
or refute the single adjacent pair needed for a one-column observation. -/
theorem returning_phase_eight_four_cell_plateau_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 4≤(R 0).length) :
    ¬(capCell k R 8 4=capCell k R 8 3 ∧
      capCell k R 8 3=capCell k R 8 2 ∧
      capCell k R 8 2=capCell k R 8 1) := by
  intro hp
  have hs := returning_phase_eight_equal_pair_alternatives k R hk h hw hp.1
  rcases hs.2.1 with hf | ht <;> omega

/-- If the unresolved phase-eight adjacent pair is equal, the actual
coefficient immediately to its left is1 or10. The width bound keeps all
five displayed coefficients inside the cap. This uses the true crop15
edge and terminals16 and18 of the SAME original positive304*k return. -/
theorem returning_phase_eight_equal_pair_predecessor
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 5≤(R 0).length)
    (hpair : capCell k R 8 4=capCell k R 8 3) :
    capCell k R 8 5=1 ∨ capCell k R 8 5=10 := by
  let Q := fun u => fullRow k R u
  let j := 4+(R 0).length
  let A := fun u i => cell (Q u) (j+i)
  let L := fun u i => lowAt (Q u) (rightFrameAt u).lowIn (j+i)
  let H := fun u i => highAt (Q u) (rightFrameAt u).highIn (j+i)
  let z := cell (Q 8) (j-1)
  let zlow := lowAt (Q 8) (rightFrameAt 8).lowIn (j-1)
  have hedge (u : Nat) : Accept (rightFrameAt u) (Q u) (Q (u+1)) :=
    existingPhaseEightEdge k R hk h u
  have hlen (u : Nat) : (Q u).length=j+4 := by
    have hb := (existingPhaseEightPorts u).1
    have hr := existingPhaseEightWidth k R hk h u
    simp only [Q,fullRow,List.length_append,hb,hr,j] <;> omega
  have hcrop (u : Nat) (hu : (8≤u ∧ u≤14) ∨ (16≤u ∧ u≤18)) :
      (rightFrameAt u).targetLeft.length=0 := by
    have hc : u=8 ∨ u=9 ∨ u=10 ∨ u=11 ∨ u=12 ∨ u=13 ∨
        u=14 ∨ u=16 ∨ u=17 ∨ u=18 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hA (u i : Nat) : A u i≤18 :=
    existingPhaseEightCellBound (Q u) (hedge u).1 (j+i)
  have hL (u i : Nat) : L u i≤1 :=
    existingPhaseEightLowBound (Q u) (hedge u).1 (rightFrameAt u).lowIn
      (j+i) (low_in_le u)
  have hlow (u i : Nat) (hi : i≤3) :
      L u (i+1)=(A u i+L u i)/10 := by
    have hh := existingPhaseEightLowSucc (Q u) (rightFrameAt u).lowIn (j+i)
      (by rw [hlen]; omega)
    simpa only [A,L,Nat.add_assoc] using hh
  have hhigh (u i : Nat) (hi : i≤3) :
      H u i=(A u i+H u (i+1))/10 := by
    have hh := existingPhaseEightHighSucc (Q u) (rightFrameAt u).highIn (j+i)
      (by rw [hlen]; omega)
    simpa only [A,H,Nat.add_assoc] using hh
  have hhighEnd (u : Nat) : H u 4=(rightFrameAt u).highIn := by
    change exitCarry ((Q u).drop (j+4)).reverse (rightFrameAt u).highIn=_
    rw [←hlen u,List.drop_length]
    rfl
  have hlowEnd (u : Nat) : L u 4=exitCarry (Q u) (rightFrameAt u).lowIn := by
    change exitCarry ((Q u).take (j+4)) (rightFrameAt u).lowIn=_
    rw [←hlen u,List.take_length]
  have hlast (u : Nat) : (Q u).reverse.headD 0=A u 3 :=
    reverse_head_at_last (Q u) (j+3) (by rw [hlen] <;> omega)
  have hodd (u : Nat) (hu : u=9 ∨ u=11 ∨ u=13 ∨ u=17)
      (i : Nat) (hi : i≤3) :
      A (u+1) i=(A u i+L u i)%10+(A u i+H u (i+1))%10 := by
    have hb : (8≤u ∧ u≤14) ∨ (16≤u ∧ u≤18) := by
      rcases hu with rfl | rfl | rfl | rfl <;> omega
    have hp : ¬u%2=0 := by
      rcases hu with rfl | rfl | rfl | rfl <;> omega
    have hs := right_cap_interior_step u (j+i) (Q u) (Q (u+1))
      (hedge u) (by dsimp [j]; omega) (by rw [hlen]; omega)
      (by rw [hcrop u hb]; omega) (by rw [hcrop u hb,Nat.sub_zero,hlen]; omega)
    simpa only [A,L,H,cell,hcrop u hb,Nat.sub_zero,hp,ite_false,Nat.add_assoc] using hs
  have heven (u : Nat) (hu : u=8 ∨ u=10 ∨ u=12 ∨ u=14 ∨ u=16)
      (i : Nat) (hi : 1≤i) (hi3 : i≤3) :
      A (u+1) i=(A u i+L u i)%10+(A u (i-1)+H u i)%10 := by
    have hb : (8≤u ∧ u≤14) ∨ (16≤u ∧ u≤18) := by
      rcases hu with rfl | rfl | rfl | rfl | rfl <;> omega
    have hp : u%2=0 := by
      rcases hu with rfl | rfl | rfl | rfl | rfl <;> omega
    have hj : j+i-1=j+(i-1) := by omega
    have hs := right_cap_interior_step u (j+i) (Q u) (Q (u+1))
      (hedge u) (by dsimp [j]; omega) (by rw [hlen]; omega)
      (by rw [hcrop u hb]; omega) (by rw [hcrop u hb,Nat.sub_zero,hlen]; omega)
    simpa only [A,L,H,cell,hcrop u hb,Nat.sub_zero,hp,ite_true,hj] using hs
  have crop15 : A 16 2=(A 15 3+L 15 3)%10+A 15 3%10 := by
    have hc : (rightFrameAt 15).targetLeft.length=1 := rfl
    have hp : ¬15%2=0 := by omega
    have hj : j+3-1=j+2 := by omega
    have hh : highAt (Q 15) (rightFrameAt 15).highIn (j+4)=0 := by
      change H 15 4=0
      rw [hhighEnd] <;> rfl
    have hs := right_cap_interior_step 15 (j+3) (Q 15) (Q 16)
      (hedge 15) (by dsimp [j]; omega) (by rw [hlen]; omega)
      (by rw [hc]; dsimp [j]; omega) (by rw [hc,hlen]; omega)
    simpa only [A,L,H,cell,hc,hj,hp,ite_false,Nat.add_assoc,hh,Nat.add_zero] using hs
  have raw16 : A 16 3=10+L 15 4 := by
    have he : exitCarry (Q 15) (rightFrameAt 15).lowIn≤1 :=
      exit_bound (Q 15) (rightFrameAt 15).lowIn (low_in_le 15) (hedge 15).1
    have fl0 : (rightFrameAt 15).lowHead0=[5] := rfl
    have fl1 : (rightFrameAt 15).lowHead1=[6] := rfl
    have fh0 : (rightFrameAt 15).highLeft0=[] := rfl
    have fh1 : (rightFrameAt 15).highLeft1=[] := rfl
    have fr0 : (rightFrameAt 15).highRight0=[5] := rfl
    have fr1 : (rightFrameAt 15).highRight1=[5] := rfl
    have hpad : (if exitCarry (Q 15) (rightFrameAt 15).lowIn=0
        then (rightFrameAt 15).lowHead0 else (rightFrameAt 15).lowHead1)=
        [5+exitCarry (Q 15) (rightFrameAt 15).lowIn] := by
      have hb : exitCarry (Q 15) (rightFrameAt 15).lowIn=0 ∨
          exitCarry (Q 15) (rightFrameAt 15).lowIn=1 := by omega
      rcases hb with hb | hb
      · simpa only [hb,ite_true,Nat.add_zero] using fl0
      · simpa only [hb,Nat.one_ne_zero,ite_false] using fl1
    have hhi : (rightFrameAt 15).highIn=0 := rfl
    have hwin : frameWindow (rightFrameAt 15) (Q 15)=
        window (Q 15) (rightFrameAt 15).lowIn 0
          [5+exitCarry (Q 15) (rightFrameAt 15).lowIn] [] [5] := by
      simp only [frameWindow,hpad,fh0,fh1,fr0,fr1,ite_self,hhi]
    have hraw : (frameWindow (rightFrameAt 15) (Q 15)).getD (Q 15).length 0=
        10+exitCarry (Q 15) (rightFrameAt 15).lowIn := by
      rw [hwin]
      have hh := odd_raw_terminal_cell (Q 15) (rightFrameAt 15).lowIn 0
        (5+exitCarry (Q 15) (rightFrameAt 15).lowIn) 5
      omega
    have hout := (hedge 15).2.2.1
    change frameWindow (rightFrameAt 15) (Q 15)=
      (rightFrameAt 15).targetLeft++Q 16++[] at hout
    have hc : (rightFrameAt 15).targetLeft.length=1 := rfl
    have hj : (rightFrameAt 15).targetLeft.length+(j+3)=(Q 15).length := by
      rw [hc,hlen]
      omega
    have hm := existingPhaseEightMiddleGet (rightFrameAt 15).targetLeft (Q 16) []
      (j+3) (by rw [hlen]; omega)
    rw [hj] at hm
    have hh := congrArg (fun W : List Nat => W.getD (Q 15).length 0) hout
    have ht : (frameWindow (rightFrameAt 15) (Q 15)).getD (Q 15).length 0=A 16 3 :=
      hh.trans hm
    rw [hlowEnd]
    exact ht.symm.trans hraw
  have term14 : 1=L 14 4+A 14 3%10 := by
    have ht := even_edge_last_output 14 (periodicRow (304*k) R 14) (Q 15)
      (by rw [existingPhaseEightWidth k R hk h 14]; omega) (hedge 14)
      (by rfl) (by rfl) (by change (Q 14).length=(Q 15).length; rw [hlen,hlen])
    change 5=4+exitCarry (Q 14) (rightFrameAt 14).lowIn+
      ((Q 14).reverse.headD 0+0)%10 at ht
    simp only [Nat.add_zero,←hlowEnd 14,hlast 14] at ht
    omega
  have term16 : 2=L 16 4+(A 16 3+1)%10 := by
    have ht := even_edge_last_output 16 (periodicRow (304*k) R 16) (Q 17)
      (by rw [existingPhaseEightWidth k R hk h 16]; omega) (hedge 16)
      (by rfl) (by rfl) (by change (Q 16).length=(Q 17).length; rw [hlen,hlen])
    change 2=0+exitCarry (Q 16) (rightFrameAt 16).lowIn+
      ((Q 16).reverse.headD 0+1)%10 at ht
    simpa only [Nat.zero_add,←hlowEnd 16,hlast 16] using ht
  have term18 : 1=L 18 4+A 18 3%10 := by
    have ht := even_edge_last_output 18 (periodicRow (304*k) R 18) (Q 19)
      (by rw [existingPhaseEightWidth k R hk h 18]; omega) (hedge 18)
      (by rfl) (by rfl) (by change (Q 18).length=(Q 19).length; rw [hlen,hlen])
    change 5=4+exitCarry (Q 18) (rightFrameAt 18).lowIn+
      ((Q 18).reverse.headD 0+0)%10 at ht
    simp only [Nat.add_zero,←hlowEnd 18,hlast 18] at ht
    omega
  have exit17 : L 17 4=0 := by
    rw [hlowEnd]
    exact odd_terminal_exit_zero (rightFrameAt 17) (Q 17) (Q 18) 2
      (low_in_le 17) (hedge 17) (by rw [hlen,hlen])
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have hz : z≤18 := existingPhaseEightCellBound (Q 8) (hedge 8).1 (j-1)
  have hzlow : zlow≤1 :=
    existingPhaseEightLowBound (Q 8) (hedge 8).1 (rightFrameAt 8).lowIn
      (j-1) (low_in_le 8)
  have inlet8 : L 8 0=(z+zlow)/10 := by
    have hh := existingPhaseEightLowSucc (Q 8) (rightFrameAt 8).lowIn (j-1)
      (by rw [hlen]; dsimp [j]; omega)
    have hj : j-1+1=j := by dsimp [j]; omega
    simpa only [L,z,zlow,hj,Nat.add_zero] using hh
  have edge80 : A 9 0=(A 8 0+L 8 0)%10+(z+H 8 0)%10 := by
    have hc : (rightFrameAt 8).targetLeft.length=0 := rfl
    have hp : 8%2=0 := by omega
    have hs := right_cap_interior_step 8 j (Q 8) (Q 9)
      (hedge 8) (by dsimp [j]; omega) (by rw [hlen]; omega)
      (by rw [hc]; omega) (by rw [hc,Nat.sub_zero,hlen]; omega)
    simpa only [A,L,H,z,cell,hc,Nat.sub_zero,Nat.add_zero,hp,ite_true] using hs
  have hcap (i : Nat) (hi : i≤3) : A 8 i=capCell k R 8 (4-i) := by
    have hb : (word 8).length=8 := (existingPhaseEightPorts 8).1
    have hj : j+i=(word 8).length+((R 0).length-(4-i)) := by
      dsimp [j]
      omega
    change (word 8++periodicRow (304*k) R 8).getD (j+i) 0=
      (periodicRow (304*k) R 8).getD ((R 0).length-(4-i)) 0
    rw [hj]
    exact existingPhaseEightAppendGet (word 8) (periodicRow (304*k) R 8)
      ((R 0).length-(4-i))
  have hc0 : A 8 0=capCell k R 8 4 := hcap 0 (by omega)
  have hc1 : A 8 1=capCell k R 8 3 := hcap 1 (by omega)
  have hc2 : A 8 2=capCell k R 8 2 := hcap 2 (by omega)
  have hc3 : A 8 3=capCell k R 8 1 := hcap 3 (by omega)
  have hr := returning_phase_eight_equal_pair_alternatives k R hk h (by omega) hpair
  rw [←hc0,←hc1,←hc2,←hc3] at hr
  have hb : A 8 1=5 ∨ A 8 1=14 := by
    rcases hr.2.1 with hf | ht <;> omega
  have hs := equal_pair_predecessor_scalar A L H z zlow hA hL hlow hhigh
    (by rw [hhighEnd] <;> rfl) (by rw [hhighEnd] <;> rfl)
    (by rw [hhighEnd] <;> rfl) (by rw [hhighEnd] <;> rfl)
    (by rw [hhighEnd] <;> rfl) (by rw [hhighEnd] <;> rfl)
    (by rw [hhighEnd] <;> rfl) (by rw [hhighEnd] <;> rfl)
    (by rw [hhighEnd] <;> rfl)
    hodd heven hr.2.2.1.symm hb hr.2.2.2 hr.1
    raw16 crop15 term14 term16 term18 exit17 hz hzlow inlet8 edge80
  have hzcap : z=capCell k R 8 5 := by
    have hb : (word 8).length=8 := (existingPhaseEightPorts 8).1
    have hj : j-1=(word 8).length+((R 0).length-5) := by
      dsimp [j]
      omega
    change (word 8++periodicRow (304*k) R 8).getD (j-1) 0=
      (periodicRow (304*k) R 8).getD ((R 0).length-5) 0
    rw [hj]
    exact existingPhaseEightAppendGet (word 8) (periodicRow (304*k) R 8)
      ((R 0).length-5)
  simpa only [hzcap] using hs

#print axioms returning_phase_eight_four_cell_plateau_impossible
#print axioms returning_phase_eight_equal_pair_predecessor

#print axioms returning_phase_eight_suffix_alternatives
#print axioms returning_phase_eight_equal_pair_alternatives

end NeutralNineCap.EightBulkPhaseEightSuffixRestriction
