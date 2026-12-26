import P196.NeutralNineCap.EightBulkLocalColumns
import P196.NeutralNineCap.EightBulkEvenTerminalBoundary
import P196.NeutralNineCap.EightBulkWidthTwoScalarObstruction

/-! Actual phase-eight suffix alternatives for the SAME complete
positive 304*k return. The proof uses the original edges 7..14 and
their actual forward and reverse carries. No six-clock observation,
adjacent-cell equality, or complete return realization is assumed.

SOURCE ONLY: this module has not been compiled.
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
    (by omega) (hA 10 3) (hL 10 3) (by omega)
  have fiber12 := terminal_fiber 2 1 (A 12 3) (L 12 3)
    (by omega) (hA 12 3) (hL 12 3) (by omega)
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
  have odd9 := hodd 9 (Or.inl rfl) 3 (by omega)
  have odd11 := hodd 11 (Or.inr (Or.inl rfl)) 3 (by omega)
  have odd13 := hodd 13 (Or.inr (Or.inr rfl)) 3 (by omega)
  rw [h9] at odd9
  rw [h11] at odd11
  rw [h13] at odd13
  have bound93 := hL 9 3
  have bound113 := hL 11 3
  have bound133 := hL 13 3
  have last9 :
      (A 9 3=2 ∧ L 9 3=0 ∧ A 10 3=4) ∨
      (A 9 3=6 ∧ L 9 3=1 ∧ A 10 3=13) := by omega
  have last11 : A 11 3=0 ∨ A 11 3=5 := by omega
  have last13 : A 13 3=0 ∨ A 13 3=5 := by omega

  have hi103 : H 10 3=(A 10 3+1)/10 := by
    simpa only [h10] using hhigh 10 3 (by omega)
  have ev103 : A 11 3=(A 10 3+L 10 3)%10+
      (A 10 2+H 10 3)%10 :=
    heven 10 (Or.inr (Or.inl rfl)) 3 (by omega) (by omega)
  have bound103 := hL 10 3
  have d11 : A 11 3=5 := by omega
  have exact12 : A 12 3=10 ∧ L 11 3=0 := by omega
  have hi123 : H 12 3=1 := by
    have hh : H 12 3=(A 12 3+H 12 4)/10 := hhigh 12 3 (by omega)
    omega
  have ev123 : A 13 3=(A 12 3+L 12 3)%10+
      (A 12 2+H 12 3)%10 :=
    heven 12 (Or.inr (Or.inr rfl)) 3 (by omega) (by omega)
  have bound123 := hL 12 3
  have lo122 : L 12 3=(A 12 2+L 12 2)/10 := hlow 12 2 (by omega)
  have q12 : A 12 2=4 ∨ A 12 2=9 ∨ A 12 2=13 := by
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
    have hh : H 11 3=(A 11 3+H 11 4)/10 := hhigh 11 3 (by omega)
    omega
  have lo112 : L 11 3=(A 11 2+L 11 2)/10 := hlow 11 2 (by omega)
  have od112 : A 12 2=(A 11 2+L 11 2)%10+(A 11 2+H 11 3)%10 :=
    hodd 11 (Or.inr (Or.inl rfl)) 2 (by omega)
  have bound112 := hL 11 2
  have q11 : A 11 2=2 ∨ A 11 2=4 ∨ A 11 2=6 := by omega

  have lo102 : L 10 3=(A 10 2+L 10 2)/10 := hlow 10 2 (by omega)
  have q10 : A 10 2=1 ∨ A 10 2=10 := by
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
    rcases last9 with htwo | hsix
    · left
      omega
    · right
      omega

  have hi83 : H 8 3=1 := by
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
    rcases c8 with ⟨hd,hc | hc⟩ | ⟨hd,hc | hc⟩ <;> omega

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
    intro heq
    rcases pairs with ⟨hc,hb⟩ | ⟨hb,hc⟩ | ⟨hb,hc⟩
    · rcases hc with hc | hc <;> rcases hb with hb | hb <;> omega
    · rcases hc with hc | hc <;> omega
    · exact hb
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
    reverse_head_at_last (Q u) (j+3) (by rw [hlen]; omega)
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
    have hwin : frameWindow (rightFrameAt 7) (Q 7)=
        window (Q 7) (rightFrameAt 7).lowIn 0
          [5+exitCarry (Q 7) (rightFrameAt 7).lowIn] [] [5] := by
      simp only [frameWindow,hpad,fh0,fh1,fr0,fr1,ite_self]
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
  have lo80 := hlow 8 0 (by omega)
  have lo81 := hlow 8 1 (by omega)
  have lo82 := hlow 8 2 (by omega)
  have hi80 := hhigh 8 0 (by omega)
  have hi81 := hhigh 8 1 (by omega)
  have hi82 := hhigh 8 2 (by omega)
  have hi83 := hhigh 8 3 (by omega)
  have ev81 := heven 8 (Or.inl rfl) 1 (by omega) (by omega)
  have ev82 := heven 8 (Or.inl rfl) 2 (by omega) (by omega)
  have ev83 := heven 8 (Or.inl rfl) 3 (by omega) (by omega)
  have start9 : A 9 1=10 ∧ A 9 2=10 ∧ A 9 3=6 := by
    rcases hb with hb | hb <;> rcases hc with hc | hc <;> omega

  have l90 := hL 9 0
  have l91 := hL 9 1
  have l92 := hL 9 2
  have l93 := hL 9 3
  have lo90 := hlow 9 0 (by omega)
  have lo91 := hlow 9 1 (by omega)
  have lo92 := hlow 9 2 (by omega)
  have hi91 := hhigh 9 1 (by omega)
  have hi92 := hhigh 9 2 (by omega)
  have hi93 := hhigh 9 3 (by omega)
  have od90 := hodd 9 (Or.inl rfl) 0 (by omega)
  have od91 := hodd 9 (Or.inl rfl) 1 (by omega)
  have od92 := hodd 9 (Or.inl rfl) 2 (by omega)
  have od93 := hodd 9 (Or.inl rfl) 3 (by omega)
  have row10 : A 10 1=1+L 9 1 ∧ A 10 2=1 ∧ A 10 3=13 := by omega

  have l100 := hL 10 0
  have l101 := hL 10 1
  have l102 := hL 10 2
  have l103 := hL 10 3
  have lo100 := hlow 10 0 (by omega)
  have lo101 := hlow 10 1 (by omega)
  have lo102 := hlow 10 2 (by omega)
  have hi101 := hhigh 10 1 (by omega)
  have hi102 := hhigh 10 2 (by omega)
  have hi103 := hhigh 10 3 (by omega)
  have ev101 := heven 10 (Or.inr (Or.inl rfl)) 1 (by omega) (by omega)
  have ev102 := heven 10 (Or.inr (Or.inl rfl)) 2 (by omega) (by omega)
  have ev103 := heven 10 (Or.inr (Or.inl rfl)) 3 (by omega) (by omega)
  have row11 : A 11 2=2+L 9 1 ∧ A 11 3=5 := by omega

  have l111 := hL 11 1
  have l112 := hL 11 2
  have l113 := hL 11 3
  have lo111 := hlow 11 1 (by omega)
  have lo112 := hlow 11 2 (by omega)
  have hi112 := hhigh 11 2 (by omega)
  have hi113 := hhigh 11 3 (by omega)
  have od111 := hodd 11 (Or.inr (Or.inl rfl)) 1 (by omega)
  have od112 := hodd 11 (Or.inr (Or.inl rfl)) 2 (by omega)
  have od113 := hodd 11 (Or.inr (Or.inl rfl)) 3 (by omega)
  have row12 : A 12 2=4+2*L 9 1+L 11 2 ∧ A 12 3=10 := by omega

  have l121 := hL 12 1
  have l122 := hL 12 2
  have l123 := hL 12 3
  have lo121 := hlow 12 1 (by omega)
  have lo122 := hlow 12 2 (by omega)
  have hi122 := hhigh 12 2 (by omega)
  have hi123 := hhigh 12 3 (by omega)
  have ev122 := heven 12 (Or.inr (Or.inr (Or.inl rfl))) 2 (by omega) (by omega)
  have ev123 := heven 12 (Or.inr (Or.inr (Or.inl rfl))) 3 (by omega) (by omega)
  have d13 : A 13 3=5+2*L 9 1+L 11 2 := by omega

  have l132 := hL 13 2
  have l133 := hL 13 3
  have lo132 := hlow 13 2 (by omega)
  have hi133 := hhigh 13 3 (by omega)
  have od132 := hodd 13 (Or.inr (Or.inr (Or.inl rfl))) 2 (by omega)
  have od133 := hodd 13 (Or.inr (Or.inr (Or.inl rfl))) 3 (by omega)
  have l142 := hL 14 2
  have l143 := hL 14 3
  have lo142 := hlow 14 2 (by omega)
  have lo143 := hlow 14 3 (by omega)
  have hi143 := hhigh 14 3 (by omega)
  have ev143 := heven 14 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) 3
    (by omega) (by omega)
  have d13bound : 5≤A 13 3 ∧ A 13 3≤8 := by omega
  have d14shape : A 14 3=2*A 13 3+L 13 3 := by omega
  have d14bound : 10≤A 14 3 ∧ A 14 3≤17 := by omega
  have exit14 : L 14 4=1 := by omega
  have profile :
      L 9 1=0 ∧ L 11 2=0 ∧ A 10 1=1 ∧ A 11 2=2 ∧
      A 12 2=4 ∧ A 13 3=5 ∧ L 13 3=0 ∧ A 14 3=10 := by omega
  have q13small : A 13 2+L 13 2<10 := by omega
  have q13 : A 13 2=4+L 12 2+A 12 1%10 := by omega
  have q14 : A 14 2=2*A 13 2+L 13 2 := by omega
  have d15 : A 15 3=(A 14 2+L 14 2)/10+(A 14 2+1)%10 := by omega

  have l153 := hL 15 3
  have l154 := hL 15 4
  have lo153 := hlow 15 3 (by omega)
  have l162 := hL 16 2
  have l163 := hL 16 3
  have lo162 := hlow 16 2 (by omega)
  have lo163 := hlow 16 3 (by omega)
  have hi163 := hhigh 16 3 (by omega)
  have ev163 := heven 16 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) 3
    (by omega) (by omega)
  have at16 : A 16 3=10 ∧ L 15 4=0 := by omega
  have q16 : A 16 2=2*A 15 3+L 15 3 := by omega

  have l173 := hL 17 3
  have lo173 := hlow 17 3 (by omega)
  have od173 := hodd 17 (Or.inr (Or.inr (Or.inr rfl))) 3 (by omega)
  have lo183 := hlow 18 3 (by omega)
  have fiber18 := terminal_fiber 1 0 (A 18 3) (L 18 3)
    (by omega) (hA 18 3) (hL 18 3)
    (by simpa only [Nat.add_zero,lo183] using term18)
  have last18 : A 18 3=1 ∨ A 18 3=10 := by
    simpa [terminalBase] using fiber18.2
  have last17 : A 17 3=0 ∨ A 17 3=5 := by omega
  have q16cases : A 16 2=4 ∨ A 16 2=9 ∨ A 16 2=13 := by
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
  have d15cases : A 15 3=2 ∨ A 15 3=4 ∨ A 15 3=6 := by omega
  have q14cases :
      A 14 2=1 ∨ A 14 2=10 ∨ A 14 2=3 ∨ A 14 2=12 ∨
      A 14 2=5 ∨ A 14 2=14 := by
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
  have q13cases : A 13 2=5 ∨ A 13 2=6 ∨ A 13 2=7 := by omega
  have b12cases :
      A 12 1=1 ∨ A 12 1=10 ∨ A 12 1=2 ∨ A 12 1=11 ∨
      A 12 1=3 ∨ A 12 1=12 := by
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
  have b11small : A 11 1+L 11 1<10 := by omega
  have b11cases : A 11 1=1 ∨ A 11 1=5 ∨ A 11 1=6 := by omega
  have a10cases :
      A 10 0=0 ∨ A 10 0=4 ∨ A 10 0=5 ∨ A 10 0=13 ∨ A 10 0=14 := by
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
  have a9bound : A 9 0+L 9 0<10 := by omega
  have a9small : A 9 0≤8 := by
    by_contra hn
    have hh : A 9 0=9 := by omega
    omega
  have a9cases : A 9 0=1 ∨ A 9 0=2 ∨ A 9 0=6 := by omega
  have a9 : A 9 0=6 := by
    rcases hb with hb | hb <;> omega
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
    reverse_head_at_last (Q u) (j+3) (by rw [hlen]; omega)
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
      rw [hhighEnd]
      rfl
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
    have hwin : frameWindow (rightFrameAt 15) (Q 15)=
        window (Q 15) (rightFrameAt 15).lowIn 0
          [5+exitCarry (Q 15) (rightFrameAt 15).lowIn] [] [5] := by
      simp only [frameWindow,hpad,fh0,fh1,fr0,fr1,ite_self]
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
