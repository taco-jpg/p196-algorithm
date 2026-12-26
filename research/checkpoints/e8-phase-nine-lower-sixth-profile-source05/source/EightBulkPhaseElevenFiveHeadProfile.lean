import P196.NeutralNineCap.EightBulkPhaseNineCarryRefinement

/-! A correlated head/entering-carry restriction on the SAME complete
positive 304*k return. The phase-eleven last three cap cells are [5,2,5].
Both genuine phase-seventeen terminal branches are retained. The proof
reuses the existing crop15 and terminal16/18/20 suppliers; it does not
choose an independent carry or assume a clock or adjacent equality.

SOURCE ONLY. The imported repaired provider, Carry05 and this consumer
remain pending native acceptance in a compatible context.
-/
namespace NeutralNineCap.EightBulkPhaseElevenFiveHeadProfile

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkEvenTerminalBoundary
open NeutralNineCap.EightBulkWidthTwoScalarObstruction
open NeutralNineCap.EightBulkPhaseElevenTailRestriction
open NeutralNineCap.EightBulkPhaseNineCarryRefinement

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

macro "existingFiveHeadPenultTwenty" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhaseNineCarryRefinement
    `NeutralNineCap.EightBulkPhaseNineCarryRefinement.phase_seventeen_penult_twenty_fiber))

/-- Necessary correlated alternatives for the fourth-last phase-eleven
coefficient and its genuine entering carry. No alternative is asserted
to occur in a physical return. -/
def FiveHeadProfile (a l : Nat) : Prop :=
  (l=0 ∧ (a=3 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=11 ∨ a=13 ∨ a=15 ∨ a=18)) ∨
  (l=1 ∧ (a=0 ∨ a=1 ∨ a=2 ∨ a=4 ∨ a=7 ∨ a=10 ∨ a=13 ∨ a=15 ∨ a=17))

private theorem cropped_two_branches
    (eta tau beta d p : Nat)
    (he : eta≤1) (ht : tau≤1) (hb : beta≤1)
    (hd : d=2+2*eta+tau)
    (hp : p=(d+beta)%10+d%10)
    (hf : p=4 ∨ p=9 ∨ p=13) :
    (eta=0 ∧ tau=0 ∧ beta=0 ∧ p=4) ∨
    (eta=1 ∧ tau=0 ∧ beta=1 ∧ p=9) := by
  have hd5 : d≤5 := by omega
  have linear : p=2*d+beta := by omega
  rcases hf with h4 | h9 | h13 <;> omega

private theorem zero_branch_middle_fiber
    (C zeta D u gamma r : Nat)
    (hz : zeta≤1) (hD : D≤18) (hu : u≤1) (hg : gamma≤1)
    (hcarry : (C+zeta)/10=0)
    (himage : D=(C+zeta)%10+C%10)
    (hnext : gamma=(D+u)/10)
    (hr : r=(4+gamma)%10+D%10)
    (hf : r=0 ∨ r=2 ∨ r=5 ∨ r=7) :
    C=0 ∨ C=1 ∨ C=5 ∨ C=6 := by
  have small : C+zeta<10 := by omega
  have image : D=2*C+zeta := by omega
  have values : D=1 ∨ D=3 ∨ D=10 ∨ D=12 := by
    by_cases hd : D<10
    · rcases hf with h0 | h2 | h5 | h7 <;> omega
    · rcases hf with h0 | h2 | h5 | h7 <;> omega
  rcases values with h1 | h3 | h10 | h12 <;> omega

private theorem one_branch_middle_fiber
    (C zeta D r : Nat)
    (hC : C≤12) (hz : zeta≤1)
    (hcarry : (C+zeta)/10=1)
    (himage : D=(C+zeta)%10+C%10)
    (hr : r=9+(D+1)%10)
    (hf : r=10 ∨ r=12 ∨ r=15 ∨ r=17) :
    C=10 ∨ C=11 ∨ C=12 := by
  have lower : 9≤C := by omega
  have notNine : C≠9 := by
    intro h9
    have trace : zeta=1 ∧ D=9 ∧ r=9 := by omega
    rcases hf with h10 | h12 | h15 | h17 <;> omega
  omega

private theorem zero_branch_backtrack
    (a l B b z rho x sigma C : Nat)
    (ha : a≤18) (hl : l≤1) (hB : B≤18) (hb : b≤1)
    (hr : rho≤1) (hx : x≤18) (hs : sigma≤1)
    (hin : (a+l)/10=0)
    (hBimage : B=(a+l)%10+a%10)
    (hz : z=(B+b)/10+(B+1)%10)
    (hcut : (z+rho)/10=0)
    (hximage : x=(z+rho)%10+z%10)
    (hCimage : C=(x+sigma)/10+(x+1)%10)
    (hf : C=0 ∨ C=1 ∨ C=5 ∨ C=6) :
    FiveHeadProfile a l := by
  have xs : x=0 ∨ x=4 ∨ x=5 ∨ x=9 ∨ x=13 ∨ x=14 := by
    rcases hf with h0 | h1 | h5 | h6
    · have ff := terminal_fiber 0 1 x sigma (by omega) hx hs (by omega)
      have xx : x=0 ∨ x=9 := by simpa [terminalBase] using ff.2
      omega
    · have ff := terminal_fiber 1 1 x sigma (by omega) hx hs (by omega)
      have xx : x=0 ∨ x=9 := by simpa [terminalBase] using ff.2
      omega
    · have ff := terminal_fiber 5 1 x sigma (by omega) hx hs (by omega)
      have xx : x=4 ∨ x=13 := by simpa [terminalBase] using ff.2
      omega
    · have ff := terminal_fiber 6 1 x sigma (by omega) hx hs (by omega)
      have xx : x=5 ∨ x=14 := by simpa [terminalBase] using ff.2
      omega
  have zsmall : z+rho<10 := by omega
  have xlinear : x=2*z+rho := by omega
  have zs : z=0 ∨ z=2 ∨ z=4 ∨ z=6 ∨ z=7 := by
    rcases xs with h0 | h4 | h5 | h9 | h13 | h14 <;> omega
  have Bs : B=1 ∨ B=3 ∨ B=5 ∨ B=6 ∨ B=9 ∨
      B=10 ∨ B=12 ∨ B=14 ∨ B=15 := by
    rcases zs with h0 | h2 | h4 | h6 | h7
    · have ff := terminal_fiber 0 1 B b (by omega) hB hb (by omega)
      have xx : B=0 ∨ B=9 := by simpa [terminalBase] using ff.2
      omega
    · have ff := terminal_fiber 2 1 B b (by omega) hB hb (by omega)
      have xx : B=1 ∨ B=10 := by simpa [terminalBase] using ff.2
      omega
    · have ff := terminal_fiber 4 1 B b (by omega) hB hb (by omega)
      have xx : B=3 ∨ B=12 := by simpa [terminalBase] using ff.2
      omega
    · have ff := terminal_fiber 6 1 B b (by omega) hB hb (by omega)
      have xx : B=5 ∨ B=14 := by simpa [terminalBase] using ff.2
      omega
    · have ff := terminal_fiber 7 1 B b (by omega) hB hb (by omega)
      have xx : B=6 ∨ B=15 := by simpa [terminalBase] using ff.2
      omega
  have asmall : a+l<10 := by omega
  have Blinear : B=2*a+l := by omega
  unfold FiveHeadProfile
  rcases Bs with h1 | h3 | h5 | h6 | h9 | h10 | h12 | h14 | h15 <;> omega

private theorem one_branch_backtrack
    (a l B b z rho x sigma C : Nat)
    (ha : a≤18) (hl : l≤1) (hB : B≤18) (hb : b≤1)
    (hr : rho≤1) (hx : x≤18) (hs : sigma≤1)
    (hin : (a+l)/10=1)
    (hBimage : B=(a+l)%10+a%10)
    (hz : z=1+(B+b)/10+(B+1)%10)
    (hcut : (z+rho)/10=0)
    (hximage : x=(z+rho)%10+z%10)
    (hCimage : C=2+(x+sigma)/10+(x+1)%10)
    (hf : C=10 ∨ C=11 ∨ C=12) :
    FiveHeadProfile a l := by
  have xs : x=7 ∨ x=8 ∨ x=16 ∨ x=17 ∨ x=18 := by
    rcases hf with h10 | h11 | h12
    · have ff := terminal_fiber 8 1 x sigma (by omega) hx hs (by omega)
      have xx : x=7 ∨ x=16 := by simpa [terminalBase] using ff.2
      omega
    · have ff := terminal_fiber 9 1 x sigma (by omega) hx hs (by omega)
      have xx : x=8 ∨ x=17 := by simpa [terminalBase] using ff.2
      omega
    · have ff := terminal_fiber 10 1 x sigma (by omega) hx hs (by omega)
      have xx : x=9 ∨ x=18 := by simpa [terminalBase] using ff.2
      omega
  have zsmall : z+rho<10 := by omega
  have xlinear : x=2*z+rho := by omega
  have zs : z=3 ∨ z=4 ∨ z=8 ∨ z=9 := by
    rcases xs with h7 | h8 | h16 | h17 | h18 <;> omega
  have Bs : B=1 ∨ B=2 ∨ B=6 ∨ B=7 ∨ B=10 ∨ B=11 ∨ B=15 ∨ B=16 := by
    rcases zs with h3 | h4 | h8 | h9
    · have ff := terminal_fiber 2 1 B b (by omega) hB hb (by omega)
      have xx : B=1 ∨ B=10 := by simpa [terminalBase] using ff.2
      omega
    · have ff := terminal_fiber 3 1 B b (by omega) hB hb (by omega)
      have xx : B=2 ∨ B=11 := by simpa [terminalBase] using ff.2
      omega
    · have ff := terminal_fiber 7 1 B b (by omega) hB hb (by omega)
      have xx : B=6 ∨ B=15 := by simpa [terminalBase] using ff.2
      omega
    · have ff := terminal_fiber 8 1 B b (by omega) hB hb (by omega)
      have xx : B=7 ∨ B=16 := by simpa [terminalBase] using ff.2
      omega
  have lower : 10≤a := by
    apply Classical.byContradiction
    intro hn
    have trace : a=9 ∧ l=1 ∧ B=9 := by omega
    rcases Bs with h1 | h2 | h6 | h7 | h10 | h11 | h15 | h16 <;> omega
  have Blinear : B+20=2*a+l := by omega
  unfold FiveHeadProfile
  rcases Bs with h1 | h2 | h6 | h7 | h10 | h11 | h15 | h16 <;> omega

/-- The eta=0, terminal17=5 branch retains the actual phase-thirteen inlet.
This is a consequence of the existing temporal fiber, not a chosen carry. -/
private theorem three_head_zero_trace
    (B b z rho x sigma C : Nat)
    (hb : b≤1) (hr : rho≤1) (hs : sigma≤1)
    (hB : B=6)
    (hz : z=(B+b)/10+(B+1)%10)
    (hx : x=(z+rho)%10+z%10)
    (hC : C=(x+sigma)/10+(x+1)%10)
    (hf : C=0 ∨ C=1 ∨ C=5 ∨ C=6) :
    rho=0 := by
  have hz7 : z=7 := by omega
  have hx14 : x=14+rho := by omega
  have hC6 : C=6+rho := by omega
  rcases hf with h0 | h1 | h5 | h6 <;> omega

/-- A necessary actual fifth-cell/inlet profile when the phase-eleven
right tail is [Y,7,5,2,5]. No alternative is asserted to occur. -/
def SevenHeadFifthProfile (Y t l : Nat) : Prop :=
  (l=0 ∧ (Y=2 ∨ Y=3 ∨ Y=6 ∨ Y=7 ∨ Y=8 ∨ Y=9) ∧
    (Y=6 → t=1) ∧ (Y=8 ∨ Y=9 → t=0)) ∨
  (l=1 ∧ ((Y=9 ∧ t=1) ∨ (Y=10 ∧ t=0) ∨ (Y=14 ∧ t=1)))


private theorem seven_head_zero_geometry
    (l B b z rho x sigma C : Nat)
    (hl : l≤1) (hb : b≤1) (hr : rho≤1) (hs : sigma≤1)
    (hB : B=(7+l)%10+7%10)
    (hz : z=(B+b)/10+(B+1)%10)
    (hx : x=(z+rho)%10+z%10)
    (hC : C=(x+sigma)/10+(x+1)%10)
    (hf : C=0 ∨ C=1 ∨ C=5 ∨ C=6) :
    rho+l=1 ∧ C=5+l := by
  have B14 : B=14+l := by omega
  have z6 : z=6+l := by omega
  have x12 : x=12+2*l+rho := by omega
  have C4 : C=4+2*l+rho := by omega
  rcases hf with h0 | h1 | h5 | h6 <;> omega

private theorem five_six_middle_inlet_zero
    (C zeta D u gamma r : Nat)
    (hz : zeta≤1) (hu : u≤1)
    (hC : C=5 ∨ C=6)
    (himage : D=(C+zeta)%10+C%10)
    (hnext : gamma=(D+u)/10)
    (hr : r=(4+gamma)%10+D%10)
    (hf : r=0 ∨ r=2 ∨ r=5 ∨ r=7) :
    zeta=0 := by
  rcases hC with h5 | h6
  · have D10 : D=10+zeta := by omega
    have g1 : gamma=1 := by omega
    have r5 : r=5+zeta := by omega
    rcases hf with h0 | h2 | h5 | h7 <;> omega
  · have D12 : D=12+zeta := by omega
    have g1 : gamma=1 := by omega
    have r7 : r=7+zeta := by omega
    rcases hf with h0 | h2 | h5 | h7 <;> omega


/-- The actual eta=1 branch first supplies the cut at phase thirteen.
Only then is its coefficient update linearized. The phase-twenty fiber
transports the phase-eleven inlet to the phase-fifteen second-last inlet. -/
private theorem thirteen_head_one_geometry
    (l B b z rho x sigma C zeta D r : Nat)
    (hl : l≤1) (hb : b≤1) (hrho : rho≤1) (hs : sigma≤1) (hzeta : zeta≤1)
    (hB : B=(13+l)%10+13%10)
    (hz : z=1+(B+b)/10+(B+1)%10)
    (hcut : (z+rho)/10=0)
    (hx : x=(z+rho)%10+z%10)
    (hC : C=2+(x+sigma)/10+(x+1)%10)
    (hD : D=(C+zeta)%10+C%10)
    (hr : r=9+(D+1)%10)
    (hf : r=10 ∨ r=12 ∨ r=15 ∨ r=17) :
    rho+l≤1 ∧ zeta=l := by
  have Bsix : B=6+l := by omega
  have zeight : z=8+l := by omega
  have actualCut : z+rho<10 := by omega
  have correlated : rho+l≤1 := by omega
  have xlinear : x=16+2*l+rho := by omega
  have Clinear : C=10+2*l+rho := by omega
  have Dlinear : D=4*l+2*rho+zeta := by omega
  have rlinear : r=10+4*l+2*rho+zeta := by omega
  refine ⟨correlated,?_⟩
  rcases hf with h10 | h12 | h15 | h17 <;> omega

/-- Necessary actual fifth-cell/inlet alternatives for the SAME tail
[Y,13,5,2,5]. These are restrictions, not existence assertions. -/
def ThirteenHeadFifthProfile (Y t l : Nat) : Prop :=
  (l=0 ∧
    ((Y=1 ∧ t=0) ∨ (Y=1 ∧ t=1) ∨ (Y=3 ∧ t=1) ∨
     (Y=4 ∧ t=0) ∨ (Y=5 ∧ t=1) ∨ (Y=6 ∧ t=0) ∨
     (Y=8 ∧ t=0) ∨ (Y=8 ∧ t=1) ∨ (Y=9 ∧ t=0))) ∨
  (l=1 ∧
    ((Y=9 ∧ t=1) ∨ (Y=10 ∧ t=0) ∨ (Y=10 ∧ t=1) ∨
     (Y=14 ∧ t=1) ∨ (Y=15 ∧ t=0)))

private theorem phase_eleven_five_trace_scalar
    (A L H : Nat → Nat → Nat)
    (hA : ∀ u i, A u i≤18) (hL : ∀ u i, L u i≤1)
    (hlow : ∀ u i, i≤3 → L u (i+1)=(A u i+L u i)/10)
    (hhigh : ∀ u i, i≤3 → H u i=(A u i+H u (i+1))/10)
    (h11 : H 11 4=0) (h12 : H 12 4=1) (h13 : H 13 4=0)
    (h14 : H 14 4=0) (h15 : H 15 4=0)
    (h16 : H 16 4=1) (h17 : H 17 4=0)
    (h18 : H 18 4=0) (h19 : H 19 4=0)
    (hodd : ∀ u, u=11 ∨ u=13 ∨ u=17 ∨ u=19 → ∀ i, i≤3 →
      A (u+1) i=(A u i+L u i)%10+(A u i+H u (i+1))%10)
    (heven : ∀ u, u=12 ∨ u=14 ∨ u=16 ∨ u=18 → ∀ i, 1≤i → i≤3 →
      A (u+1) i=(A u i+L u i)%10+(A u (i-1)+H u i)%10)
    (hb5 : A 11 1=5) (hc : A 11 2=2) (hd : A 11 3=5)
    (raw16 : A 16 3=10+L 15 4)
    (crop15last : A 16 2=(A 15 3+L 15 3)%10+A 15 3%10)
    (crop15middle : A 16 1=
      (A 15 2+L 15 2)%10+(A 15 2+H 15 3)%10)
    (term16 : 2=L 16 4+(A 16 3+1)%10)
    (term18 : 1=L 18 4+A 18 3%10)
    (exit17 : L 17 4=0)
    (term20 : 5=L 20 4+(A 20 3+1)%10) (exit19 : L 19 4=0) :
    FiveHeadProfile (A 11 0) (L 11 0) ∧
      (A 11 0=3 → L 11 0=0 → L 13 1=0) ∧
      (A 11 0=7 → L 13 1+L 11 0=1 ∧ L 15 2=0) ∧
      (A 11 0=13 → L 13 1+L 11 0≤1 ∧ L 15 2=L 11 0) := by
  have lo110 : L 11 1=(A 11 0+L 11 0)/10 := hlow 11 0 (by omega)
  have lo111 : L 11 2=(A 11 1+L 11 1)/10 := hlow 11 1 (by omega)
  have lo112 : L 11 3=(A 11 2+L 11 2)/10 := hlow 11 2 (by omega)
  have lo120 : L 12 1=(A 12 0+L 12 0)/10 := hlow 12 0 (by omega)
  have lo121 : L 12 2=(A 12 1+L 12 1)/10 := hlow 12 1 (by omega)
  have lo122 : L 12 3=(A 12 2+L 12 2)/10 := hlow 12 2 (by omega)
  have lo131 : L 13 2=(A 13 1+L 13 1)/10 := hlow 13 1 (by omega)
  have lo132 : L 13 3=(A 13 2+L 13 2)/10 := hlow 13 2 (by omega)
  have lo141 : L 14 2=(A 14 1+L 14 1)/10 := hlow 14 1 (by omega)
  have lo142 : L 14 3=(A 14 2+L 14 2)/10 := hlow 14 2 (by omega)
  have lo152 : L 15 3=(A 15 2+L 15 2)/10 := hlow 15 2 (by omega)
  have lo161 : L 16 2=(A 16 1+L 16 1)/10 := hlow 16 1 (by omega)
  have lo162 : L 16 3=(A 16 2+L 16 2)/10 := hlow 16 2 (by omega)
  have lo163 : L 16 4=(A 16 3+L 16 3)/10 := hlow 16 3 (by omega)
  have hi111 : H 11 1=(A 11 1+H 11 2)/10 := hhigh 11 1 (by omega)
  have hi112 : H 11 2=(A 11 2+H 11 3)/10 := hhigh 11 2 (by omega)
  have hi113 : H 11 3=(A 11 3+H 11 4)/10 := hhigh 11 3 (by omega)
  have hi121 : H 12 1=(A 12 1+H 12 2)/10 := hhigh 12 1 (by omega)
  have hi122 : H 12 2=(A 12 2+H 12 3)/10 := hhigh 12 2 (by omega)
  have hi123 : H 12 3=(A 12 3+H 12 4)/10 := hhigh 12 3 (by omega)
  have hi132 : H 13 2=(A 13 2+H 13 3)/10 := hhigh 13 2 (by omega)
  have hi133 : H 13 3=(A 13 3+H 13 4)/10 := hhigh 13 3 (by omega)
  have hi142 : H 14 2=(A 14 2+H 14 3)/10 := hhigh 14 2 (by omega)
  have hi143 : H 14 3=(A 14 3+H 14 4)/10 := hhigh 14 3 (by omega)
  have hi153 : H 15 3=(A 15 3+H 15 4)/10 := hhigh 15 3 (by omega)
  have hi162 : H 16 2=(A 16 2+H 16 3)/10 := hhigh 16 2 (by omega)
  have hi163 : H 16 3=(A 16 3+H 16 4)/10 := hhigh 16 3 (by omega)
  have odd110 : A 12 0=(A 11 0+L 11 0)%10+(A 11 0+H 11 1)%10 := hodd 11 (by omega) 0 (by omega)
  have odd111 : A 12 1=(A 11 1+L 11 1)%10+(A 11 1+H 11 2)%10 := hodd 11 (by omega) 1 (by omega)
  have odd112 : A 12 2=(A 11 2+L 11 2)%10+(A 11 2+H 11 3)%10 := hodd 11 (by omega) 2 (by omega)
  have odd113 : A 12 3=(A 11 3+L 11 3)%10+(A 11 3+H 11 4)%10 := hodd 11 (by omega) 3 (by omega)
  have odd131 : A 14 1=(A 13 1+L 13 1)%10+(A 13 1+H 13 2)%10 := hodd 13 (by omega) 1 (by omega)
  have odd132 : A 14 2=(A 13 2+L 13 2)%10+(A 13 2+H 13 3)%10 := hodd 13 (by omega) 2 (by omega)
  have odd133 : A 14 3=(A 13 3+L 13 3)%10+(A 13 3+H 13 4)%10 := hodd 13 (by omega) 3 (by omega)
  have odd172 : A 18 2=(A 17 2+L 17 2)%10+(A 17 2+H 17 3)%10 := hodd 17 (by omega) 2 (by omega)
  have odd173 : A 18 3=(A 17 3+L 17 3)%10+(A 17 3+H 17 4)%10 := hodd 17 (by omega) 3 (by omega)
  have odd193 : A 20 3=(A 19 3+L 19 3)%10+(A 19 3+H 19 4)%10 := hodd 19 (by omega) 3 (by omega)
  have even121 : A 13 1=(A 12 1+L 12 1)%10+(A 12 0+H 12 1)%10 := heven 12 (by omega) 1 (by omega) (by omega)
  have even122 : A 13 2=(A 12 2+L 12 2)%10+(A 12 1+H 12 2)%10 := heven 12 (by omega) 2 (by omega) (by omega)
  have even123 : A 13 3=(A 12 3+L 12 3)%10+(A 12 2+H 12 3)%10 := heven 12 (by omega) 3 (by omega) (by omega)
  have even142 : A 15 2=(A 14 2+L 14 2)%10+(A 14 1+H 14 2)%10 := heven 14 (by omega) 2 (by omega) (by omega)
  have even143 : A 15 3=(A 14 3+L 14 3)%10+(A 14 2+H 14 3)%10 := heven 14 (by omega) 3 (by omega) (by omega)
  have even162 : A 17 2=(A 16 2+L 16 2)%10+(A 16 1+H 16 2)%10 := heven 16 (by omega) 2 (by omega) (by omega)
  have even163 : A 17 3=(A 16 3+L 16 3)%10+(A 16 2+H 16 3)%10 := heven 16 (by omega) 3 (by omega) (by omega)
  have even183 : A 19 3=(A 18 3+L 18 3)%10+(A 18 2+H 18 3)%10 := heven 18 (by omega) 3 (by omega) (by omega)
  have bit111 : L 11 1≤1 := hL 11 1
  have bit121 : L 12 1≤1 := hL 12 1
  have bit132 : L 13 2≤1 := hL 13 2
  have bit142 : L 14 2≤1 := hL 14 2
  have bit152 : L 15 2≤1 := hL 15 2
  have bit153 : L 15 3≤1 := hL 15 3
  have bit161 : L 16 1≤1 := hL 16 1
  have bit162 : L 16 2≤1 := hL 16 2
  have high11 : H 11 1=0 ∧ H 11 2=0 ∧ H 11 3=0 := by
    clear hA hL hlow hhigh h12 h13 h14 h15 h16 h17 h18 h19
    clear hodd heven raw16 crop15last crop15middle term16 term18 exit17 term20 exit19 lo110 lo111
    clear lo112 lo120 lo121 lo122 lo131 lo132 lo141 lo142 lo152 lo161 lo162 lo163
    clear hi121 hi122 hi123 hi132 hi133 hi142 hi143 hi153 hi162 hi163 odd110 odd111
    clear odd112 odd113 odd131 odd132 odd133 odd172 odd173 odd193 even121 even122 even123 even142
    clear even143 even162 even163 even183 bit111 bit121 bit132 bit142 bit152 bit153 bit161 bit162
    omega
  have low11 : L 11 2=0 ∧ L 11 3=0 := by
    clear hA hL hlow hhigh h11 h12 h13 h14 h15 h16 h17 h18
    clear h19 hodd heven hd raw16 crop15last crop15middle term16 term18 exit17 term20 exit19
    clear lo110 lo120 lo121 lo122 lo131 lo132 lo141 lo142 lo152 lo161 lo162 lo163
    clear hi111 hi112 hi113 hi121 hi122 hi123 hi132 hi133 hi142 hi143 hi153 hi162
    clear hi163 odd110 odd111 odd112 odd113 odd131 odd132 odd133 odd172 odd173 odd193 even121
    clear even122 even123 even142 even143 even162 even163 even183 bit121 bit132 bit142 bit152 bit153
    clear bit161 bit162 high11
    omega
  have row12 : A 12 0=(A 11 0+L 11 0)%10+A 11 0%10 ∧
      A 12 1=10+L 11 1 ∧ A 12 2=4 ∧ A 12 3=10 := by
    clear hA hL hlow hhigh h12 h13 h14 h15 h16 h17 h18 h19
    clear hodd heven raw16 crop15last crop15middle term16 term18 exit17 term20 exit19 lo110 lo111
    clear lo112 lo120 lo121 lo122 lo131 lo132 lo141 lo142 lo152 lo161 lo162 lo163
    clear hi111 hi112 hi113 hi121 hi122 hi123 hi132 hi133 hi142 hi143 hi153 hi162
    clear hi163 odd131 odd132 odd133 odd172 odd173 odd193 even121 even122 even123 even142 even143
    clear even162 even163 even183 bit121 bit132 bit142 bit152 bit153 bit161 bit162
    omega
  have high12 : H 12 1=1 ∧ H 12 2=0 ∧ H 12 3=1 := by
    clear hA hL hlow hhigh h11 h13 h14 h15 h16 h17 h18 h19
    clear hodd heven hb5 hc hd raw16 crop15last crop15middle term16 term18 exit17 term20
    clear exit19 lo110 lo111 lo112 lo120 lo121 lo122 lo131 lo132 lo141 lo142 lo152
    clear lo161 lo162 lo163 hi111 hi112 hi113 hi132 hi133 hi142 hi143 hi153 hi162
    clear hi163 odd110 odd111 odd112 odd113 odd131 odd132 odd133 odd172 odd173 odd193 even121
    clear even122 even123 even142 even143 even162 even163 even183 bit121 bit132 bit142 bit152 bit153
    clear bit161 bit162 high11 low11
    omega
  have low12 : L 12 2=1 ∧ L 12 3=0 := by
    clear hA hL hlow hhigh h11 h12 h13 h14 h15 h16 h17 h18
    clear h19 hodd heven hb5 hc hd raw16 crop15last crop15middle term16 term18 exit17
    clear term20 exit19 lo110 lo111 lo112 lo120 lo131 lo132 lo141 lo142 lo152 lo161
    clear lo162 lo163 hi111 hi112 hi113 hi121 hi122 hi123 hi132 hi133 hi142 hi143
    clear hi153 hi162 hi163 odd110 odd111 odd112 odd113 odd131 odd132 odd133 odd172 odd173
    clear odd193 even121 even122 even123 even142 even143 even162 even163 even183 bit132 bit142 bit152
    clear bit153 bit161 bit162 high11 low11 high12
    omega
  have row13 : A 13 1=L 11 1+L 12 1+(A 12 0+1)%10 ∧
      A 13 2=5+L 11 1 ∧ A 13 3=5 := by
    clear hA hL hlow hhigh h11 h12 h13 h14 h15 h16 h17 h18
    clear h19 hodd heven hb5 hc hd raw16 crop15last crop15middle term16 term18 exit17
    clear term20 exit19 lo110 lo111 lo112 lo120 lo121 lo122 lo131 lo132 lo141 lo142
    clear lo152 lo161 lo162 lo163 hi111 hi112 hi113 hi121 hi122 hi123 hi132 hi133
    clear hi142 hi143 hi153 hi162 hi163 odd110 odd111 odd112 odd113 odd131 odd132 odd133
    clear odd172 odd173 odd193 even142 even143 even162 even163 even183 bit132 bit142 bit152 bit153
    clear bit161 bit162 high11 low11
    omega
  have high13 : H 13 2=0 ∧ H 13 3=0 := by
    clear hA hL hlow hhigh h11 h12 h14 h15 h16 h17 h18 h19
    clear hodd heven hb5 hc hd raw16 crop15last crop15middle term16 term18 exit17 term20
    clear exit19 lo110 lo111 lo112 lo120 lo121 lo122 lo131 lo132 lo141 lo142 lo152
    clear lo161 lo162 lo163 hi111 hi112 hi113 hi121 hi122 hi123 hi142 hi143 hi153
    clear hi162 hi163 odd110 odd111 odd112 odd113 odd131 odd132 odd133 odd172 odd173 odd193
    clear even121 even122 even123 even142 even143 even162 even163 even183 bit121 bit132 bit142 bit152
    clear bit153 bit161 bit162 high11 low11 row12 high12 low12
    omega
  have low13 : L 13 3=0 := by
    clear hA hL hlow hhigh h11 h12 h13 h14 h15 h16 h17 h18
    clear h19 hodd heven hb5 hc hd raw16 crop15last crop15middle term16 term18 exit17
    clear term20 exit19 lo110 lo111 lo112 lo120 lo121 lo122 lo131 lo141 lo142 lo152
    clear lo161 lo162 lo163 hi111 hi112 hi113 hi121 hi122 hi123 hi132 hi133 hi142
    clear hi143 hi153 hi162 hi163 odd110 odd111 odd112 odd113 odd131 odd132 odd133 odd172
    clear odd173 odd193 even121 even122 even123 even142 even143 even162 even163 even183 bit121 bit142
    clear bit152 bit153 bit161 bit162 high11 low11 row12 high12 low12 high13
    omega
  have row14 : A 14 1=(A 13 1+L 13 1)%10+A 13 1%10 ∧
      A 14 2=10+2*L 11 1+L 13 2 ∧ A 14 3=10 := by
    clear hA hL hlow hhigh h11 h12 h14 h15 h16 h17 h18 h19
    clear hodd heven hb5 hc hd raw16 crop15last crop15middle term16 term18 exit17 term20
    clear exit19 lo110 lo111 lo112 lo120 lo121 lo122 lo131 lo132 lo141 lo142 lo152
    clear lo161 lo162 lo163 hi111 hi112 hi113 hi121 hi122 hi123 hi132 hi133 hi142
    clear hi143 hi153 hi162 hi163 odd110 odd111 odd112 odd113 odd172 odd173 odd193 even121
    clear even122 even123 even142 even143 even162 even163 even183 bit121 bit142 bit152 bit153 bit161
    clear bit162 high11 low11 row12 high12 low12
    omega
  have high14 : H 14 2=1 ∧ H 14 3=1 := by
    clear hA hL hlow hhigh h11 h12 h13 h15 h16 h17 h18 h19
    clear hodd heven hb5 hc hd raw16 crop15last crop15middle term16 term18 exit17 term20
    clear exit19 lo110 lo111 lo112 lo120 lo121 lo122 lo131 lo132 lo141 lo142 lo152
    clear lo161 lo162 lo163 hi111 hi112 hi113 hi121 hi122 hi123 hi132 hi133 hi153
    clear hi162 hi163 odd110 odd111 odd112 odd113 odd131 odd132 odd133 odd172 odd173 odd193
    clear even121 even122 even123 even142 even143 even162 even163 even183 bit121 bit142 bit152 bit153
    clear bit161 bit162 high11 low11 row12 high12 low12 row13 high13 low13
    omega
  have low14 : L 14 3=1 := by
    clear hA hL hlow hhigh h11 h12 h13 h14 h15 h16 h17 h18
    clear h19 hodd heven hb5 hc hd raw16 crop15last crop15middle term16 term18 exit17
    clear term20 exit19 lo110 lo111 lo112 lo120 lo121 lo122 lo131 lo132 lo141 lo152
    clear lo161 lo162 lo163 hi111 hi112 hi113 hi121 hi122 hi123 hi132 hi133 hi142
    clear hi143 hi153 hi162 hi163 odd110 odd111 odd112 odd113 odd131 odd132 odd133 odd172
    clear odd173 odd193 even121 even122 even123 even142 even143 even162 even163 even183 bit121 bit152
    clear bit153 bit161 bit162 high11 low11 row12 high12 low12 row13 high13 low13 high14
    omega
  have row15 : A 15 2=2*L 11 1+L 13 2+L 14 2+(A 14 1+1)%10 ∧
      A 15 3=2+2*L 11 1+L 13 2 := by
    clear hA hL hlow hhigh h11 h12 h13 h14 h15 h16 h17 h18
    clear h19 hodd heven hb5 hc hd raw16 crop15last crop15middle term16 term18 exit17
    clear term20 exit19 lo110 lo111 lo112 lo120 lo121 lo122 lo131 lo132 lo141 lo142
    clear lo152 lo161 lo162 lo163 hi111 hi112 hi113 hi121 hi122 hi123 hi132 hi133
    clear hi142 hi143 hi153 hi162 hi163 odd110 odd111 odd112 odd113 odd131 odd132 odd133
    clear odd172 odd173 odd193 even121 even122 even123 even162 even163 even183 bit121 bit152 bit153
    clear bit161 bit162 high11 low11 row12 high12 low12 row13 high13 low13
    omega
  have last15small : A 15 3≤5 := by
    clear hA hL hlow hhigh h11 h12 h13 h14 h15 h16 h17 h18
    clear h19 hodd heven hb5 hc hd raw16 crop15last crop15middle term16 term18 exit17
    clear term20 exit19 lo110 lo111 lo112 lo120 lo121 lo122 lo131 lo132 lo141 lo142
    clear lo152 lo161 lo162 lo163 hi111 hi112 hi113 hi121 hi122 hi123 hi132 hi133
    clear hi142 hi143 hi153 hi162 hi163 odd110 odd111 odd112 odd113 odd131 odd132 odd133
    clear odd172 odd173 odd193 even121 even122 even123 even142 even143 even162 even163 even183 bit121
    clear bit142 bit152 bit153 bit161 bit162 high11 low11 row12 high12 low12 row13 high13
    clear low13 row14 high14 low14
    omega
  have high15 : H 15 3=0 := by
    clear hA hL hlow hhigh h11 h12 h13 h14 h16 h17 h18 h19
    clear hodd heven hb5 hc hd raw16 crop15last crop15middle term16 term18 exit17 term20
    clear exit19 lo110 lo111 lo112 lo120 lo121 lo122 lo131 lo132 lo141 lo142 lo152
    clear lo161 lo162 lo163 hi111 hi112 hi113 hi121 hi122 hi123 hi132 hi133 hi142
    clear hi143 hi162 hi163 odd110 odd111 odd112 odd113 odd131 odd132 odd133 odd172 odd173
    clear odd193 even121 even122 even123 even142 even143 even162 even163 even183 bit111 bit121 bit132
    clear bit142 bit152 bit153 bit161 bit162 high11 low11 row12 high12 low12 row13 high13
    clear low13 row14 high14 low14 row15
    omega
  have middle16 : A 16 1=(A 15 2+L 15 2)%10+A 15 2%10 := by
    clear hA hL hlow hhigh h11 h12 h13 h14 h15 h16 h17 h18
    clear h19 hodd heven hb5 hc hd raw16 crop15last term16 term18 exit17 term20
    clear exit19 lo110 lo111 lo112 lo120 lo121 lo122 lo131 lo132 lo141 lo142 lo152
    clear lo161 lo162 lo163 hi111 hi112 hi113 hi121 hi122 hi123 hi132 hi133 hi142
    clear hi143 hi153 hi162 hi163 odd110 odd111 odd112 odd113 odd131 odd132 odd133 odd172
    clear odd173 odd193 even121 even122 even123 even142 even143 even162 even163 even183 bit111 bit121
    clear bit132 bit142 bit152 bit153 bit161 bit162 high11 low11 row12 high12 low12 row13
    clear high13 low13 row14 high14 low14 row15 last15small
    omega
  have bit163 : L 16 3≤1 := hL 16 3
  have late := existingPhaseNineRefinementLateFibers A L H hA hL hlow hhigh
    h16 h17 even163 odd173 raw16 term16 term18 exit17
  have penult20 := existingFiveHeadPenultTwenty A L H hA hL hlow hhigh
    h17 h18 h19 odd172 odd173 even183 odd193 term20 exit19 late.2.2.1
  have high16last : H 16 3=1 := by
    clear hA hL hlow hhigh h11 h12 h13 h14 h15 h17 h18 h19
    clear hodd heven hb5 hc hd raw16 crop15last crop15middle term16 term18 exit17 term20
    clear exit19 lo110 lo111 lo112 lo120 lo121 lo122 lo131 lo132 lo141 lo142 lo152
    clear lo161 lo162 lo163 hi111 hi112 hi113 hi121 hi122 hi123 hi132 hi133 hi142
    clear hi143 hi153 hi162 odd110 odd111 odd112 odd113 odd131 odd132 odd133 odd172 odd173
    clear odd193 even121 even122 even123 even142 even143 even162 even163 even183 bit111 bit121 bit132
    clear bit142 bit152 bit153 bit161 bit162 high11 low11 row12 high12 low12 row13 high13
    clear low13 row14 high14 low14 row15 last15small high15 middle16 bit163 penult20
    omega
  have shape17 : A 17 3=(A 16 2+L 16 2)/10+(A 16 2+1)%10 := by
    clear hA hL hlow hhigh h11 h12 h13 h14 h15 h16 h17 h18
    clear h19 hodd heven hb5 hc hd raw16 crop15last crop15middle term16 term18 exit17
    clear term20 exit19 lo110 lo111 lo112 lo120 lo121 lo122 lo131 lo132 lo141 lo142
    clear lo152 lo161 lo163 hi111 hi112 hi113 hi121 hi122 hi123 hi132 hi133 hi142
    clear hi143 hi153 hi162 hi163 odd110 odd111 odd112 odd113 odd131 odd132 odd133 odd172
    clear odd173 odd193 even121 even122 even123 even142 even143 even162 even183 bit111 bit121 bit132
    clear bit142 bit152 bit153 bit161 bit162 high11 low11 row12 high12 low12 row13 high13
    clear low13 row14 high14 low14 row15 last15small high15 middle16 penult20
    omega
  have penult17 : A 17 2=(A 16 2+L 16 2)%10+
      (A 16 1+(A 16 2+1)/10)%10 := by
    clear hA hL hlow hhigh h11 h12 h13 h14 h15 h16 h17 h18
    clear h19 hodd heven hb5 hc hd raw16 crop15last crop15middle term16 term18 exit17
    clear term20 exit19 lo110 lo111 lo112 lo120 lo121 lo122 lo131 lo132 lo141 lo142
    clear lo152 lo161 lo162 lo163 hi111 hi112 hi113 hi121 hi122 hi123 hi132 hi133
    clear hi142 hi143 hi153 hi163 odd110 odd111 odd112 odd113 odd131 odd132 odd133 odd172
    clear odd173 odd193 even121 even122 even123 even142 even143 even163 even183 bit111 bit121 bit132
    clear bit142 bit152 bit153 bit161 bit162 high11 low11 row12 high12 low12 row13 high13
    clear low13 row14 high14 low14 row15 last15small high15 middle16 bit163 late penult20 shape17
    rw [hi162,high16last] at even162
    exact even162
  have cropCases := cropped_two_branches (L 11 1) (L 13 2) (L 15 3)
    (A 15 3) (A 16 2) bit111 bit132 bit153 row15.2 crop15last late.2.2.2
  rcases cropCases with ⟨he,ht,hb,hp⟩ | ⟨he,ht,hb,hp⟩
  · have terminal17 : A 17 3=5 := by
      clear hA hL hlow hhigh h11 h12 h13 h14 h15 h16 h17 h18
      clear h19 hodd heven hb5 hc hd raw16 crop15last crop15middle term16 term18 exit17
      clear term20 exit19 lo110 lo111 lo112 lo120 lo121 lo122 lo131 lo132 lo141 lo142
      clear lo152 lo161 lo162 lo163 hi111 hi112 hi113 hi121 hi122 hi123 hi132 hi133
      clear hi142 hi143 hi153 hi162 hi163 odd110 odd111 odd112 odd113 odd131 odd132 odd133
      clear odd172 odd173 odd193 even121 even122 even123 even142 even143 even162 even163 even183 bit111
      clear bit121 bit132 bit142 bit152 bit153 bit161 high11 low11 row12 high12 low12 row13
      clear high13 low13 row14 high14 low14 row15 last15small high15 middle16 bit163 late penult20
      clear high16last penult17 he ht hb
      omega
    have middleFiber := zero_branch_middle_fiber (A 15 2) (L 15 2)
      (A 16 1) (L 16 1) (L 16 2) (A 17 2)
      bit152 (hA 16 1) bit161 bit162
      (lo152.symm.trans hb) middle16 lo161
      (by simpa [hp] using penult17) (penult20.2 terminal17)
    have paired := zero_branch_backtrack (A 11 0) (L 11 0) (A 12 0) (L 12 0)
      (A 13 1) (L 13 1) (A 14 1) (L 14 1) (A 15 2)
      (hA 11 0) (hL 11 0) (hA 12 0) (hL 12 0)
      (hL 13 1) (hA 14 1) (hL 14 1)
      (lo110.symm.trans he) row12.1
      (by simpa only [he,Nat.zero_add,lo120] using row13.1)
      (lo131.symm.trans ht) row14.1
      (by simpa only [he,ht,Nat.mul_zero,Nat.zero_add,Nat.add_zero,lo141]
        using row15.1) middleFiber
    refine ⟨paired,?_,?_,?_⟩
    · intro ha3 hl0
      have first12 : A 12 0=6 := by
        have hh := row12.1
        simp only [ha3,hl0] at hh
        exact hh
      exact three_head_zero_trace (A 12 0) (L 12 0)
        (A 13 1) (L 13 1) (A 14 1) (L 14 1) (A 15 2)
        (hL 12 0) (hL 13 1) (hL 14 1) first12
        (by simpa only [he,Nat.zero_add,lo120] using row13.1)
        row14.1
        (by simpa only [he,ht,Nat.mul_zero,Nat.zero_add,Nat.add_zero,lo141]
          using row15.1) middleFiber
    · intro ha7
      have trace := seven_head_zero_geometry (L 11 0) (A 12 0) (L 12 0)
        (A 13 1) (L 13 1) (A 14 1) (L 14 1) (A 15 2)
        (hL 11 0) (hL 12 0) (hL 13 1) (hL 14 1)
        (by simpa only [ha7] using row12.1)
        (by simpa only [he,Nat.zero_add,lo120] using row13.1)
        row14.1
        (by simpa only [he,ht,Nat.mul_zero,Nat.zero_add,Nat.add_zero,lo141]
          using row15.1) middleFiber
      refine ⟨trace.1,?_⟩
      exact five_six_middle_inlet_zero (A 15 2) (L 15 2) (A 16 1)
        (L 16 1) (L 16 2) (A 17 2) bit152 bit161
        (by have bit : L 11 0≤1 := hL 11 0; omega)
        middle16 lo161 (by simpa [hp] using penult17) (penult20.2 terminal17)
    · intro ha13
      have incompatible : (A 11 0+L 11 0)/10=0 := lo110.symm.trans he
      have bit : L 11 0≤1 := hL 11 0
      omega
  · have terminal17 : A 17 3=0 ∧ L 16 2=0 := by
      clear hA hL hlow hhigh h11 h12 h13 h14 h15 h16 h17 h18
      clear h19 hodd heven hb5 hc hd raw16 crop15last crop15middle term16 term18 exit17
      clear term20 exit19 lo110 lo111 lo112 lo120 lo121 lo122 lo131 lo132 lo141 lo142
      clear lo152 lo161 lo162 lo163 hi111 hi112 hi113 hi121 hi122 hi123 hi132 hi133
      clear hi142 hi143 hi153 hi162 hi163 odd110 odd111 odd112 odd113 odd131 odd132 odd133
      clear odd172 odd173 odd193 even121 even122 even123 even142 even143 even162 even163 even183 bit111
      clear bit121 bit132 bit142 bit152 bit153 bit161 high11 low11 row12 high12 low12 row13
      clear high13 low13 row14 high14 low14 row15 last15small high15 middle16 bit163 penult20 high16last
      clear penult17 he ht hb
      rcases late.2.2.1 with h0 | h5 <;> omega
    have boundC : A 15 2≤12 := by
      clear hA hL hlow hhigh h11 h12 h13 h14 h15 h16 h17 h18
      clear h19 hodd heven hb5 hc hd raw16 crop15last crop15middle term16 term18 exit17
      clear term20 exit19 lo110 lo111 lo112 lo120 lo121 lo122 lo131 lo132 lo141 lo142
      clear lo152 lo161 lo162 lo163 hi111 hi112 hi113 hi121 hi122 hi123 hi132 hi133
      clear hi142 hi143 hi153 hi162 hi163 odd110 odd111 odd112 odd113 odd131 odd132 odd133
      clear odd172 odd173 odd193 even121 even122 even123 even142 even143 even162 even163 even183 bit111
      clear bit121 bit132 bit152 bit153 bit161 bit162 high11 low11 row12 high12 low12 row13
      clear high13 low13 row14 high14 low14 last15small high15 middle16 bit163 late penult20 high16last
      clear shape17 penult17 hb hp
      omega
    have reducedR : A 17 2=9+(A 16 1+1)%10 := by
      simpa [hp,terminal17.2] using penult17
    have middleFiber := one_branch_middle_fiber (A 15 2) (L 15 2)
      (A 16 1) (A 17 2) boundC bit152 (lo152.symm.trans hb)
      middle16 reducedR (penult20.1 terminal17.1)
    have paired := one_branch_backtrack (A 11 0) (L 11 0) (A 12 0) (L 12 0)
      (A 13 1) (L 13 1) (A 14 1) (L 14 1) (A 15 2)
      (hA 11 0) (hL 11 0) (hA 12 0) (hL 12 0)
      (hL 13 1) (hA 14 1) (hL 14 1)
      (lo110.symm.trans he) row12.1
      (by simpa only [he,lo120] using row13.1)
      (lo131.symm.trans ht) row14.1
      (by simpa only [he,ht,Nat.mul_one,Nat.add_zero,lo141]
        using row15.1) middleFiber
    refine ⟨paired,?_,?_,?_⟩
    · intro ha3 hl0
      have incompatible : (A 11 0+L 11 0)/10=1 := lo110.symm.trans he
      simp only [ha3,hl0] at incompatible <;> omega
    · intro ha7
      have incompatible : (A 11 0+L 11 0)/10=1 := lo110.symm.trans he
      have bit : L 11 0≤1 := hL 11 0
      omega
    · intro ha13
      exact thirteen_head_one_geometry
        (L 11 0) (A 12 0) (L 12 0) (A 13 1) (L 13 1)
        (A 14 1) (L 14 1) (A 15 2) (L 15 2) (A 16 1) (A 17 2)
        (hL 11 0) (hL 12 0) (hL 13 1) (hL 14 1) bit152
        (by simpa only [ha13] using row12.1)
        (by simpa only [he,lo120] using row13.1)
        (lo131.symm.trans ht) row14.1
        (by simpa only [he,ht,Nat.mul_one,Nat.add_zero,lo141]
          using row15.1)
        middle16 reducedR (penult20.1 terminal17.1)

/-- A new necessary paired profile for the actual fourth-last phase-eleven
cell, conditional on the actual tail [5,2,5]. The width margin places all
four coordinates inside the cap of the same complete return. -/
private theorem returning_phase_eleven_five_trace
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 4≤(R 0).length)
    (hb5 : capCell k R 11 3=5)
    (hc : capCell k R 11 2=2) (hd : capCell k R 11 1=5) :
    FiveHeadProfile (capCell k R 11 4) (fourthLastLowAtEleven k R) ∧
      (capCell k R 11 4=3 → fourthLastLowAtEleven k R=0 →
        lowAt (fullRow k R 13) (rightFrameAt 13).lowIn
          (5+(R 0).length)=0) ∧
      (capCell k R 11 4=7 →
        lowAt (fullRow k R 13) (rightFrameAt 13).lowIn
          (5+(R 0).length)+fourthLastLowAtEleven k R=1 ∧
        lowAt (fullRow k R 15) (rightFrameAt 15).lowIn
          (6+(R 0).length)=0) ∧
      (capCell k R 11 4=13 →
        lowAt (fullRow k R 13) (rightFrameAt 13).lowIn
          (5+(R 0).length)+fourthLastLowAtEleven k R≤1 ∧
        lowAt (fullRow k R 15) (rightFrameAt 15).lowIn
          (6+(R 0).length)=fourthLastLowAtEleven k R) := by
  let Q := fun u => fullRow k R u
  let j := 4+(R 0).length
  let A := fun u i => cell (Q u) (j+i)
  let L := fun u i => lowAt (Q u) (rightFrameAt u).lowIn (j+i)
  let H := fun u i => highAt (Q u) (rightFrameAt u).highIn (j+i)
  have hedge (u : Nat) : Accept (rightFrameAt u) (Q u) (Q (u+1)) :=
    existingPhaseElevenEdge k R hk h u
  have hlen (u : Nat) : (Q u).length=j+4 := by
    have hb := (existingPhaseElevenPorts u).1
    have hr := existingPhaseElevenWidth k R hk h u
    simp only [Q,fullRow,List.length_append,hb,hr,j] <;> omega
  have hcrop (u : Nat) (hu : (11≤u ∧ u≤14) ∨ (16≤u ∧ u≤20)) :
      (rightFrameAt u).targetLeft.length=0 := by
    have hc : u=11 ∨ u=12 ∨ u=13 ∨ u=14 ∨ u=16 ∨ u=17 ∨ u=18 ∨ u=19 ∨ u=20 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hA (u i : Nat) : A u i≤18 :=
    existingPhaseElevenCellBound (Q u) (hedge u).1 (j+i)
  have hL (u i : Nat) : L u i≤1 :=
    existingPhaseElevenLowBound (Q u) (hedge u).1 (rightFrameAt u).lowIn
      (j+i) (low_in_le u)
  have hlow (u i : Nat) (hi : i≤3) :
      L u (i+1)=(A u i+L u i)/10 := by
    have hh := existingPhaseElevenLowSucc (Q u) (rightFrameAt u).lowIn (j+i)
      (by rw [hlen]; omega)
    simpa only [A,L,Nat.add_assoc] using hh
  have hhigh (u i : Nat) (hi : i≤3) :
      H u i=(A u i+H u (i+1))/10 := by
    have hh := existingPhaseElevenHighSucc (Q u) (rightFrameAt u).highIn (j+i)
      (by rw [hlen]; omega)
    simpa only [A,H,Nat.add_assoc] using hh
  have hhighEnd (u : Nat) : H u 4=(rightFrameAt u).highIn := by
    change exitCarry ((Q u).drop (j+4)).reverse (rightFrameAt u).highIn=_
    rw [←hlen u,List.drop_length] <;> rfl
  have hlowEnd (u : Nat) : L u 4=exitCarry (Q u) (rightFrameAt u).lowIn := by
    change exitCarry ((Q u).take (j+4)) (rightFrameAt u).lowIn=_
    rw [←hlen u,List.take_length]
  have hlast (u : Nat) : (Q u).reverse.headD 0=A u 3 :=
    existingPhaseNineRefinementReverseHead (Q u) (j+3) (by rw [hlen] <;> omega)
  have hodd (u : Nat) (hu : u=11 ∨ u=13 ∨ u=17 ∨ u=19)
      (i : Nat) (hi : i≤3) :
      A (u+1) i=(A u i+L u i)%10+(A u i+H u (i+1))%10 := by
    have hb : (11≤u ∧ u≤14) ∨ (16≤u ∧ u≤20) := by
      rcases hu with rfl | rfl | rfl | rfl <;> omega
    have hp : ¬u%2=0 := by
      rcases hu with rfl | rfl | rfl | rfl <;> omega
    have hs := right_cap_interior_step u (j+i) (Q u) (Q (u+1))
      (hedge u) (by dsimp [j]; omega) (by rw [hlen]; omega)
      (by rw [hcrop u hb]; omega) (by rw [hcrop u hb,Nat.sub_zero,hlen]; omega)
    simpa only [A,L,H,cell,hcrop u hb,Nat.sub_zero,hp,ite_false,Nat.add_assoc] using hs
  have heven (u : Nat) (hu : u=12 ∨ u=14 ∨ u=16 ∨ u=18)
      (i : Nat) (hi : 1≤i) (hi3 : i≤3) :
      A (u+1) i=(A u i+L u i)%10+(A u (i-1)+H u i)%10 := by
    have hb : (11≤u ∧ u≤14) ∨ (16≤u ∧ u≤20) := by
      rcases hu with rfl | rfl | rfl | rfl <;> omega
    have hp : u%2=0 := by
      rcases hu with rfl | rfl | rfl | rfl <;> omega
    have hj : j+i-1=j+(i-1) := by omega
    have hs := right_cap_interior_step u (j+i) (Q u) (Q (u+1))
      (hedge u) (by dsimp [j]; omega) (by rw [hlen]; omega)
      (by rw [hcrop u hb]; omega) (by rw [hcrop u hb,Nat.sub_zero,hlen]; omega)
    simpa only [A,L,H,cell,hcrop u hb,Nat.sub_zero,hp,ite_true,hj] using hs
  have crop15last : A 16 2=(A 15 3+L 15 3)%10+A 15 3%10 := by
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
  have crop15middle : A 16 1=
      (A 15 2+L 15 2)%10+(A 15 2+H 15 3)%10 := by
    have hc : (rightFrameAt 15).targetLeft.length=1 := rfl
    have hp : ¬15%2=0 := by omega
    have hj : j+2-1=j+1 := by omega
    have hs := right_cap_interior_step 15 (j+2) (Q 15) (Q 16)
      (hedge 15) (by dsimp [j]; omega) (by rw [hlen]; omega)
      (by rw [hc]; dsimp [j]; omega) (by rw [hc,hlen]; omega)
    simpa only [A,L,H,cell,hc,hj,hp,ite_false,Nat.add_assoc] using hs
  have raw16 : A 16 3=10+L 15 4 := by
    have he : exitCarry (Q 15) (rightFrameAt 15).lowIn≤1 :=
      exit_bound (Q 15) (rightFrameAt 15).lowIn (low_in_le 15) (hedge 15).1
    have fhi : (rightFrameAt 15).highIn=0 := rfl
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
      simp only [frameWindow,hpad,fh0,fh1,fr0,fr1,fhi,ite_self]
    have hraw : (frameWindow (rightFrameAt 15) (Q 15)).getD (Q 15).length 0=
        10+exitCarry (Q 15) (rightFrameAt 15).lowIn := by
      rw [hwin]
      have hh := existingPhaseNineRefinementOddRaw (Q 15) (rightFrameAt 15).lowIn 0
        (5+exitCarry (Q 15) (rightFrameAt 15).lowIn) 5
      omega
    have hout := (hedge 15).2.2.1
    change frameWindow (rightFrameAt 15) (Q 15)=
      (rightFrameAt 15).targetLeft++Q 16++[] at hout
    have hc : (rightFrameAt 15).targetLeft.length=1 := rfl
    have hj : (rightFrameAt 15).targetLeft.length+(j+3)=(Q 15).length := by
      rw [hc,hlen]
      omega
    have hm := existingPhaseElevenMiddleGet (rightFrameAt 15).targetLeft (Q 16) []
      (j+3) (by rw [hlen]; omega)
    rw [hj] at hm
    have hh := congrArg (fun W : List Nat => W.getD (Q 15).length 0) hout
    have ht : (frameWindow (rightFrameAt 15) (Q 15)).getD (Q 15).length 0=A 16 3 :=
      hh.trans hm
    rw [hlowEnd]
    exact ht.symm.trans hraw
  have term16 : 2=L 16 4+(A 16 3+1)%10 := by
    have ht := even_edge_last_output 16 (periodicRow (304*k) R 16) (Q 17)
      (by rw [existingPhaseElevenWidth k R hk h 16]; omega) (hedge 16)
      (by rfl) (by rfl) (by change (Q 16).length=(Q 17).length; rw [hlen,hlen])
    change 2=0+exitCarry (Q 16) (rightFrameAt 16).lowIn+
      ((Q 16).reverse.headD 0+1)%10 at ht
    simpa only [Nat.zero_add,←hlowEnd 16,hlast 16] using ht
  have term18 : 1=L 18 4+A 18 3%10 := by
    have ht := even_edge_last_output 18 (periodicRow (304*k) R 18) (Q 19)
      (by rw [existingPhaseElevenWidth k R hk h 18]; omega) (hedge 18)
      (by rfl) (by rfl) (by change (Q 18).length=(Q 19).length; rw [hlen,hlen])
    change 5=4+exitCarry (Q 18) (rightFrameAt 18).lowIn+
      ((Q 18).reverse.headD 0+0)%10 at ht
    simp only [Nat.add_zero,←hlowEnd 18,hlast 18] at ht
    omega
  have exit17 : L 17 4=0 := by
    rw [hlowEnd]
    exact existingPhaseNineRefinementOddExit (rightFrameAt 17) (Q 17) (Q 18) 2
      (low_in_le 17) (hedge 17) (by rw [hlen,hlen])
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have term20 : 5=L 20 4+(A 20 3+1)%10 := by
    have ht := even_edge_last_output 20 (periodicRow (304*k) R 20) (Q 21)
      (by rw [existingPhaseElevenWidth k R hk h 20]; omega) (hedge 20)
      (by rfl) (by rfl) (by change (Q 20).length=(Q 21).length; rw [hlen,hlen])
    change 5=0+exitCarry (Q 20) (rightFrameAt 20).lowIn+
      ((Q 20).reverse.headD 0+1)%10 at ht
    simpa only [Nat.zero_add,←hlowEnd 20,hlast 20] using ht
  have exit19 : L 19 4=0 := by
    rw [hlowEnd]
    exact existingPhaseNineRefinementOddExit (rightFrameAt 19) (Q 19) (Q 20) 5
      (low_in_le 19) (hedge 19) (by rw [hlen,hlen])
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have hcap (i : Nat) (hi : i≤3) : A 11 i=capCell k R 11 (4-i) := by
    have hb : (word 11).length=8 := (existingPhaseElevenPorts 11).1
    have hj : j+i=(word 11).length+((R 0).length-(4-i)) := by
      dsimp [j]
      omega
    change (word 11++periodicRow (304*k) R 11).getD (j+i) 0=
      (periodicRow (304*k) R 11).getD ((R 0).length-(4-i)) 0
    rw [hj]
    exact existingPhaseElevenAppendGet (word 11) (periodicRow (304*k) R 11)
      ((R 0).length-(4-i))
  have hc0 : A 11 0=capCell k R 11 4 := hcap 0 (by omega)
  have hc1 : A 11 1=capCell k R 11 3 := hcap 1 (by omega)
  have hc2 : A 11 2=capCell k R 11 2 := hcap 2 (by omega)
  have hc3 : A 11 3=capCell k R 11 1 := hcap 3 (by omega)
  have hlc0 : L 11 0=fourthLastLowAtEleven k R := rfl
  have result := phase_eleven_five_trace_scalar A L H hA hL hlow hhigh
    (by rw [hhighEnd] <;> rfl) (by rw [hhighEnd] <;> rfl)
    (by rw [hhighEnd] <;> rfl) (by rw [hhighEnd] <;> rfl)
    (by rw [hhighEnd] <;> rfl) (by rw [hhighEnd] <;> rfl)
    (by rw [hhighEnd] <;> rfl) (by rw [hhighEnd] <;> rfl)
    (by rw [hhighEnd] <;> rfl) hodd heven
    (by simpa only [hc1] using hb5)
    (by simpa only [hc2] using hc) (by simpa only [hc3] using hd)
    raw16 crop15last crop15middle term16 term18 exit17 term20 exit19
  have hrho : L 13 1=lowAt (fullRow k R 13) (rightFrameAt 13).lowIn
      (5+(R 0).length) := by
    have hj : j+1=5+(R 0).length := by dsimp [j]; omega
    change lowAt (Q 13) (rightFrameAt 13).lowIn (j+1)=_
    rw [hj]
  have hzeta : L 15 2=lowAt (fullRow k R 15) (rightFrameAt 15).lowIn
      (6+(R 0).length) := by
    have hj : j+2=6+(R 0).length := by dsimp [j]; omega
    change lowAt (Q 15) (rightFrameAt 15).lowIn (j+2)=_
    rw [hj]
  simpa only [hc0,hlc0,hrho,hzeta] using result

/-- The original paired-head statement, projected from the shared actual trace. -/
theorem returning_phase_eleven_five_head_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 4≤(R 0).length)
    (hb5 : capCell k R 11 3=5)
    (hc : capCell k R 11 2=2) (hd : capCell k R 11 1=5) :
    FiveHeadProfile (capCell k R 11 4) (fourthLastLowAtEleven k R) := by
  exact (returning_phase_eleven_five_trace k R hk h hw hb5 hc hd).1

/-- The actual forward carry entering the fifth-last phase-ten cap cell.
For width at least five, 3+w=8+(w-5). -/
def fifthLastLowAtTen (k : Nat) (R : Nat → List Nat) : Nat :=
  lowAt (fullRow k R 10) (rightFrameAt 10).lowIn (3+(R 0).length)

/-- Additional actual carry correlations on the lower phase-nine branches.
Unlisted branches remain unrestricted by this predicate. -/
def LowerInletProfile (y c s l : Nat) : Prop :=
  (((c=0 ∧ (y=0 ∨ y=3)) ∨ (c=1 ∧ y=7)) → l=1) ∧
  (((c=0 ∧ (y=1 ∨ y=5 ∨ y=8)) ∨ (c=1 ∧ (y=0 ∨ y=3 ∨ y=5))) → l=0) ∧
  (y=4 → c=1 → l=s)

private theorem lower_profile_from_paired_head
    (y c m p s a l : Nat) (hs : s≤1)
    (hm : m=(y+c)/10)
    (hp : p=(y+c)%10+y%10)
    (ha : a=3+m+(p+s)/10+(p+1)%10)
    (paired : m=0 → FiveHeadProfile a l) :
    LowerInletProfile y c s l := by
  unfold LowerInletProfile
  refine ⟨?_,?_,?_⟩
  · intro selected
    have hm0 : m=0 := by
      rcases selected with ⟨hc,hy⟩ | ⟨hc,hy⟩
      · rcases hy with h0 | h3 <;> omega
      · omega
    have pairs := paired hm0
    unfold FiveHeadProfile at pairs
    rcases selected with ⟨hc,hy⟩ | ⟨hc,hy⟩
    · rcases hy with h0 | h3 <;> omega
    · omega
  · intro selected
    have hm0 : m=0 := by
      rcases selected with ⟨hc,hy⟩ | ⟨hc,hy⟩
      · rcases hy with h1 | h5 | h8 <;> omega
      · rcases hy with h0 | h3 | h5 <;> omega
    have pairs := paired hm0
    unfold FiveHeadProfile at pairs
    rcases selected with ⟨hc,hy⟩ | ⟨hc,hy⟩
    · rcases hy with h1 | h5 | h8 <;> omega
    · rcases hy with h0 | h3 | h5 <;> omega
  · intro hy hc
    have hm0 : m=0 := by omega
    have pairs := paired hm0
    unfold FiveHeadProfile at pairs
    omega

/-- Actual lower-inlet carry correlations from the SAME return.
The suffix premise is unchanged: phase-nine last four cap cells [6,10,10,6].
The conclusion couples the actual fifth-cell carry at phase nine, the
actual fifth-cell carry at phase ten and the fourth-cell carry at phase
eleven. It assumes neither a clock observation nor an adjacent equality. -/
theorem returning_phase_nine_lower_inlet_correlation
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 5≤(R 0).length)
    (ha : capCell k R 9 4=6)
    (hb : capCell k R 9 3=10)
    (hc : capCell k R 9 2=10)
    (hd : capCell k R 9 1=6) :
    LowerInletProfile (capCell k R 9 5) (fifthLastLowAtNine k R)
      (fifthLastLowAtTen k R) (fourthLastLowAtEleven k R) := by
  let Q := fun u => fullRow k R u
  let j := 4+(R 0).length
  let A := fun u i => cell (Q u) (j+i)
  let L := fun u i => lowAt (Q u) (rightFrameAt u).lowIn (j+i)
  let H := fun u i => highAt (Q u) (rightFrameAt u).highIn (j+i)
  let y := cell (Q 9) (j-1)
  let p := cell (Q 10) (j-1)
  let s9 := lowAt (Q 9) (rightFrameAt 9).lowIn (j-1)
  let s10 := lowAt (Q 10) (rightFrameAt 10).lowIn (j-1)
  have hedge (u : Nat) : Accept (rightFrameAt u) (Q u) (Q (u+1)) :=
    existingPhaseElevenEdge k R hk h u
  have hlen (u : Nat) : (Q u).length=j+4 := by
    have hb := (existingPhaseElevenPorts u).1
    have hr := existingPhaseElevenWidth k R hk h u
    simp only [Q,fullRow,List.length_append,hb,hr,j] <;> omega
  have hcap (u i : Nat) (hi : i≤3) : A u i=capCell k R u (4-i) := by
    have hb : (word u).length=8 := (existingPhaseElevenPorts u).1
    have hj : j+i=(word u).length+((R 0).length-(4-i)) := by
      dsimp [j]
      omega
    change (word u++periodicRow (304*k) R u).getD (j+i) 0=
      (periodicRow (304*k) R u).getD ((R 0).length-(4-i)) 0
    rw [hj]
    exact existingPhaseElevenAppendGet (word u) (periodicRow (304*k) R u)
      ((R 0).length-(4-i))
  have hycap : y=capCell k R 9 5 := by
    have hb : (word 9).length=8 := (existingPhaseElevenPorts 9).1
    have hj : j-1=(word 9).length+((R 0).length-5) := by
      dsimp [j]
      omega
    change (word 9++periodicRow (304*k) R 9).getD (j-1) 0=
      (periodicRow (304*k) R 9).getD ((R 0).length-5) 0
    rw [hj]
    exact existingPhaseElevenAppendGet (word 9) (periodicRow (304*k) R 9)
      ((R 0).length-5)
  have hs9cap : s9=fifthLastLowAtNine k R := by
    have hj : j-1=3+(R 0).length := by dsimp [j]; omega
    change lowAt (Q 9) (rightFrameAt 9).lowIn (j-1)=
      lowAt (Q 9) (rightFrameAt 9).lowIn (3+(R 0).length)
    rw [hj]
  have start : A 9 0=6 ∧ A 9 1=10 ∧ A 9 2=10 ∧ A 9 3=6 := by
    have h0 : A 9 0=capCell k R 9 4 := hcap 9 0 (by omega)
    have h1 : A 9 1=capCell k R 9 3 := hcap 9 1 (by omega)
    have h2 : A 9 2=capCell k R 9 2 := hcap 9 2 (by omega)
    have h3 : A 9 3=capCell k R 9 1 := hcap 9 3 (by omega)
    omega
  have hL (u i : Nat) : L u i≤1 :=
    existingPhaseElevenLowBound (Q u) (hedge u).1 (rightFrameAt u).lowIn
      (j+i) (low_in_le u)
  have hybound : y≤18 :=
    existingPhaseElevenCellBound (Q 9) (hedge 9).1 (j-1)
  have hs9 : s9≤1 :=
    existingPhaseElevenLowBound (Q 9) (hedge 9).1 (rightFrameAt 9).lowIn
      (j-1) (low_in_le 9)
  have hs10 : s10≤1 :=
    existingPhaseElevenLowBound (Q 10) (hedge 10).1 (rightFrameAt 10).lowIn
      (j-1) (low_in_le 10)
  have hlow (u i : Nat) (hi : i≤3) :
      L u (i+1)=(A u i+L u i)/10 := by
    have hh := existingPhaseElevenLowSucc (Q u) (rightFrameAt u).lowIn (j+i)
      (by rw [hlen]; omega)
    simpa only [A,L,Nat.add_assoc] using hh
  have hhigh (u i : Nat) (hi : i≤3) :
      H u i=(A u i+H u (i+1))/10 := by
    have hh := existingPhaseElevenHighSucc (Q u) (rightFrameAt u).highIn (j+i)
      (by rw [hlen]; omega)
    simpa only [A,H,Nat.add_assoc] using hh
  have hhighEnd (u : Nat) : H u 4=(rightFrameAt u).highIn := by
    change exitCarry ((Q u).drop (j+4)).reverse (rightFrameAt u).highIn=_
    rw [←hlen u,List.drop_length] <;> rfl
  have h9 : H 9 4=0 := by rw [hhighEnd] <;> rfl
  have h10 : H 10 4=1 := by rw [hhighEnd] <;> rfl
  have inlet9 : L 9 0=(y+s9)/10 := by
    have hh := existingPhaseElevenLowSucc (Q 9) (rightFrameAt 9).lowIn (j-1)
      (by rw [hlen]; dsimp [j]; omega)
    have hj : j-1+1=j := by dsimp [j]; omega
    simpa only [L,y,s9,hj,Nat.add_zero] using hh
  have inlet10 : L 10 0=(p+s10)/10 := by
    have hh := existingPhaseElevenLowSucc (Q 10) (rightFrameAt 10).lowIn (j-1)
      (by rw [hlen]; dsimp [j]; omega)
    have hj : j-1+1=j := by dsimp [j]; omega
    simpa only [L,p,s10,hj,Nat.add_zero] using hh
  have predecessor9 : p=(y+s9)%10+(y+H 9 0)%10 := by
    have hc : (rightFrameAt 9).targetLeft.length=0 := rfl
    have hp : ¬9%2=0 := by omega
    have hj : j-1+1=j := by dsimp [j]; omega
    have hs := right_cap_interior_step 9 (j-1) (Q 9) (Q 10)
      (hedge 9) (by dsimp [j]; omega) (by rw [hlen]; omega)
      (by rw [hc]; omega) (by rw [hc,Nat.sub_zero,hlen]; omega)
    simpa only [p,y,s9,H,cell,hc,Nat.sub_zero,hp,ite_false,hj,Nat.add_zero] using hs
  have hodd9 (i : Nat) (hi : i≤3) :
      A 10 i=(A 9 i+L 9 i)%10+(A 9 i+H 9 (i+1))%10 := by
    have hc : (rightFrameAt 9).targetLeft.length=0 := rfl
    have hp : ¬9%2=0 := by omega
    have hs := right_cap_interior_step 9 (j+i) (Q 9) (Q 10)
      (hedge 9) (by dsimp [j]; omega) (by rw [hlen]; omega)
      (by rw [hc]; omega) (by rw [hc,Nat.sub_zero,hlen]; omega)
    simpa only [A,L,H,cell,hc,Nat.sub_zero,hp,ite_false,Nat.add_assoc] using hs
  have edge100 : A 11 0=(A 10 0+L 10 0)%10+(p+H 10 0)%10 := by
    have hc : (rightFrameAt 10).targetLeft.length=0 := rfl
    have hp : 10%2=0 := by omega
    have hs := right_cap_interior_step 10 j (Q 10) (Q 11)
      (hedge 10) (by dsimp [j]; omega) (by rw [hlen]; omega)
      (by rw [hc]; omega) (by rw [hc,Nat.sub_zero,hlen]; omega)
    simpa only [A,L,H,p,cell,hc,Nat.sub_zero,Nat.add_zero,hp,ite_true] using hs
  have heven10 (i : Nat) (hi : 1≤i) (hi3 : i≤3) :
      A 11 i=(A 10 i+L 10 i)%10+(A 10 (i-1)+H 10 i)%10 := by
    have hc : (rightFrameAt 10).targetLeft.length=0 := rfl
    have hp : 10%2=0 := by omega
    have hj : j+i-1=j+(i-1) := by omega
    have hs := right_cap_interior_step 10 (j+i) (Q 10) (Q 11)
      (hedge 10) (by dsimp [j]; omega) (by rw [hlen]; omega)
      (by rw [hc]; omega) (by rw [hc,Nat.sub_zero,hlen]; omega)
    simpa only [A,L,H,cell,hc,Nat.sub_zero,hp,ite_true,hj] using hs
  have l90 := hL 9 0
  have l91 := hL 9 1
  have l92 := hL 9 2
  have l93 := hL 9 3
  have lo90 : L 9 1=(A 9 0+L 9 0)/10 := hlow 9 0 (by omega)
  have lo91 : L 9 2=(A 9 1+L 9 1)/10 := hlow 9 1 (by omega)
  have lo92 : L 9 3=(A 9 2+L 9 2)/10 := hlow 9 2 (by omega)
  have hi90 : H 9 0=(A 9 0+H 9 1)/10 := hhigh 9 0 (by omega)
  have hi91 : H 9 1=(A 9 1+H 9 2)/10 := hhigh 9 1 (by omega)
  have hi92 : H 9 2=(A 9 2+H 9 3)/10 := hhigh 9 2 (by omega)
  have hi93 : H 9 3=(A 9 3+H 9 4)/10 := hhigh 9 3 (by omega)
  have od90 : A 10 0=(A 9 0+L 9 0)%10+(A 9 0+H 9 1)%10 := hodd9 0 (by omega)
  have od91 : A 10 1=(A 9 1+L 9 1)%10+(A 9 1+H 9 2)%10 := hodd9 1 (by omega)
  have od92 : A 10 2=(A 9 2+L 9 2)%10+(A 9 2+H 9 3)%10 := hodd9 2 (by omega)
  have od93 : A 10 3=(A 9 3+L 9 3)%10+(A 9 3+H 9 4)%10 := hodd9 3 (by omega)
  have l100 := hL 10 0
  have l101 := hL 10 1
  have l102 := hL 10 2
  have l103 := hL 10 3
  have lo100 : L 10 1=(A 10 0+L 10 0)/10 := hlow 10 0 (by omega)
  have lo101 : L 10 2=(A 10 1+L 10 1)/10 := hlow 10 1 (by omega)
  have lo102 : L 10 3=(A 10 2+L 10 2)/10 := hlow 10 2 (by omega)
  have hi100 : H 10 0=(A 10 0+H 10 1)/10 := hhigh 10 0 (by omega)
  have hi101 : H 10 1=(A 10 1+H 10 2)/10 := hhigh 10 1 (by omega)
  have hi102 : H 10 2=(A 10 2+H 10 3)/10 := hhigh 10 2 (by omega)
  have hi103 : H 10 3=(A 10 3+H 10 4)/10 := hhigh 10 3 (by omega)
  have ev101 : A 11 1=(A 10 1+L 10 1)%10+(A 10 0+H 10 1)%10 := heven10 1 (by omega) (by omega)
  have ev102 : A 11 2=(A 10 2+L 10 2)%10+(A 10 1+H 10 2)%10 := heven10 2 (by omega) (by omega)
  have ev103 : A 11 3=(A 10 3+L 10 3)%10+(A 10 2+H 10 3)%10 := heven10 3 (by omega) (by omega)
  have c0 : A 11 0=capCell k R 11 4 := hcap 11 0 (by omega)
  have c1 : A 11 1=capCell k R 11 3 := hcap 11 1 (by omega)
  have c2 : A 11 2=capCell k R 11 2 := hcap 11 2 (by omega)
  have c3 : A 11 3=capCell k R 11 1 := hcap 11 3 (by omega)
  have reverse9 : H 9 0=0 ∧ H 9 1=1 := by omega
  have row10 : A 10 0=13+L 9 0 ∧ A 10 1=1 ∧ A 10 2=1 ∧ A 10 3=13 := by
    omega
  have row11 : A 11 0=3+L 9 0+L 10 0+(p+1)%10 ∧
      A 11 1=5+L 9 0 ∧ A 11 2=2 ∧ A 11 3=5 := by omega
  have hs10cap : s10=fifthLastLowAtTen k R := by
    have hj : j-1=3+(R 0).length := by dsimp [j]; omega
    change lowAt (Q 10) (rightFrameAt 10).lowIn (j-1)=
      lowAt (Q 10) (rightFrameAt 10).lowIn (3+(R 0).length)
    rw [hj]
  have hl11cap : L 11 0=fourthLastLowAtEleven k R := rfl
  have paired (hm : L 9 0=0) : FiveHeadProfile (A 11 0) (L 11 0) := by
    have supplied := returning_phase_eleven_five_head_profile k R hk h
      (by omega) (by omega) (by omega) (by omega)
    simpa only [c0,hl11cap] using supplied
  have predecessor : p=(y+s9)%10+y%10 := by
    simpa only [reverse9.1,Nat.add_zero] using predecessor9
  have head11 : A 11 0=3+L 9 0+(p+s10)/10+(p+1)%10 := by
    simpa only [inlet10] using row11.1
  have result := lower_profile_from_paired_head y s9 (L 9 0) p s10
    (A 11 0) (L 11 0) hs10 inlet9 predecessor head11 paired
  simpa only [hycap,hs9cap,hs10cap,hl11cap] using result

/-- Concrete five-cell coordinates, shared by the two actual-edge consumers.
The origin is 3+w, so index zero is the fifth-last cap cell when w≥5. -/
private def fifthCells (k : Nat) (R : Nat → List Nat) (u i : Nat) : Nat :=
  cell (fullRow k R u) (3+(R 0).length+i)

private def fifthLows (k : Nat) (R : Nat → List Nat) (u i : Nat) : Nat :=
  lowAt (fullRow k R u) (rightFrameAt u).lowIn (3+(R 0).length+i)

private def fifthHighs (k : Nat) (R : Nat → List Nat) (u i : Nat) : Nat :=
  highAt (fullRow k R u) (rightFrameAt u).highIn (3+(R 0).length+i)

private structure FiveActualEdges (A L H : Nat → Nat → Nat) : Prop where
  boundA : ∀ u i, A u i≤18
  boundL : ∀ u i, L u i≤1
  low : ∀ u i, i≤4 → L u (i+1)=(A u i+L u i)/10
  high : ∀ u i, i≤4 → H u i=(A u i+H u (i+1))/10
  end11 : H 11 5=0
  end12 : H 12 5=1
  end13 : H 13 5=0
  end14 : H 14 5=0
  odd : ∀ u, u=11 ∨ u=13 → ∀ i, i≤4 →
    A (u+1) i=(A u i+L u i)%10+(A u i+H u (i+1))%10
  even : ∀ u, u=12 ∨ u=14 → ∀ i, 1≤i → i≤4 →
    A (u+1) i=(A u i+L u i)%10+(A u (i-1)+H u i)%10

private theorem returning_five_actual_edges
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) :
    FiveActualEdges (fifthCells k R) (fifthLows k R) (fifthHighs k R) := by
  let Q := fun u => fullRow k R u
  let j := 3+(R 0).length
  let A := fifthCells k R
  let L := fifthLows k R
  let H := fifthHighs k R
  have hedge (u : Nat) : Accept (rightFrameAt u) (Q u) (Q (u+1)) :=
    existingPhaseElevenEdge k R hk h u
  have hlen (u : Nat) : (Q u).length=j+5 := by
    have hb := (existingPhaseElevenPorts u).1
    have hr := existingPhaseElevenWidth k R hk h u
    simp only [Q,fullRow,List.length_append,hb,hr,j] <;> omega
  have hA (u i : Nat) : A u i≤18 :=
    existingPhaseElevenCellBound (Q u) (hedge u).1 (j+i)
  have hL (u i : Nat) : L u i≤1 :=
    existingPhaseElevenLowBound (Q u) (hedge u).1 (rightFrameAt u).lowIn
      (j+i) (low_in_le u)
  have hlow (u i : Nat) (hi : i≤4) :
      L u (i+1)=(A u i+L u i)/10 := by
    have hh := existingPhaseElevenLowSucc (Q u) (rightFrameAt u).lowIn (j+i)
      (by rw [hlen] <;> omega)
    simpa only [A,L,fifthCells,fifthLows,j,Q,Nat.add_assoc] using hh
  have hhigh (u i : Nat) (hi : i≤4) :
      H u i=(A u i+H u (i+1))/10 := by
    have hh := existingPhaseElevenHighSucc (Q u) (rightFrameAt u).highIn (j+i)
      (by rw [hlen] <;> omega)
    simpa only [A,H,fifthCells,fifthHighs,j,Q,Nat.add_assoc] using hh
  have hhighEnd (u : Nat) : H u 5=(rightFrameAt u).highIn := by
    change exitCarry ((Q u).drop (j+5)).reverse (rightFrameAt u).highIn=_
    rw [←hlen u,List.drop_length] <;> rfl
  have hodd (u : Nat) (hu : u=11 ∨ u=13) (i : Nat) (hi : i≤4) :
      A (u+1) i=(A u i+L u i)%10+(A u i+H u (i+1))%10 := by
    have hc : (rightFrameAt u).targetLeft.length=0 := by
      rcases hu with rfl | rfl <;> rfl
    have hp : ¬u%2=0 := by rcases hu with rfl | rfl <;> decide
    have hh := right_cap_interior_step u (j+i) (Q u) (Q (u+1))
      (hedge u) (by dsimp [j]; omega) (by rw [hlen] <;> omega)
      (by rw [hc] <;> omega) (by rw [hc,Nat.sub_zero,hlen] <;> omega)
    simpa only [A,L,H,fifthCells,fifthLows,fifthHighs,j,Q,cell,hc,
      Nat.sub_zero,hp,ite_false,Nat.add_assoc] using hh
  have heven (u : Nat) (hu : u=12 ∨ u=14) (i : Nat) (hi : 1≤i) (hi4 : i≤4) :
      A (u+1) i=(A u i+L u i)%10+(A u (i-1)+H u i)%10 := by
    have hc : (rightFrameAt u).targetLeft.length=0 := by
      rcases hu with rfl | rfl <;> rfl
    have hp : u%2=0 := by rcases hu with rfl | rfl <;> decide
    have hj : j+i-1=j+(i-1) := by omega
    have hh := right_cap_interior_step u (j+i) (Q u) (Q (u+1))
      (hedge u) (by dsimp [j]; omega) (by rw [hlen] <;> omega)
      (by rw [hc] <;> omega) (by rw [hc,Nat.sub_zero,hlen] <;> omega)
    simpa only [A,L,H,fifthCells,fifthLows,fifthHighs,j,Q,cell,hc,
      Nat.sub_zero,hp,ite_true,hj] using hh
  exact ⟨hA,hL,hlow,hhigh,
    (by rw [hhighEnd] <;> rfl),(by rw [hhighEnd] <;> rfl),
    (by rw [hhighEnd] <;> rfl),(by rw [hhighEnd] <;> rfl),hodd,heven⟩

private theorem fifth_cell_cap (k : Nat) (R : Nat → List Nat)
    (hw : 5≤(R 0).length) (u i : Nat) (hi : i≤4) :
    fifthCells k R u i=capCell k R u (5-i) := by
  have hb : (word u).length=8 := (existingPhaseElevenPorts u).1
  have hj : 3+(R 0).length+i=(word u).length+((R 0).length-(5-i)) := by omega
  change (word u++periodicRow (304*k) R u).getD (3+(R 0).length+i) 0=
    (periodicRow (304*k) R u).getD ((R 0).length-(5-i)) 0
  rw [hj]
  exact existingPhaseElevenAppendGet (word u) (periodicRow (304*k) R u)
    ((R 0).length-(5-i))

/-- Backward temporal feedback constrains the SAME fifth cell and inlet.
The phase-twelve and phase-thirteen inlets below are actual shared bits. -/
private theorem seven_head_fifth_fiber
    (Y t l Z u b D v W U sigma T V : Nat)
    (hYbound : Y≤18) (ht : t≤1) (hl : l≤1)
    (hZ : Z≤18) (hu : u≤1) (hb : b≤1) (hv : v≤1)
    (hW : W≤18) (hU : U≤1) (hsigma : sigma≤1) (hV : V≤1)
    (hin : l=(Y+t)/10)
    (hZimage : Z=(Y+t)%10+Y%10)
    (hbimage : b=(Z+u)/10)
    (hD : D=(14+l+b)%10+(Z+1)%10)
    (hrho : (D+v)/10+l=1)
    (hWimage : W=(D+v)%10+D%10)
    (hsigmaimage : sigma=(W+U)/10)
    (hT : T=(13+l+sigma)%10+(W+1)%10)
    (hzero : (T+V)/10=0) :
    SevenHeadFifthProfile Y t l := by
  have cases : l=0 ∨ l=1 := by omega
  rcases cases with l0 | l1
  · have inlet : Y+t<10 := by omega
    have Zlinear : Z=2*Y+t := by omega
    have rho1 : (D+v)/10=1 := by omega
    have not13 : D≠13 := by
      intro d13
      have W6 : W=6+v := by omega
      have s0 : sigma=0 := by omega
      have T10 : T=10+v := by omega
      omega
    have ranges : (4≤Z ∧ Z≤7) ∨ (13≤Z ∧ Z≤16) ∨ Z=18 := by
      by_cases small : Z<9
      · have b0 : b=0 := by omega
        have D5 : D=5+Z := by omega
        left
        omega
      · by_cases nine : Z=9
        · have smallD : D≤5 := by omega
          omega
        · have b1 : b=1 := by omega
          have Dlinear : D+4=Z := by omega
          right
          omega
    have values : Y=2 ∨ Y=3 ∨ Y=6 ∨ Y=7 ∨ Y=8 ∨ Y=9 := by
      rcases ranges with hsmall | hmiddle | h18 <;> omega
    have six : Y=6 → t=1 := by
      intro y6
      rcases ranges with hsmall | hmiddle | h18 <;> omega
    have upper : Y=8 ∨ Y=9 → t=0 := by
      intro yy
      rcases yy with y8 | y9
      · rcases ranges with hsmall | hmiddle | h18 <;> omega
      · omega
    exact Or.inl ⟨l0,values,six,upper⟩
  · have inlet : 10≤Y+t ∧ Y+t<20 := by omega
    have rho0 : (D+v)/10=0 := by omega
    have Dlower : 5≤D := by omega
    have Dsmall : D+v<10 := by omega
    have Wlinear : W=2*D+v := by omega
    have Wlower : 10≤W := by omega
    have s1 : sigma=1 := by omega
    have Tlinear : T+4=W := by omega
    have Dupper : D≤6 := by omega
    have Zvalues : Z=0 ∨ Z=9 := by
      by_cases small : Z<9
      · have b0 : b=0 := by omega
        have D6 : D=6+Z := by omega
        left
        omega
      · by_cases nine : Z=9
        · exact Or.inr nine
        · have b1 : b=1 := by omega
          have Dlinear : D+3=Z := by omega
          omega
    have values : (Y=9 ∧ t=1) ∨ (Y=10 ∧ t=0) ∨ (Y=14 ∧ t=1) := by
      rcases Zvalues with z0 | z9 <;>
        by_cases small : Y<10 <;> omega
    exact Or.inr ⟨l1,values⟩


/-- The adjacent cells use exactly the concrete edges retained by the shared
supplier. Temporal feedback comes from the same fourth-last trace. -/
private theorem seven_head_fifth_chain
    (A L H : Nat → Nat → Nat) (f : FiveActualEdges A L H)
    (ha7 : A 11 1=7) (hb5 : A 11 2=5)
    (hc2 : A 11 3=2) (hd5 : A 11 4=5)
    (feedback : L 13 2+L 11 1=1 ∧ L 15 3=0) :
    SevenHeadFifthProfile (A 11 0) (L 11 0) (L 11 1) := by
  have bit111 : L 11 1≤1 := f.boundL 11 1
  have bit121 : L 12 1≤1 := f.boundL 12 1
  have lo110 : L 11 1=(A 11 0+L 11 0)/10 := f.low 11 0 (by omega)
  have lo111 : L 11 2=(A 11 1+L 11 1)/10 := f.low 11 1 (by omega)
  have lo112 : L 11 3=(A 11 2+L 11 2)/10 := f.low 11 2 (by omega)
  have lo113 : L 11 4=(A 11 3+L 11 3)/10 := f.low 11 3 (by omega)
  have low11 : L 11 2=0 ∧ L 11 3=0 ∧ L 11 4=0 := by omega
  have hi111 : H 11 1=(A 11 1+H 11 2)/10 := f.high 11 1 (by omega)
  have hi112 : H 11 2=(A 11 2+H 11 3)/10 := f.high 11 2 (by omega)
  have hi113 : H 11 3=(A 11 3+H 11 4)/10 := f.high 11 3 (by omega)
  have hi114 : H 11 4=(A 11 4+H 11 5)/10 := f.high 11 4 (by omega)
  have end11 : H 11 5=0 := f.end11
  have high11 : H 11 1=0 ∧ H 11 2=0 ∧ H 11 3=0 ∧ H 11 4=0 := by omega
  have odd110 : A 12 0=(A 11 0+L 11 0)%10+(A 11 0+H 11 1)%10 :=
    f.odd 11 (by omega) 0 (by omega)
  have fifth12 : A 12 0=(A 11 0+L 11 0)%10+A 11 0%10 := by
    simpa only [high11.1,Nat.add_zero] using odd110
  have odd111 : A 12 1=(A 11 1+L 11 1)%10+(A 11 1+H 11 2)%10 :=
    f.odd 11 (by omega) 1 (by omega)
  have odd112 : A 12 2=(A 11 2+L 11 2)%10+(A 11 2+H 11 3)%10 :=
    f.odd 11 (by omega) 2 (by omega)
  have odd113 : A 12 3=(A 11 3+L 11 3)%10+(A 11 3+H 11 4)%10 :=
    f.odd 11 (by omega) 3 (by omega)
  have odd114 : A 12 4=(A 11 4+L 11 4)%10+(A 11 4+H 11 5)%10 :=
    f.odd 11 (by omega) 4 (by omega)
  have row12 : A 12 1=14+L 11 1 ∧ A 12 2=10 ∧ A 12 3=4 ∧ A 12 4=10 := by
    omega
  have lo120 : L 12 1=(A 12 0+L 12 0)/10 := f.low 12 0 (by omega)
  have lo121 : L 12 2=(A 12 1+L 12 1)/10 := f.low 12 1 (by omega)
  have lo122 : L 12 3=(A 12 2+L 12 2)/10 := f.low 12 2 (by omega)
  have lo123 : L 12 4=(A 12 3+L 12 3)/10 := f.low 12 3 (by omega)
  have low12 : L 12 2=1 ∧ L 12 3=1 ∧ L 12 4=0 := by omega
  have hi121 : H 12 1=(A 12 1+H 12 2)/10 := f.high 12 1 (by omega)
  have hi122 : H 12 2=(A 12 2+H 12 3)/10 := f.high 12 2 (by omega)
  have hi123 : H 12 3=(A 12 3+H 12 4)/10 := f.high 12 3 (by omega)
  have hi124 : H 12 4=(A 12 4+H 12 5)/10 := f.high 12 4 (by omega)
  have end12 : H 12 5=1 := f.end12
  have high12 : H 12 1=1 ∧ H 12 2=1 ∧ H 12 3=0 ∧ H 12 4=1 := by omega
  have even121 : A 13 1=(A 12 1+L 12 1)%10+(A 12 0+H 12 1)%10 :=
    f.even 12 (by omega) 1 (by omega) (by omega)
  have fourth13 : A 13 1=(14+L 11 1+L 12 1)%10+(A 12 0+1)%10 := by
    simpa only [row12.1,high12.1] using even121
  have even122 : A 13 2=(A 12 2+L 12 2)%10+(A 12 1+H 12 2)%10 :=
    f.even 12 (by omega) 2 (by omega) (by omega)
  have even123 : A 13 3=(A 12 3+L 12 3)%10+(A 12 2+H 12 3)%10 :=
    f.even 12 (by omega) 3 (by omega) (by omega)
  have even124 : A 13 4=(A 12 4+L 12 4)%10+(A 12 3+H 12 4)%10 :=
    f.even 12 (by omega) 4 (by omega) (by omega)
  have row13 : A 13 2=6+L 11 1 ∧ A 13 3=5 ∧ A 13 4=5 := by omega
  have lo131 : L 13 2=(A 13 1+L 13 1)/10 := f.low 13 1 (by omega)
  have lo132 : L 13 3=(A 13 2+L 13 2)/10 := f.low 13 2 (by omega)
  have lo133 : L 13 4=(A 13 3+L 13 3)/10 := f.low 13 3 (by omega)
  have low13 : L 13 3=0 ∧ L 13 4=0 := by
    have fb := feedback.1
    omega
  have hi132 : H 13 2=(A 13 2+H 13 3)/10 := f.high 13 2 (by omega)
  have hi133 : H 13 3=(A 13 3+H 13 4)/10 := f.high 13 3 (by omega)
  have hi134 : H 13 4=(A 13 4+H 13 5)/10 := f.high 13 4 (by omega)
  have end13 : H 13 5=0 := f.end13
  have high13 : H 13 2=0 ∧ H 13 3=0 ∧ H 13 4=0 := by omega
  have odd131 : A 14 1=(A 13 1+L 13 1)%10+(A 13 1+H 13 2)%10 :=
    f.odd 13 (by omega) 1 (by omega)
  have fourth14 : A 14 1=(A 13 1+L 13 1)%10+A 13 1%10 := by
    simpa only [high13.1,Nat.add_zero] using odd131
  have odd132 : A 14 2=(A 13 2+L 13 2)%10+(A 13 2+H 13 3)%10 :=
    f.odd 13 (by omega) 2 (by omega)
  have odd133 : A 14 3=(A 13 3+L 13 3)%10+(A 13 3+H 13 4)%10 :=
    f.odd 13 (by omega) 3 (by omega)
  have odd134 : A 14 4=(A 13 4+L 13 4)%10+(A 13 4+H 13 5)%10 :=
    f.odd 13 (by omega) 4 (by omega)
  have row14 : A 14 2=13+L 11 1 ∧ A 14 3=10 ∧ A 14 4=10 := by
    have fb := feedback.1
    omega
  have lo141 : L 14 2=(A 14 1+L 14 1)/10 := f.low 14 1 (by omega)
  have hi142 : H 14 2=(A 14 2+H 14 3)/10 := f.high 14 2 (by omega)
  have hi143 : H 14 3=(A 14 3+H 14 4)/10 := f.high 14 3 (by omega)
  have hi144 : H 14 4=(A 14 4+H 14 5)/10 := f.high 14 4 (by omega)
  have end14 : H 14 5=0 := f.end14
  have high14 : H 14 2=1 := by omega
  have even142 : A 15 2=(A 14 2+L 14 2)%10+(A 14 1+H 14 2)%10 :=
    f.even 14 (by omega) 2 (by omega) (by omega)
  have third15 : A 15 2=(13+L 11 1+L 14 2)%10+(A 14 1+1)%10 := by
    simpa only [row14.1,high14] using even142
  have lo152 : L 15 3=(A 15 2+L 15 2)/10 := f.low 15 2 (by omega)
  exact seven_head_fifth_fiber
    (A 11 0) (L 11 0) (L 11 1) (A 12 0) (L 12 0) (L 12 1)
    (A 13 1) (L 13 1) (A 14 1) (L 14 1) (L 14 2) (A 15 2) (L 15 2)
    (f.boundA 11 0) (f.boundL 11 0) bit111 (f.boundA 12 0) (f.boundL 12 0)
    bit121 (f.boundL 13 1) (f.boundA 14 1) (f.boundL 14 1) (f.boundL 14 2)
    (f.boundL 15 2) lo110 fifth12 lo120 fourth13
    (by simpa only [lo131] using feedback.1) fourth14 lo141 third15
    (lo152.symm.trans feedback.2)

/-- A fifth-cell restriction from the same transported carries. The
phase-eleven and phase-fifteen inlets are identified by the temporal trace,
not chosen independently. -/
private theorem thirteen_head_fifth_fiber
    (Y t l Z u b D v W U sigma T V : Nat)
    (hYbound : Y≤18) (ht : t≤1) (hl : l≤1)
    (hZ : Z≤18) (hu : u≤1) (hb : b≤1) (hv : v≤1)
    (hW : W≤18) (hU : U≤1) (hsigma : sigma≤1) (hV : V≤1)
    (hin : l=(Y+t)/10)
    (hZimage : Z=(Y+t)%10+(Y+1)%10)
    (hbimage : b=(Z+u)/10)
    (hD : D=6+l+b+Z%10)
    (hrho : (D+v)/10+l≤1)
    (hWimage : W=(D+v)%10+D%10)
    (hsigmaimage : sigma=(W+U)/10)
    (hT : T=6+2*l+(D+v)/10+sigma+(W+1)%10)
    (hcarry : (T+V)/10=l) :
    ThirteenHeadFifthProfile Y t l := by
  have cases : l=0 ∨ l=1 := by omega
  rcases cases with l0 | l1
  · have inlet : Y+t<10 := by omega
    have smallT : T+V<10 := by omega
    have rangeD : 6≤D ∧ D≤16 := by omega
    have valuesD : D=9 ∨ D=10 ∨ D=14 ∨ D=15 := by
      by_cases small : D<9
      · have rho0 : (D+v)/10=0 := by omega
        have Wlinear : W=2*D+v := by omega
        have sigma1 : sigma=1 := by omega
        have Tlinear : T+2=W := by omega
        omega
      · by_cases middle : D≤10
        · omega
        · by_cases below14 : D<14
          · have rho1 : (D+v)/10=1 := by omega
            have Wlinear : W+20=2*D+v := by omega
            have sigma0 : sigma=0 := by omega
            have Tlinear : T=8+W := by omega
            omega
          · by_cases sixteen : D=16
            · have rho1 : (D+v)/10=1 := by omega
              have Wlinear : W=12+v := by omega
              have sigma1 : sigma=1 := by omega
              have Tlinear : T=11+v := by omega
              omega
            · omega
    have valuesZ : Z=3 ∨ Z=4 ∨ Z=8 ∨ Z=9 ∨
        Z=12 ∨ Z=13 ∨ Z=17 ∨ Z=18 := by
      by_cases small : Z<9
      · have b0 : b=0 := by omega
        have Dlinear : D=6+Z := by omega
        rcases valuesD with d9 | d10 | d14 | d15 <;> omega
      · by_cases nine : Z=9
        · omega
        · have b1 : b=1 := by omega
          have Dlinear : D+3=Z := by omega
          rcases valuesD with d9 | d10 | d14 | d15 <;> omega
    have pairs :
        (Y=1 ∧ t=0) ∨ (Y=1 ∧ t=1) ∨ (Y=3 ∧ t=1) ∨
        (Y=4 ∧ t=0) ∨ (Y=5 ∧ t=1) ∨ (Y=6 ∧ t=0) ∨
        (Y=8 ∧ t=0) ∨ (Y=8 ∧ t=1) ∨ (Y=9 ∧ t=0) := by
      by_cases nine : Y=9
      · omega
      · have Zlinear : Z=2*Y+t+1 := by omega
        rcases valuesZ with z3 | z4 | z8 | z9 | z12 | z13 | z17 | z18 <;> omega
    exact Or.inl ⟨l0,pairs⟩
  · have inlet : 10≤Y+t ∧ Y+t<20 := by omega
    have rho0 : (D+v)/10=0 := by omega
    have smallD : D+v<10 := by omega
    have valuesZ : Z=0 ∨ Z=1 ∨ Z=2 ∨ Z=10 ∨ Z=11 := by
      by_cases small : Z<9
      · have b0 : b=0 := by omega
        have Dlinear : D=7+Z := by omega
        omega
      · by_cases nine : Z=9
        · omega
        · have b1 : b=1 := by omega
          have Dlinear : D+2=Z := by omega
          omega
    have pairs :
        (Y=9 ∧ t=1) ∨ (Y=10 ∧ t=0) ∨ (Y=10 ∧ t=1) ∨
        (Y=14 ∧ t=1) ∨ (Y=15 ∧ t=0) := by
      by_cases nine : Y=9
      · omega
      · have Zlinear : Z+19=2*Y+t := by omega
        rcases valuesZ with z0 | z1 | z2 | z10 | z11 <;> omega
    exact Or.inr ⟨l1,pairs⟩

/-- The shared actual edges supply every fifth-cell coefficient and inlet.
The two reverse-carry positions at phase twelve remain distinct. -/
private theorem thirteen_head_fifth_chain
    (A L H : Nat → Nat → Nat) (f : FiveActualEdges A L H)
    (ha13 : A 11 1=13) (hb5 : A 11 2=5)
    (hc2 : A 11 3=2) (hd5 : A 11 4=5)
    (feedback : L 13 2+L 11 1≤1 ∧ L 15 3=L 11 1) :
    ThirteenHeadFifthProfile (A 11 0) (L 11 0) (L 11 1) := by
  have bit111 : L 11 1≤1 := f.boundL 11 1
  have bit121 : L 12 1≤1 := f.boundL 12 1
  have bit142 : L 14 2≤1 := f.boundL 14 2
  have lo110 : L 11 1=(A 11 0+L 11 0)/10 := f.low 11 0 (by omega)
  have lo111 : L 11 2=(A 11 1+L 11 1)/10 := f.low 11 1 (by omega)
  have lo112 : L 11 3=(A 11 2+L 11 2)/10 := f.low 11 2 (by omega)
  have lo113 : L 11 4=(A 11 3+L 11 3)/10 := f.low 11 3 (by omega)
  have low11 : L 11 2=1 ∧ L 11 3=0 ∧ L 11 4=0 := by omega
  have hi111 : H 11 1=(A 11 1+H 11 2)/10 := f.high 11 1 (by omega)
  have hi112 : H 11 2=(A 11 2+H 11 3)/10 := f.high 11 2 (by omega)
  have hi113 : H 11 3=(A 11 3+H 11 4)/10 := f.high 11 3 (by omega)
  have hi114 : H 11 4=(A 11 4+H 11 5)/10 := f.high 11 4 (by omega)
  have end11 : H 11 5=0 := f.end11
  have high11 : H 11 1=1 ∧ H 11 2=0 ∧ H 11 3=0 ∧ H 11 4=0 := by omega
  have odd110 : A 12 0=(A 11 0+L 11 0)%10+(A 11 0+H 11 1)%10 :=
    f.odd 11 (by omega) 0 (by omega)
  have fifth12 : A 12 0=(A 11 0+L 11 0)%10+(A 11 0+1)%10 := by
    simpa only [high11.1] using odd110
  have odd111 : A 12 1=(A 11 1+L 11 1)%10+(A 11 1+H 11 2)%10 :=
    f.odd 11 (by omega) 1 (by omega)
  have odd112 : A 12 2=(A 11 2+L 11 2)%10+(A 11 2+H 11 3)%10 :=
    f.odd 11 (by omega) 2 (by omega)
  have odd113 : A 12 3=(A 11 3+L 11 3)%10+(A 11 3+H 11 4)%10 :=
    f.odd 11 (by omega) 3 (by omega)
  have odd114 : A 12 4=(A 11 4+L 11 4)%10+(A 11 4+H 11 5)%10 :=
    f.odd 11 (by omega) 4 (by omega)
  have row12 : A 12 1=6+L 11 1 ∧ A 12 2=11 ∧ A 12 3=4 ∧ A 12 4=10 := by
    omega
  have lo120 : L 12 1=(A 12 0+L 12 0)/10 := f.low 12 0 (by omega)
  have lo121 : L 12 2=(A 12 1+L 12 1)/10 := f.low 12 1 (by omega)
  have lo122 : L 12 3=(A 12 2+L 12 2)/10 := f.low 12 2 (by omega)
  have lo123 : L 12 4=(A 12 3+L 12 3)/10 := f.low 12 3 (by omega)
  have low12 : L 12 2=0 ∧ L 12 3=1 ∧ L 12 4=0 := by omega
  have hi121 : H 12 1=(A 12 1+H 12 2)/10 := f.high 12 1 (by omega)
  have hi122 : H 12 2=(A 12 2+H 12 3)/10 := f.high 12 2 (by omega)
  have hi123 : H 12 3=(A 12 3+H 12 4)/10 := f.high 12 3 (by omega)
  have hi124 : H 12 4=(A 12 4+H 12 5)/10 := f.high 12 4 (by omega)
  have end12 : H 12 5=1 := f.end12
  have high12 : H 12 1=0 ∧ H 12 2=1 ∧ H 12 3=0 ∧ H 12 4=1 := by omega
  have even121 : A 13 1=(A 12 1+L 12 1)%10+(A 12 0+H 12 1)%10 :=
    f.even 12 (by omega) 1 (by omega) (by omega)
  have fourth13 : A 13 1=6+L 11 1+L 12 1+A 12 0%10 := by
    have hh := even121
    rw [row12.1,high12.1] at hh
    omega
  have even122 : A 13 2=(A 12 2+L 12 2)%10+(A 12 1+H 12 2)%10 :=
    f.even 12 (by omega) 2 (by omega) (by omega)
  have even123 : A 13 3=(A 12 3+L 12 3)%10+(A 12 2+H 12 3)%10 :=
    f.even 12 (by omega) 3 (by omega) (by omega)
  have even124 : A 13 4=(A 12 4+L 12 4)%10+(A 12 3+H 12 4)%10 :=
    f.even 12 (by omega) 4 (by omega) (by omega)
  have row13 : A 13 2=8+L 11 1 ∧ A 13 3=6 ∧ A 13 4=5 := by omega
  have lo131 : L 13 2=(A 13 1+L 13 1)/10 := f.low 13 1 (by omega)
  have lo132 : L 13 3=(A 13 2+L 13 2)/10 := f.low 13 2 (by omega)
  have lo133 : L 13 4=(A 13 3+L 13 3)/10 := f.low 13 3 (by omega)
  have low13 : L 13 3=0 ∧ L 13 4=0 := by
    have fb := feedback.1
    omega
  have hi132 : H 13 2=(A 13 2+H 13 3)/10 := f.high 13 2 (by omega)
  have hi133 : H 13 3=(A 13 3+H 13 4)/10 := f.high 13 3 (by omega)
  have hi134 : H 13 4=(A 13 4+H 13 5)/10 := f.high 13 4 (by omega)
  have end13 : H 13 5=0 := f.end13
  have high13 : H 13 2=0 ∧ H 13 3=0 ∧ H 13 4=0 := by omega
  have odd131 : A 14 1=(A 13 1+L 13 1)%10+(A 13 1+H 13 2)%10 :=
    f.odd 13 (by omega) 1 (by omega)
  have fourth14 : A 14 1=(A 13 1+L 13 1)%10+A 13 1%10 := by
    simpa only [high13.1,Nat.add_zero] using odd131
  have odd132 : A 14 2=(A 13 2+L 13 2)%10+(A 13 2+H 13 3)%10 :=
    f.odd 13 (by omega) 2 (by omega)
  have odd133 : A 14 3=(A 13 3+L 13 3)%10+(A 13 3+H 13 4)%10 :=
    f.odd 13 (by omega) 3 (by omega)
  have odd134 : A 14 4=(A 13 4+L 13 4)%10+(A 13 4+H 13 5)%10 :=
    f.odd 13 (by omega) 4 (by omega)
  have row14 : A 14 2=16+2*L 11 1+L 13 2 ∧ A 14 3=12 ∧ A 14 4=10 := by
    have fb := feedback.1
    omega
  have lo141 : L 14 2=(A 14 1+L 14 1)/10 := f.low 14 1 (by omega)
  have hi142 : H 14 2=(A 14 2+H 14 3)/10 := f.high 14 2 (by omega)
  have hi143 : H 14 3=(A 14 3+H 14 4)/10 := f.high 14 3 (by omega)
  have hi144 : H 14 4=(A 14 4+H 14 5)/10 := f.high 14 4 (by omega)
  have end14 : H 14 5=0 := f.end14
  have high14 : H 14 2=1 := by
    have fb := feedback.1
    omega
  have even142 : A 15 2=(A 14 2+L 14 2)%10+(A 14 1+H 14 2)%10 :=
    f.even 14 (by omega) 2 (by omega) (by omega)
  have third15 : A 15 2=
      6+2*L 11 1+L 13 2+L 14 2+(A 14 1+1)%10 := by
    have hh := even142
    have fb := feedback.1
    rw [row14.1,high14] at hh
    omega
  have lo152 : L 15 3=(A 15 2+L 15 2)/10 := f.low 15 2 (by omega)
  exact thirteen_head_fifth_fiber
    (A 11 0) (L 11 0) (L 11 1) (A 12 0) (L 12 0) (L 12 1)
    (A 13 1) (L 13 1) (A 14 1) (L 14 1) (L 14 2) (A 15 2) (L 15 2)
    (f.boundA 11 0) (f.boundL 11 0) bit111 (f.boundA 12 0) (f.boundL 12 0)
    bit121 (f.boundL 13 1) (f.boundA 14 1) (f.boundL 14 1) bit142
    (f.boundL 15 2) lo110 fifth12 lo120 fourth13
    (by simpa only [lo131] using feedback.1) fourth14 lo141
    (by simpa only [lo131] using third15)
    (lo152.symm.trans feedback.2)

/-- The additional actual fifth cell fixes the phase-thirteen carry in the
opposite direction to the temporal zero trace. All inlet bits are shared. -/
private theorem nine_three_tail_carry_one
    (A L H : Nat → Nat → Nat)
    (hL : ∀ u i, L u i≤1)
    (hlow : ∀ u i, i≤4 → L u (i+1)=(A u i+L u i)/10)
    (hhigh : ∀ u i, i≤4 → H u i=(A u i+H u (i+1))/10)
    (hend11 : H 11 5=0) (hend12 : H 12 5=1)
    (hodd11 : ∀ i, i≤4 →
      A 12 i=(A 11 i+L 11 i)%10+(A 11 i+H 11 (i+1))%10)
    (heven12 : A 13 1=(A 12 1+L 12 1)%10+(A 12 0+H 12 1)%10)
    (h0 : A 11 0=9) (h1 : A 11 1=3)
    (h2 : A 11 2=5) (h3 : A 11 3=2) (h4 : A 11 4=5)
    (ht : L 11 0=0) :
    L 11 1=0 ∧ L 13 2=1 := by
  have lo110 : L 11 1=(A 11 0+L 11 0)/10 := hlow 11 0 (by omega)
  have lo111 : L 11 2=(A 11 1+L 11 1)/10 := hlow 11 1 (by omega)
  have lo112 : L 11 3=(A 11 2+L 11 2)/10 := hlow 11 2 (by omega)
  have lo113 : L 11 4=(A 11 3+L 11 3)/10 := hlow 11 3 (by omega)
  have low11 : L 11 1=0 ∧ L 11 2=0 ∧ L 11 3=0 ∧ L 11 4=0 := by
    omega
  have hi111 : H 11 1=(A 11 1+H 11 2)/10 := hhigh 11 1 (by omega)
  have hi112 : H 11 2=(A 11 2+H 11 3)/10 := hhigh 11 2 (by omega)
  have hi113 : H 11 3=(A 11 3+H 11 4)/10 := hhigh 11 3 (by omega)
  have hi114 : H 11 4=(A 11 4+H 11 5)/10 := hhigh 11 4 (by omega)
  have high11 : H 11 1=0 ∧ H 11 2=0 ∧ H 11 3=0 ∧ H 11 4=0 := by
    omega
  have od110 : A 12 0=(A 11 0+L 11 0)%10+(A 11 0+H 11 1)%10 :=
    hodd11 0 (by omega)
  have od111 : A 12 1=(A 11 1+L 11 1)%10+(A 11 1+H 11 2)%10 :=
    hodd11 1 (by omega)
  have od112 : A 12 2=(A 11 2+L 11 2)%10+(A 11 2+H 11 3)%10 :=
    hodd11 2 (by omega)
  have od113 : A 12 3=(A 11 3+L 11 3)%10+(A 11 3+H 11 4)%10 :=
    hodd11 3 (by omega)
  have od114 : A 12 4=(A 11 4+L 11 4)%10+(A 11 4+H 11 5)%10 :=
    hodd11 4 (by omega)
  have row12 : A 12 0=18 ∧ A 12 1=6 ∧ A 12 2=10 ∧
      A 12 3=4 ∧ A 12 4=10 := by omega
  have lo120 : L 12 1=(A 12 0+L 12 0)/10 := hlow 12 0 (by omega)
  have bit120 : L 12 0≤1 := hL 12 0
  have low121 : L 12 1=1 := by omega
  have hi121 : H 12 1=(A 12 1+H 12 2)/10 := hhigh 12 1 (by omega)
  have hi122 : H 12 2=(A 12 2+H 12 3)/10 := hhigh 12 2 (by omega)
  have hi123 : H 12 3=(A 12 3+H 12 4)/10 := hhigh 12 3 (by omega)
  have hi124 : H 12 4=(A 12 4+H 12 5)/10 := hhigh 12 4 (by omega)
  have high121 : H 12 1=0 := by omega
  have fourth13 : A 13 1=15 := by omega
  have lo131 : L 13 2=(A 13 1+L 13 1)/10 := hlow 13 1 (by omega)
  have bit131 : L 13 1≤1 := hL 13 1
  exact ⟨low11.1,by omega⟩

/-- The SAME phase-eleven tail [9,3,5,2,5] cannot have entering low carry zero.
The trace through crop15 and both phase17 branches is reused once; the added
fifth cell uses only the actual phase11 and phase12 edges. -/
theorem returning_phase_eleven_nine_three_tail_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 5≤(R 0).length)
    (hf9 : capCell k R 11 5=9) (ha3 : capCell k R 11 4=3)
    (hb5 : capCell k R 11 3=5)
    (hc2 : capCell k R 11 2=2) (hd5 : capCell k R 11 1=5)
    (ht0 : lowAt (fullRow k R 11) (rightFrameAt 11).lowIn
      (3+(R 0).length)=0) : False := by
  let A := fifthCells k R
  let L := fifthLows k R
  let H := fifthHighs k R
  have f : FiveActualEdges A L H := returning_five_actual_edges k R hk h
  have hcap (i : Nat) (hi : i≤4) : A 11 i=capCell k R 11 (5-i) :=
    fifth_cell_cap k R hw 11 i hi
  have a0 : A 11 0=9 := (hcap 0 (by omega)).trans hf9
  have a1 : A 11 1=3 := (hcap 1 (by omega)).trans ha3
  have a2 : A 11 2=5 := (hcap 2 (by omega)).trans hb5
  have a3 : A 11 3=2 := (hcap 3 (by omega)).trans hc2
  have a4 : A 11 4=5 := (hcap 4 (by omega)).trans hd5
  have t0 : L 11 0=0 := ht0
  have adjacent := nine_three_tail_carry_one A L H f.boundL f.low f.high
    f.end11 f.end12 (f.odd 11 (by omega))
    (f.even 12 (by omega) 1 (by omega) (by omega)) a0 a1 a2 a3 a4 t0
  have l0 : fourthLastLowAtEleven k R=0 := by
    have hj : 3+(R 0).length+1=4+(R 0).length := by omega
    have hh := adjacent.1
    change lowAt (fullRow k R 11) (rightFrameAt 11).lowIn
      (3+(R 0).length+1)=0 at hh
    simpa only [hj,fourthLastLowAtEleven] using hh
  have zero := (returning_phase_eleven_five_trace
    k R hk h (by omega) hb5 hc2 hd5).2.1 ha3 l0
  have one : lowAt (fullRow k R 13) (rightFrameAt 13).lowIn
      (5+(R 0).length)=1 := by
    have hj : 3+(R 0).length+2=5+(R 0).length := by omega
    have hh := adjacent.2
    change lowAt (fullRow k R 13) (rightFrameAt 13).lowIn
      (3+(R 0).length+2)=1 at hh
    simpa only [hj] using hh
  omega

/-- A reusable fifth-cell condition for the SAME phase-eleven suffix
[Y,7,5,2,5]. Every displayed carry is read from this return. The condition
does not assert that any of its surviving alternatives is realizable. -/
theorem returning_phase_eleven_seven_head_fifth_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 5≤(R 0).length)
    (ha7 : capCell k R 11 4=7) (hb5 : capCell k R 11 3=5)
    (hc2 : capCell k R 11 2=2) (hd5 : capCell k R 11 1=5) :
    SevenHeadFifthProfile (capCell k R 11 5)
      (lowAt (fullRow k R 11) (rightFrameAt 11).lowIn (3+(R 0).length))
      (fourthLastLowAtEleven k R) := by
  let A := fifthCells k R
  let L := fifthLows k R
  let H := fifthHighs k R
  have f : FiveActualEdges A L H := returning_five_actual_edges k R hk h
  have hcap (i : Nat) (hi : i≤4) : A 11 i=capCell k R 11 (5-i) :=
    fifth_cell_cap k R hw 11 i hi
  have a1 : A 11 1=7 := (hcap 1 (by omega)).trans ha7
  have a2 : A 11 2=5 := (hcap 2 (by omega)).trans hb5
  have a3 : A 11 3=2 := (hcap 3 (by omega)).trans hc2
  have a4 : A 11 4=5 := (hcap 4 (by omega)).trans hd5
  have h1 : 3+(R 0).length+1=4+(R 0).length := by omega
  have h2 : 3+(R 0).length+2=5+(R 0).length := by omega
  have h3 : 3+(R 0).length+3=6+(R 0).length := by omega
  have feedback : L 13 2+L 11 1=1 ∧ L 15 3=0 := by
    have hh := (returning_phase_eleven_five_trace
      k R hk h (by omega) hb5 hc2 hd5).2.2.1 ha7
    simpa only [L,fifthLows,h1,h2,h3,fourthLastLowAtEleven] using hh
  have result := seven_head_fifth_chain A L H f a1 a2 a3 a4 feedback
  have a0 : A 11 0=capCell k R 11 5 := hcap 0 (by omega)
  have t0 : L 11 0=lowAt (fullRow k R 11) (rightFrameAt 11).lowIn
      (3+(R 0).length) := rfl
  have l1 : L 11 1=fourthLastLowAtEleven k R := by
    change lowAt (fullRow k R 11) (rightFrameAt 11).lowIn
      (3+(R 0).length+1)=_
    rw [h1] <;> rfl
  simpa only [a0,t0,l1] using result

/-- For the SAME phase-eleven tail [13,5,2,5], the actual temporal cut
forces a phase-thirteen carry bound and transports the phase-eleven entering
carry to phase fifteen. Both carries are read from this complete return. -/
theorem returning_phase_eleven_thirteen_head_carry_transport
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 4≤(R 0).length)
    (ha13 : capCell k R 11 4=13) (hb5 : capCell k R 11 3=5)
    (hc2 : capCell k R 11 2=2) (hd5 : capCell k R 11 1=5) :
    lowAt (fullRow k R 13) (rightFrameAt 13).lowIn
      (5+(R 0).length)+fourthLastLowAtEleven k R≤1 ∧
    lowAt (fullRow k R 15) (rightFrameAt 15).lowIn
      (6+(R 0).length)=fourthLastLowAtEleven k R := by
  exact (returning_phase_eleven_five_trace
    k R hk h hw hb5 hc2 hd5).2.2.2 ha13

/-- The actual tail [Y,13,5,2,5] inherits the transported carries and the
adjacent actual edge equations. No surviving pair is asserted to occur. -/
theorem returning_phase_eleven_thirteen_head_fifth_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 5≤(R 0).length)
    (ha13 : capCell k R 11 4=13) (hb5 : capCell k R 11 3=5)
    (hc2 : capCell k R 11 2=2) (hd5 : capCell k R 11 1=5) :
    ThirteenHeadFifthProfile (capCell k R 11 5)
      (lowAt (fullRow k R 11) (rightFrameAt 11).lowIn (3+(R 0).length))
      (fourthLastLowAtEleven k R) := by
  let A := fifthCells k R
  let L := fifthLows k R
  let H := fifthHighs k R
  have f : FiveActualEdges A L H := returning_five_actual_edges k R hk h
  have hcap (i : Nat) (hi : i≤4) : A 11 i=capCell k R 11 (5-i) :=
    fifth_cell_cap k R hw 11 i hi
  have a1 : A 11 1=13 := (hcap 1 (by omega)).trans ha13
  have a2 : A 11 2=5 := (hcap 2 (by omega)).trans hb5
  have a3 : A 11 3=2 := (hcap 3 (by omega)).trans hc2
  have a4 : A 11 4=5 := (hcap 4 (by omega)).trans hd5
  have h1 : 3+(R 0).length+1=4+(R 0).length := by omega
  have h2 : 3+(R 0).length+2=5+(R 0).length := by omega
  have h3 : 3+(R 0).length+3=6+(R 0).length := by omega
  have feedback : L 13 2+L 11 1≤1 ∧ L 15 3=L 11 1 := by
    have hh := returning_phase_eleven_thirteen_head_carry_transport
      k R hk h (by omega) ha13 hb5 hc2 hd5
    simpa only [L,fifthLows,h1,h2,h3,fourthLastLowAtEleven] using hh
  have result := thirteen_head_fifth_chain A L H f a1 a2 a3 a4 feedback
  have a0 : A 11 0=capCell k R 11 5 := hcap 0 (by omega)
  have t0 : L 11 0=lowAt (fullRow k R 11) (rightFrameAt 11).lowIn
      (3+(R 0).length) := rfl
  have l1 : L 11 1=fourthLastLowAtEleven k R := by
    change lowAt (fullRow k R 11) (rightFrameAt 11).lowIn
      (3+(R 0).length+1)=_
    rw [h1] <;> rfl
  simpa only [a0,t0,l1] using result

#print axioms returning_phase_eleven_seven_head_fifth_profile
#print axioms returning_phase_eleven_five_head_profile
#print axioms returning_phase_eleven_nine_three_tail_impossible
#print axioms returning_phase_nine_lower_inlet_correlation

#print axioms returning_phase_eleven_thirteen_head_carry_transport
#print axioms returning_phase_eleven_thirteen_head_fifth_profile

end NeutralNineCap.EightBulkPhaseElevenFiveHeadProfile
