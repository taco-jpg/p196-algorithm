import P196.NeutralNineCap.EightBulkPhaseEightThirdFamilyRestriction
import P196.NeutralNineCap.EightBulkPhaseEightNineSuffixBridge

/-!
Necessary fifth-cell and actual-carry restrictions for the SAME third
Phase8 family. The proof follows actual phases8--18, including crop15.
The two imported new modules are pending source dependencies. The
accepted Phase8 module and original102 records remain separate custody;
no executable merged context is asserted.

The reference fourth-last subfamily supplies its fifth-last fiber
without neighboring equality. Exceptional scalar survivors are necessary
conditions, not witnesses of a return. This source is uncompiled.
-/
namespace NeutralNineCap.EightBulkPhaseEightFifthCellRestriction

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkEvenTerminalBoundary
open NeutralNineCap.EightBulkWidthTwoScalarObstruction
open NeutralNineCap.EightBulkPhaseEightSuffixRestriction
open NeutralNineCap.EightBulkPhaseEightThirdFamilyRestriction
open NeutralNineCap.EightBulkPhaseEightNineSuffixBridge

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

macro "existingFifthOddOneTen" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhaseEightThirdFamilyRestriction
    `NeutralNineCap.EightBulkPhaseEightThirdFamilyRestriction.odd_one_ten_fiber))

macro "existingFifthEvenZeroFive" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhaseEightThirdFamilyRestriction
    `NeutralNineCap.EightBulkPhaseEightThirdFamilyRestriction.even_zero_five_fiber))

macro "existingFifthOddFourNineThirteen" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhaseEightThirdFamilyRestriction
    `NeutralNineCap.EightBulkPhaseEightThirdFamilyRestriction.odd_four_nine_thirteen_fiber))

macro "existingFifthReferencePair" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhaseEightThirdFamilyRestriction
    `NeutralNineCap.EightBulkPhaseEightThirdFamilyRestriction.reference_pair_step))

macro "existingFifthOddRaw" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhaseEightSuffixRestriction
    `NeutralNineCap.EightBulkPhaseEightSuffixRestriction.odd_raw_terminal_cell))

macro "existingFifthMiddleGet" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.middle_get))

macro "existingFifthPorts" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkRotation
    `NeutralNineCap.EightBulkRotation.port_facts))

macro "existingFifthWidth" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPrefixReturn
    `NeutralNineCap.EightBulkPrefixReturn.periodic_width))

macro "existingFifthEdge" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPrefixReturn
    `NeutralNineCap.EightBulkPrefixReturn.periodic_edge))

macro "existingFifthCellBound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.cell_bound))

macro "existingFifthLowBound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.low_bound))

macro "existingFifthLowSucc" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.low_succ))

macro "existingFifthHighSucc" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.high_succ))

macro "existingFifthAppendGet" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.append_get_right))

macro "existingFifthReverseHead" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhaseEightSuffixRestriction
    `NeutralNineCap.EightBulkPhaseEightSuffixRestriction.reverse_head_at_last))

macro "existingFifthOddExit" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhaseEightSuffixRestriction
    `NeutralNineCap.EightBulkPhaseEightSuffixRestriction.odd_terminal_exit_zero))

/-- The correlated phase-nine fourth/third-last pair and actual inlet. -/
def LateFiber (t s v f : Nat) : Prop :=
  (t=10 ∧ s=0 ∧ ((v=1 ∧ f=1) ∨ (v=2 ∧ f=0) ∨ v=6)) ∨
  (t=11 ∧ s=0 ∧ (v=3 ∨ (v=4 ∧ f=0) ∨ (v=7 ∧ f=1) ∨
    v=8 ∨ (v=9 ∧ f=0))) ∨
  (t=12 ∧ s=0 ∧ (v=2 ∨ (v=4 ∧ f=0) ∨ (v=6 ∧ f=1) ∨
    (v=7 ∧ f=0) ∨ (v=9 ∧ f=0))) ∨
  (t=14 ∧ s=1 ∧ ((v=9 ∧ f=1) ∨ (v=11 ∧ f=1) ∨
    (v=12 ∧ f=0) ∨ (v=14 ∧ f=0) ∨ v=16)) ∨
  (t=15 ∧ s=1 ∧ (v=13 ∨ (v=17 ∧ f=1) ∨ v=18))

/-- A projection of the complete phase11-through18 terminal trace. -/
private def PhaseElevenFiber (p Y l : Nat) : Prop :=
  (p=2 ∧ ((Y=0 ∧ l=1) ∨ Y=1 ∨ Y=5 ∨ (Y=6 ∧ l=0))) ∨
  (p=4 ∧ (Y=10 ∨ (Y=11 ∧ l=0) ∨ (Y=12 ∧ l=1) ∨ Y=13)) ∨
  (p=6 ∧ ((Y=10 ∧ l=1) ∨ Y=11 ∨ Y=15 ∨ (Y=16 ∧ l=0)))

/-- The fourth-last family and fifth-last predecessor restrictions.
The complete LateFiber and the displayed scan equations are retained
separately by FifthProfile; this cover does not discard their correlations. -/
def FifthCover (a b z d e : Nat) : Prop :=
  ((a=5 ∨ a=14) ∧ (z=1 ∨ z=10)) ∨
  ((a=6 ∨ a=15) ∧ (z=1 ∨ z=2 ∨ z=3 ∨ z=10 ∨ z=11 ∨ z=12)) ∨
  (a=7 ∧ (z=0 ∨ z=2 ∨ z=11)) ∨
  (a=16 ∧ (z=0 ∨ z=2 ∨ z=9 ∨ z=11)) ∨
  (a=9 ∧ b=5 ∧ e=0 ∧ (z=0 ∨ z=2 ∨ z=3 ∨ z=5 ∨ z=7)) ∨
  (a=18 ∧ (z=0 ∨ z=2 ∨ z=3 ∨ z=5 ∨ z=7 ∨
    (z=9 ∧ d=1) ∨ z=11 ∨ z=12 ∨ z=14 ∨ z=16))

/-- Every symbol denotes an actual coefficient or forward carry from
the same return. No inlet is detached from its predecessor equation. -/
def FifthProfile (a b z d e v f t s : Nat) : Prop :=
  FourthProfile a b t e s ∧
  e=(z+d)/10 ∧
  v=(a+e)%10+(z+(a+b/10)/10)%10 ∧
  s=(v+f)/10 ∧
  LateFiber t s v f ∧ FifthCover a b z d e

private theorem bit_cases (x : Nat) (hx : x≤1) : x=0 ∨ x=1 := by omega

private theorem one_ten_terminal (x l : Nat) (hx : x≤18) (hl : l≤1)
    (ht : 1=(x+l)/10+x%10) : x=1 ∨ x=10 := by
  have hf := terminal_fiber 1 0 x l (by omega) hx hl
    (by simpa only [Nat.add_zero] using ht)
  simpa [terminalBase] using hf.2

private theorem even246_fiber (x l y : Nat) (hx : x≤18) (hl : l≤1)
    (hy : y=2 ∨ y=4 ∨ y=6)
    (he : y=(x+l)/10+(x+1)%10) :
    x=1 ∨ x=10 ∨ x=3 ∨ x=12 ∨ x=5 ∨ x=14 := by
  rcases hy with hy | hy | hy
  · have hf := terminal_fiber 2 1 x l (by omega) hx hl (by omega)
    have hh : x=1 ∨ x=10 := by simpa [terminalBase] using hf.2
    omega
  · have hf := terminal_fiber 4 1 x l (by omega) hx hl (by omega)
    have hh : x=3 ∨ x=12 := by simpa [terminalBase] using hf.2
    omega
  · have hf := terminal_fiber 6 1 x l (by omega) hx hl (by omega)
    have hh : x=5 ∨ x=14 := by simpa [terminalBase] using hf.2
    omega

private theorem offset246_fiber (x l y : Nat) (hx : x≤18) (hl : l≤1)
    (hy : y=2 ∨ y=4 ∨ y=6)
    (he : y=1+(x+l)/10+x%10) :
    x=1 ∨ x=10 ∨ x=3 ∨ x=12 ∨ x=5 ∨ x=14 := by
  rcases hy with hy | hy | hy
  · have hf := terminal_fiber 1 0 x l (by omega) hx hl (by simpa only [Nat.add_zero] using (show 1=(x+l)/10+x%10 by omega))
    have hh : x=1 ∨ x=10 := by simpa [terminalBase] using hf.2
    omega
  · have hf := terminal_fiber 3 0 x l (by omega) hx hl (by simpa only [Nat.add_zero] using (show 3=(x+l)/10+x%10 by omega))
    have hh : x=3 ∨ x=12 := by simpa [terminalBase] using hf.2
    omega
  · have hf := terminal_fiber 5 0 x l (by omega) hx hl (by simpa only [Nat.add_zero] using (show 5=(x+l)/10+x%10 by omega))
    have hh : x=5 ∨ x=14 := by simpa [terminalBase] using hf.2
    omega

private theorem low_three_fiber (z r F : Nat) (hz : z≤18) (hr : r≤1)
    (hF : F=1 ∨ F=2 ∨ F=3)
    (he : F=(z+r)/10+z%10) :
    z=1 ∨ z=10 ∨ z=2 ∨ z=11 ∨ z=3 ∨ z=12 := by
  rcases hF with hF | hF | hF
  · have hf := terminal_fiber 1 0 z r (by omega) hz hr (by simpa only [Nat.add_zero] using (show 1=(z+r)/10+z%10 by omega))
    have hh : z=1 ∨ z=10 := by simpa [terminalBase] using hf.2
    omega
  · have hf := terminal_fiber 2 0 z r (by omega) hz hr (by simpa only [Nat.add_zero] using (show 2=(z+r)/10+z%10 by omega))
    have hh : z=2 ∨ z=11 := by simpa [terminalBase] using hf.2
    omega
  · have hf := terminal_fiber 3 0 z r (by omega) hz hr (by simpa only [Nat.add_zero] using (show 3=(z+r)/10+z%10 by omega))
    have hh : z=3 ∨ z=12 := by simpa [terminalBase] using hf.2
    omega

private theorem high_three_fiber (z r F : Nat) (hz : z≤18) (hr : r≤1)
    (hF : F=2 ∨ F=3 ∨ F=4)
    (he : F=(z+r)/10+(z+1)%10) :
    z=1 ∨ z=10 ∨ z=2 ∨ z=11 ∨ z=3 ∨ z=12 := by
  rcases hF with hF | hF | hF
  · have hf := terminal_fiber 2 1 z r (by omega) hz hr (by omega)
    have hh : z=1 ∨ z=10 := by simpa [terminalBase] using hf.2
    omega
  · have hf := terminal_fiber 3 1 z r (by omega) hz hr (by omega)
    have hh : z=2 ∨ z=11 := by simpa [terminalBase] using hf.2
    omega
  · have hf := terminal_fiber 4 1 z r (by omega) hz hr (by omega)
    have hh : z=3 ∨ z=12 := by simpa [terminalBase] using hf.2
    omega

/-- The raw crop15 terminal is used before the interior penultimate.
The later even16 and odd17/even18 terminals restrict the actual last15. -/
private theorem cropped_last_profile
    (T l exit15 q r d16 l16 d17 e17 d18 f18 : Nat)
    (hl : l≤1) (hexit15 : exit15≤1)
    (hq : q≤18) (hr : r≤1) (hl16 : l16≤1)
    (he17 : e17≤1) (hd18 : d18≤18) (hf18 : f18≤1)
    (hlow15 : exit15=(T+l)/10)
    (hcrop : q=(T+l)%10+T%10)
    (hraw : d16=10+exit15)
    (hlow16 : l16=(q+r)/10)
    (hterm16 : 2=(d16+l16)/10+(d16+1)%10)
    (hev16 : d17=(d16+l16)%10+(q+(d16+1)/10)%10)
    (hex17 : (d17+e17)/10=0)
    (hod17 : d18=(d17+e17)%10+d17%10)
    (hterm18 : 1=(d18+f18)/10+d18%10) :
    T=2 ∨ T=4 ∨ T=6 := by
  have fixed16 : d16=10 ∧ exit15=0 := by omega
  have last18 := one_ten_terminal d18 f18 hd18 hf18 hterm18
  have last17 := existingFifthOddOneTen d17 e17 d18 he17 hex17 hod17 last18
  have d17cases : d17=0 ∨ d17=5 := by omega
  have ev : d17=(q+r)/10+(q+1)%10 := by omega
  have qcases := existingFifthEvenZeroFive q r d17 hq hr d17cases ev
  have Tcases := existingFifthOddFourNineThirteen T l q hl (by omega) hcrop qcases
  omega

private theorem middle_two_projection
    (Y l Z r P s V tau T : Nat)
    (hY : Y≤18) (hl : l≤1) (hZ : Z≤18) (hr : r≤1)
    (hs : s≤1) (hV : V≤18) (htau : tau≤1)
    (hcutY : (Y+l)/10=0)
    (hZeq : Z=(Y+l)%10+Y%10)
    (hP : P=4+(Z+r)/10+Z%10)
    (hcutP : (P+s)/10=0)
    (hVeq : V=(P+s)%10+P%10)
    (hTeq : T=(V+tau)/10+(V+1)%10)
    (hT : T=2 ∨ T=4 ∨ T=6) :
    (Y=0 ∧ l=1) ∨ Y=1 ∨ Y=5 ∨ (Y=6 ∧ l=0) := by
  have vf := even246_fiber V tau T hV htau hT hTeq
  have pc : P=0 ∨ P=1 ∨ P=2 ∨ P=5 ∨ P=6 ∨ P=7 := by omega
  have fc : (Z+r)/10+Z%10=1 ∨
      (Z+r)/10+Z%10=2 ∨ (Z+r)/10+Z%10=3 := by omega
  have zc := low_three_fiber Z r ((Z+r)/10+Z%10) hZ hr fc rfl
  omega

private theorem middle_six_projection
    (Y l Z r P s V tau T : Nat)
    (hY : Y≤18) (hl : l≤1) (hZ : Z≤18) (hr : r≤1)
    (hs : s≤1) (hV : V≤18) (htau : tau≤1)
    (hcutY : (Y+l)/10=1)
    (hZeq : Z=(Y+l)%10+Y%10)
    (hP : P=3+(Z+r)/10+(Z+1)%10)
    (hcutP : (P+s)/10=0)
    (hVeq : V=(P+s)%10+P%10)
    (hTeq : T=(V+tau)/10+(V+1)%10)
    (hT : T=2 ∨ T=4 ∨ T=6) :
    (Y=10 ∧ l=1) ∨ Y=11 ∨ Y=15 ∨ (Y=16 ∧ l=0) := by
  have vf := even246_fiber V tau T hV htau hT hTeq
  have pc : P=0 ∨ P=1 ∨ P=2 ∨ P=5 ∨ P=6 ∨ P=7 := by omega
  have fc : (Z+r)/10+(Z+1)%10=2 ∨
      (Z+r)/10+(Z+1)%10=3 ∨ (Z+r)/10+(Z+1)%10=4 := by omega
  have zc := high_three_fiber Z r ((Z+r)/10+(Z+1)%10) hZ hr fc rfl
  omega

private theorem middle_four_projection
    (Y l Z r P s V tau T : Nat)
    (hY : Y≤18) (hl : l≤1) (hZ : Z≤18) (hr : r≤1)
    (hP18 : P≤18) (hs : s≤1) (hV : V≤18) (htau : tau≤1)
    (hcutY : (Y+l)/10=1)
    (hZeq : Z=(Y+l)%10+Y%10)
    (hcutZ : (Z+r)/10=0)
    (hP : P=9+(Z+1)%10)
    (hcutP : (P+s)/10=1)
    (hVeq : V=(P+s)%10+P%10)
    (hTeq : T=1+(V+tau)/10+V%10)
    (hT : T=2 ∨ T=4 ∨ T=6) :
    Y=10 ∨ (Y=11 ∧ l=0) ∨ (Y=12 ∧ l=1) ∨ Y=13 := by
  have vf := offset246_fiber V tau T hV htau hT hTeq
  have pc : P=10 ∨ P=11 ∨ P=12 ∨ P=15 ∨ P=16 ∨ P=17 := by omega
  have zc : Z=0 ∨ Z=1 ∨ Z=2 ∨ Z=5 ∨ Z=6 ∨ Z=7 := by omega
  omega

/-- Every intermediate is a selected actual cell or carry, not an
independently chosen replacement inlet. -/
private theorem middle_tail_projection
    (p Y l lp Z Q r R P D s E V d14 tau I T : Nat)
    (hp : p=2 ∨ p=4 ∨ p=6)
    (hY : Y≤18) (hl : l≤1) (hlp : lp≤1)
    (hZ : Z≤18) (hQ : Q≤18) (hr : r≤1) (hR : R≤1)
    (hP : P≤18) (hs : s≤1) (hE : E≤1)
    (hV : V≤18) (hd14 : d14≤18) (htau : tau≤1) (hI : I≤1)
    (loY : lp=(Y+l)/10)
    (odY : Z=(Y+l)%10+Y%10)
    (odP : Q=(p+lp)%10+p%10)
    (loZ : R=(Z+r)/10)
    (evP : P=(Q+R)%10+(Z+(Q+1)/10)%10)
    (evD : D=(Q+R)/10+(Q+1)%10)
    (loP : E=(P+s)/10)
    (exit13 : (D+E)/10=0)
    (odV : V=(P+s)%10+(P+D/10)%10)
    (odD : d14=(D+E)%10+D%10)
    (loV : I=(V+tau)/10)
    (term14 : 1=(d14+I)/10+d14%10)
    (evT : T=(d14+I)%10+(V+d14/10)%10)
    (hT : T=2 ∨ T=4 ∨ T=6) :
    PhaseElevenFiber p Y l := by
  have last14 := one_ten_terminal d14 I hd14 hI term14
  have pair13 := existingFifthOddOneTen D E d14 hE exit13 odD last14
  have dc : D=0 ∨ D=5 := by omega
  have qc := existingFifthEvenZeroFive Q R D hQ hR dc evD
  have qnorm : Q=2*p+lp := by rcases hp with hp | hp | hp <;> omega
  rcases hp with hp2 | hp4 | hp6
  · have q4 : Q=4 := by omega
    have lp0 : lp=0 := by omega
    have d5 : D=5 := by omega
    have e0 : E=0 := by omega
    have d10 : d14=10 := by omega
    have pnorm : P=4+(Z+r)/10+Z%10 := by omega
    have vnorm : V=(P+s)%10+P%10 := by omega
    have tnorm : T=(V+tau)/10+(V+1)%10 := by omega
    have hy := middle_two_projection Y l Z r P s V tau T
      hY hl hZ hr hs hV htau (by omega) odY pnorm (by omega) vnorm tnorm hT
    exact Or.inl ⟨hp2,hy⟩
  · have q9 : Q=9 := by omega
    have lp1 : lp=1 := by omega
    have d0 : D=0 := by omega
    have r0 : R=0 := by omega
    have e1 : E=1 := by omega
    have d1 : d14=1 := by omega
    have pnorm : P=9+(Z+1)%10 := by omega
    have vnorm : V=(P+s)%10+P%10 := by omega
    have tnorm : T=1+(V+tau)/10+V%10 := by omega
    have hy := middle_four_projection Y l Z r P s V tau T
      hY hl hZ hr hP hs hV htau (by omega) odY (by omega)
      pnorm (by omega) vnorm tnorm hT
    exact Or.inr (Or.inl ⟨hp4,hy⟩)
  · have q13 : Q=13 := by omega
    have lp1 : lp=1 := by omega
    have d5 : D=5 := by omega
    have e0 : E=0 := by omega
    have d10 : d14=10 := by omega
    have pnorm : P=3+(Z+r)/10+(Z+1)%10 := by omega
    have vnorm : V=(P+s)%10+P%10 := by omega
    have tnorm : T=(V+tau)/10+(V+1)%10 := by omega
    have hy := middle_six_projection Y l Z r P s V tau T
      hY hl hZ hr hs hV htau (by omega) odY pnorm (by omega) vnorm tnorm hT
    exact Or.inr (Or.inr ⟨hp6,hy⟩)

private theorem value18_cases (v : Nat) (hv : v≤18) :
    v=0 ∨ v=1 ∨ v=2 ∨ v=3 ∨ v=4 ∨ v=5 ∨ v=6 ∨ v=7 ∨ v=8 ∨ v=9 ∨ v=10 ∨ v=11 ∨ v=12 ∨ v=13 ∨ v=14 ∨ v=15 ∨ v=16 ∨ v=17 ∨ v=18 := by omega

private theorem ten_projection (v f u g0 g Y : Nat)
    (hv : v≤18) (hf : f≤1) (hg0 : g0≤1) (hg : g≤1)
    (hcut : (v+f)/10=0)
    (hu : u=(v+f)%10+(v+1)%10)
    (hgdef : g=(u+g0)/10)
    (hYdef : Y=(1+g)%10+(u+0)%10)
    (hY : Y=0 ∨ Y=1 ∨ Y=5 ∨ Y=6) :
    (v=1 ∧ f=1) ∨ (v=2 ∧ f=0) ∨ v=6 := by
  have vc := value18_cases v hv
  rcases vc with hv0 | hv1 | hv2 | hv3 | hv4 | hv5 | hv6 | hv7 | hv8 | hv9 | hv10 | hv11 | hv12 | hv13 | hv14 | hv15 | hv16 | hv17 | hv18 <;> omega

private theorem eleven_projection (v f u g0 g Y : Nat)
    (hv : v≤18) (hf : f≤1) (hg0 : g0≤1) (hg : g≤1)
    (hcut : (v+f)/10=0)
    (hu : u=(v+f)%10+(v+1)%10)
    (hgdef : g=(u+g0)/10)
    (hYdef : Y=(3+g)%10+(u+0)%10)
    (hY : Y=10 ∨ Y=11 ∨ Y=12 ∨ Y=13) :
    v=3 ∨ (v=4 ∧ f=0) ∨ (v=7 ∧ f=1) ∨ v=8 ∨ (v=9 ∧ f=0) := by
  have vc := value18_cases v hv
  rcases vc with hv0 | hv1 | hv2 | hv3 | hv4 | hv5 | hv6 | hv7 | hv8 | hv9 | hv10 | hv11 | hv12 | hv13 | hv14 | hv15 | hv16 | hv17 | hv18 <;> omega

private theorem twelve_projection (v f u g0 g Y : Nat)
    (hv : v≤18) (hf : f≤1) (hg0 : g0≤1) (hg : g≤1)
    (hcut : (v+f)/10=0)
    (hu : u=(v+f)%10+(v+1)%10)
    (hgdef : g=(u+g0)/10)
    (hYdef : Y=(5+g)%10+(u+0)%10)
    (hY : Y=10 ∨ Y=11 ∨ Y=15 ∨ Y=16) :
    v=2 ∨ (v=4 ∧ f=0) ∨ (v=6 ∧ f=1) ∨ (v=7 ∧ f=0) ∨ (v=9 ∧ f=0) := by
  have vc := value18_cases v hv
  rcases vc with hv0 | hv1 | hv2 | hv3 | hv4 | hv5 | hv6 | hv7 | hv8 | hv9 | hv10 | hv11 | hv12 | hv13 | hv14 | hv15 | hv16 | hv17 | hv18 <;> omega

private theorem fourteen_projection (v f u g0 g Y : Nat)
    (hv : v≤18) (hf : f≤1) (hg0 : g0≤1) (hg : g≤1)
    (hcut : (v+f)/10=1)
    (hu : u=(v+f)%10+(v+1)%10)
    (hgdef : g=(u+g0)/10)
    (hYdef : Y=(10+g)%10+(u+1)%10)
    (hY : Y=0 ∨ Y=1 ∨ Y=5 ∨ Y=6) :
    (v=9 ∧ f=1) ∨ (v=11 ∧ f=1) ∨ (v=12 ∧ f=0) ∨ (v=14 ∧ f=0) ∨ v=16 := by
  have vc := value18_cases v hv
  rcases vc with hv0 | hv1 | hv2 | hv3 | hv4 | hv5 | hv6 | hv7 | hv8 | hv9 | hv10 | hv11 | hv12 | hv13 | hv14 | hv15 | hv16 | hv17 | hv18 <;> omega

private theorem fifteen_projection (v f u g0 g Y : Nat)
    (hv : v≤18) (hf : f≤1) (hg0 : g0≤1) (hg : g≤1)
    (hcut : (v+f)/10=1)
    (hu : u=(v+f)%10+(v+1)%10)
    (hgdef : g=(u+g0)/10)
    (hYdef : Y=(12+g)%10+(u+1)%10)
    (hY : Y=10 ∨ Y=11 ∨ Y=12 ∨ Y=13) :
    v=13 ∨ (v=17 ∧ f=1) ∨ v=18 := by
  have vc := value18_cases v hv
  rcases vc with hv0 | hv1 | hv2 | hv3 | hv4 | hv5 | hv6 | hv7 | hv8 | hv9 | hv10 | hv11 | hv12 | hv13 | hv14 | hv15 | hv16 | hv17 | hv18 <;> omega

private theorem starting_projection
    (t s v f u x g0 g Y p l : Nat)
    (hm : (t=10 ∧ s=0) ∨ (t=11 ∧ s=0) ∨
      (t=12 ∧ s=0) ∨ (t=14 ∧ s=1) ∨ (t=15 ∧ s=1))
    (hv : v≤18) (hf : f≤1) (hg0 : g0≤1) (hg : g≤1)
    (hcut : s=(v+f)/10)
    (hu : u=(v+f)%10+(v+1)%10)
    (hx : x=(t+s)%10+(t+1)%10)
    (hgdef : g=(u+g0)/10)
    (hYdef : Y=(x+g)%10+(u+x/10)%10)
    (hpdef : p=1+(x+g)/10+x%10)
    (hprofile : PhaseElevenFiber p Y l) :
    LateFiber t s v f := by
  unfold PhaseElevenFiber at hprofile
  rcases hm with ⟨ht,hs⟩ | ⟨ht,hs⟩ | ⟨ht,hs⟩ | ⟨ht,hs⟩ | ⟨ht,hs⟩
  · have hx1 : x=1 := by omega
    have hp2 : p=2 := by omega
    have hy : Y=0 ∨ Y=1 ∨ Y=5 ∨ Y=6 := by omega
    have hvf := ten_projection v f u g0 g Y hv hf hg0 hg (by omega) hu hgdef (by simpa only [hx1] using hYdef) hy
    exact Or.inl ⟨ht,hs,hvf⟩
  · have hx3 : x=3 := by omega
    have hp4 : p=4 := by omega
    have hy : Y=10 ∨ Y=11 ∨ Y=12 ∨ Y=13 := by omega
    have hvf := eleven_projection v f u g0 g Y hv hf hg0 hg (by omega) hu hgdef (by simpa only [hx3] using hYdef) hy
    exact Or.inr (Or.inl ⟨ht,hs,hvf⟩)
  · have hx5 : x=5 := by omega
    have hp6 : p=6 := by omega
    have hy : Y=10 ∨ Y=11 ∨ Y=15 ∨ Y=16 := by omega
    have hvf := twelve_projection v f u g0 g Y hv hf hg0 hg (by omega) hu hgdef (by simpa only [hx5] using hYdef) hy
    exact Or.inr (Or.inr (Or.inl ⟨ht,hs,hvf⟩))
  · have hx10 : x=10 := by omega
    have hp2 : p=2 := by omega
    have hy : Y=0 ∨ Y=1 ∨ Y=5 ∨ Y=6 := by omega
    have hvf := fourteen_projection v f u g0 g Y hv hf hg0 hg (by omega) hu hgdef (by simpa only [hx10] using hYdef) hy
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ht,hs,hvf⟩)))
  · have hx12 : x=12 := by omega
    have hp4 : p=4 := by omega
    have hy : Y=10 ∨ Y=11 ∨ Y=12 ∨ Y=13 := by omega
    have hvf := fifteen_projection v f u g0 g Y hv hf hg0 hg (by omega) hu hgdef (by simpa only [hx12] using hYdef) hy
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨ht,hs,hvf⟩)))

private theorem fifth_cover_projection
    (a b z d e v f t s : Nat)
    (hz : z≤18) (hd : d≤1) (he : e≤1) (hf : f≤1)
    (hb : b=5 ∨ b=14)
    (hfour : FourthProfile a b t e s)
    (hin : e=(z+d)/10)
    (himage : v=(a+e)%10+(z+(a+b/10)/10)%10)
    (hlate : LateFiber t s v f) :
    FifthCover a b z d e := by
  unfold FourthProfile at hfour
  unfold LateFiber at hlate
  rcases hfour with ⟨ha,ht,hs⟩ | ⟨ha,ht,hs⟩ | ⟨ha,ht,hs⟩ |
    ⟨ha,ht,hs⟩ | ⟨ha,hb5,ht,hs⟩
  · have hz1 : z=1 ∨ z=10 := by
      rcases ha with ha | ha <;> rcases hb with hb | hb <;> omega
    exact Or.inl ⟨ha,hz1⟩
  · have hzc : z=1 ∨ z=2 ∨ z=3 ∨ z=10 ∨ z=11 ∨ z=12 := by
      rcases ha with ha | ha <;> rcases hb with hb | hb <;> omega
    exact Or.inr (Or.inl ⟨ha,hzc⟩)
  · rcases ha with ha7 | ha16
    · have hzc : z=0 ∨ z=2 ∨ z=11 := by
        rcases hb with hb | hb <;> omega
      exact Or.inr (Or.inr (Or.inl ⟨ha7,hzc⟩))
    · have hzc : z=0 ∨ z=2 ∨ z=9 ∨ z=11 := by
        rcases hb with hb | hb <;> omega
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ha16,hzc⟩)))
  · have hzc : z=0 ∨ z=2 ∨ z=3 ∨ z=5 ∨ z=7 ∨
        (z=9 ∧ d=1) ∨ z=11 ∨ z=12 ∨ z=14 ∨ z=16 := by
      rcases hb with hb | hb <;> omega
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ha,hzc⟩))))
  · have he0 : e=0 := by omega
    have hzc : z=0 ∨ z=2 ∨ z=3 ∨ z=5 ∨ z=7 := by omega
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha,hb5,he0,hzc⟩))))

private theorem fifth_family_scalar
    (A L H : Nat → Nat → Nat) (z d : Nat)
    (hA : ∀ u i, A u i≤18) (hL : ∀ u i, L u i≤1)
    (hlow : ∀ u i, i≤3 → L u (i+1)=(A u i+L u i)/10)
    (hhigh : ∀ u i, i≤3 → H u i=(A u i+H u (i+1))/10)
    (h8 : H 8 4=0) (h9 : H 9 4=0) (h10 : H 10 4=1)
    (h11 : H 11 4=0) (h12 : H 12 4=1) (h13 : H 13 4=0)
    (h14 : H 14 4=0) (h16 : H 16 4=1) (h17 : H 17 4=0)
    (hodd : ∀ u, u=9 ∨ u=11 ∨ u=13 ∨ u=17 → ∀ i, i≤3 →
      A (u+1) i=(A u i+L u i)%10+(A u i+H u (i+1))%10)
    (heven : ∀ u, u=8 ∨ u=10 ∨ u=12 ∨ u=14 ∨ u=16 →
      ∀ i, 1≤i → i≤3 →
      A (u+1) i=(A u i+L u i)%10+(A u (i-1)+H u i)%10)
    (hd8 : A 8 3=10)
    (hb : A 8 1=5 ∨ A 8 1=14)
    (hc : A 8 2=5 ∨ A 8 2=14)
    (hfour : FourthProfile (A 8 0) (A 8 1) (A 9 1) (L 8 0) (L 9 1))
    (raw16 : A 16 3=10+L 15 4)
    (crop15 : A 16 2=(A 15 3+L 15 3)%10+A 15 3%10)
    (term14 : 1=L 14 4+A 14 3%10)
    (term16 : 2=L 16 4+(A 16 3+1)%10)
    (term18 : 1=L 18 4+A 18 3%10)
    (exit13 : L 13 4=0) (exit17 : L 17 4=0)
    (hz : z≤18) (hd : d≤1)
    (inlet8 : L 8 0=(z+d)/10)
    (edge80 : A 9 0=(A 8 0+L 8 0)%10+(z+H 8 0)%10) :
    FifthProfile (A 8 0) (A 8 1) z d (L 8 0)
      (A 9 0) (L 9 0) (A 9 1) (L 9 1) := by
  have hm : (A 9 1=10 ∧ L 9 1=0) ∨ (A 9 1=11 ∧ L 9 1=0) ∨
      (A 9 1=12 ∧ L 9 1=0) ∨ (A 9 1=14 ∧ L 9 1=1) ∨
      (A 9 1=15 ∧ L 9 1=1) := by
    have he := hL 8 0
    unfold FourthProfile at hfour
    omega
  have lo81 : L 8 2=(A 8 1+L 8 1)/10 := hlow 8 1 (by omega)
  have lo82 : L 8 3=(A 8 2+L 8 2)/10 := hlow 8 2 (by omega)
  have hi83 : H 8 3=(10+0)/10 := by
    simpa only [hd8,h8] using hhigh 8 3 (by omega)
  have high83 : H 8 3=1 := hi83
  have hi82 : H 8 2=(A 8 2+1)/10 := by
    simpa only [high83] using hhigh 8 2 (by omega)
  have hi81 : H 8 1=(A 8 1+H 8 2)/10 := hhigh 8 1 (by omega)
  have high81 : H 8 1=A 8 1/10 := by
    rcases hb with hb | hb <;> rcases hc with hc | hc <;> omega
  have hi80 : H 8 0=(A 8 0+A 8 1/10)/10 := by
    simpa only [high81] using hhigh 8 0 (by omega)
  have ev82 : A 9 2=(A 8 2+L 8 2)%10+(A 8 1+H 8 2)%10 :=
    heven 8 (Or.inl rfl) 2 (by omega) (by omega)
  have ev83 : A 9 3=(10+L 8 3)%10+(A 8 2+1)%10 := by
    simpa only [hd8,high83] using heven 8 (Or.inl rfl) 3 (by omega) (by omega)
  obtain ⟨a92,a93⟩ := existingFifthReferencePair (A 8 1) (A 8 2)
    (L 8 1) (L 8 2) (L 8 3) (H 8 2) (A 9 2) (A 9 3)
    hb hc (hL 8 1) lo81 lo82 hi82 ev82 ev83
  have lo90 : L 9 1=(A 9 0+L 9 0)/10 := hlow 9 0 (by omega)
  have lo91 : L 9 2=(A 9 1+L 9 1)/10 := hlow 9 1 (by omega)
  have l92 : L 9 2=1 := by rcases hm with hm | hm | hm | hm | hm <;> omega
  have lo92 : L 9 3=(10+1)/10 := by
    simpa only [a92,l92] using hlow 9 2 (by omega)
  have l93 : L 9 3=1 := lo92
  have hi93 : H 9 3=(6+0)/10 := by
    simpa only [a93,h9] using hhigh 9 3 (by omega)
  have high93 : H 9 3=0 := hi93
  have hi92 : H 9 2=(10+0)/10 := by
    simpa only [a92,high93] using hhigh 9 2 (by omega)
  have high92 : H 9 2=1 := hi92
  have hi91 : H 9 1=(A 9 1+1)/10 := by
    simpa only [high92] using hhigh 9 1 (by omega)
  have high91 : H 9 1=1 := by rcases hm with hm | hm | hm | hm | hm <;> omega
  have od90 : A 10 0=(A 9 0+L 9 0)%10+(A 9 0+1)%10 := by
    simpa only [high91] using hodd 9 (Or.inl rfl) 0 (by omega)
  have od91 : A 10 1=(A 9 1+L 9 1)%10+(A 9 1+1)%10 := by
    simpa only [high92] using hodd 9 (Or.inl rfl) 1 (by omega)
  have od92 : A 10 2=(10+1)%10+(10+0)%10 := by
    simpa only [a92,l92,high93] using hodd 9 (Or.inl rfl) 2 (by omega)
  have a102 : A 10 2=1 := od92
  have od93 : A 10 3=(6+1)%10+(6+0)%10 := by
    simpa only [a93,l93,h9] using hodd 9 (Or.inl rfl) 3 (by omega)
  have a103 : A 10 3=13 := od93

  have lo100 : L 10 1=(A 10 0+L 10 0)/10 := hlow 10 0 (by omega)
  have lo101 : L 10 2=(A 10 1+L 10 1)/10 := hlow 10 1 (by omega)
  have lo102 : L 10 3=(1+L 10 2)/10 := by
    simpa only [a102] using hlow 10 2 (by omega)
  have l103 : L 10 3=0 := by have hb := hL 10 2; omega
  have hi103 : H 10 3=(13+1)/10 := by
    simpa only [a103,h10] using hhigh 10 3 (by omega)
  have high103 : H 10 3=1 := hi103
  have hi102 : H 10 2=(1+1)/10 := by
    simpa only [a102,high103] using hhigh 10 2 (by omega)
  have high102 : H 10 2=0 := hi102
  have hi101 : H 10 1=A 10 1/10 := by
    simpa only [high102,Nat.add_zero] using hhigh 10 1 (by omega)
  have ev101 : A 11 1=(A 10 1+L 10 1)%10+(A 10 0+A 10 1/10)%10 := by
    simpa only [hi101] using heven 10 (Or.inr (Or.inl rfl)) 1 (by omega) (by omega)
  have ev102 : A 11 2=(1+L 10 2)%10+A 10 1%10 := by
    simpa only [a102,high102,Nat.add_zero] using heven 10 (Or.inr (Or.inl rfl)) 2 (by omega) (by omega)
  have ev102norm : A 11 2=1+(A 10 1+L 10 1)/10+A 10 1%10 := by
    have hb := hL 10 2
    have hm : (1+L 10 2)%10=1+L 10 2 := by omega
    simpa only [hm,lo101] using ev102
  have pc : A 11 2=2 ∨ A 11 2=4 ∨ A 11 2=6 := by
    have hb := hL 10 1
    rcases hm with hm | hm | hm | hm | hm <;> omega
  have ev103 : A 11 3=(13+0)%10+(1+1)%10 := by
    simpa only [a103,l103,a102,high103] using heven 10 (Or.inr (Or.inl rfl)) 3 (by omega) (by omega)
  have a113 : A 11 3=5 := ev103

  have lo111 : L 11 2=(A 11 1+L 11 1)/10 := hlow 11 1 (by omega)
  have lo112 : L 11 3=(A 11 2+L 11 2)/10 := hlow 11 2 (by omega)
  have l113 : L 11 3=0 := by have hb := hL 11 2; rcases pc with pc | pc | pc <;> omega
  have hi113 : H 11 3=(5+0)/10 := by
    simpa only [a113,h11] using hhigh 11 3 (by omega)
  have high113 : H 11 3=0 := hi113
  have hi112 : H 11 2=A 11 2/10 := by
    simpa only [high113,Nat.add_zero] using hhigh 11 2 (by omega)
  have high112 : H 11 2=0 := by rcases pc with pc | pc | pc <;> omega
  have od111 : A 12 1=(A 11 1+L 11 1)%10+A 11 1%10 := by
    simpa only [high112,Nat.add_zero] using hodd 11 (Or.inr (Or.inl rfl)) 1 (by omega)
  have od112 : A 12 2=(A 11 2+L 11 2)%10+A 11 2%10 := by
    simpa only [high113,Nat.add_zero] using hodd 11 (Or.inr (Or.inl rfl)) 2 (by omega)
  have od113 : A 12 3=(5+0)%10+(5+0)%10 := by
    simpa only [a113,l113,h11] using hodd 11 (Or.inr (Or.inl rfl)) 3 (by omega)
  have a123 : A 12 3=10 := od113

  have lo121 : L 12 2=(A 12 1+L 12 1)/10 := hlow 12 1 (by omega)
  have lo122 : L 12 3=(A 12 2+L 12 2)/10 := hlow 12 2 (by omega)
  have hi123 : H 12 3=(10+1)/10 := by
    simpa only [a123,h12] using hhigh 12 3 (by omega)
  have high123 : H 12 3=1 := hi123
  have hi122 : H 12 2=(A 12 2+1)/10 := by
    simpa only [high123] using hhigh 12 2 (by omega)
  have ev122 : A 13 2=(A 12 2+L 12 2)%10+(A 12 1+(A 12 2+1)/10)%10 := by
    simpa only [hi122] using heven 12 (Or.inr (Or.inr (Or.inl rfl))) 2 (by omega) (by omega)
  have ev123 : A 13 3=(10+L 12 3)%10+(A 12 2+1)%10 := by
    simpa only [a123,high123] using heven 12 (Or.inr (Or.inr (Or.inl rfl))) 3 (by omega) (by omega)
  have ev123norm : A 13 3=(A 12 2+L 12 2)/10+(A 12 2+1)%10 := by
    have hb := hL 12 3
    have hm : (10+L 12 3)%10=L 12 3 := by omega
    simpa only [hm,lo122] using ev123
  have lo132 : L 13 3=(A 13 2+L 13 2)/10 := hlow 13 2 (by omega)
  have lo133 : L 13 4=(A 13 3+L 13 3)/10 := hlow 13 3 (by omega)
  have hi133 : H 13 3=A 13 3/10 := by
    simpa only [h13,Nat.add_zero] using hhigh 13 3 (by omega)
  have od132 : A 14 2=(A 13 2+L 13 2)%10+(A 13 2+A 13 3/10)%10 := by
    simpa only [hi133] using hodd 13 (Or.inr (Or.inr (Or.inl rfl))) 2 (by omega)
  have od133 : A 14 3=(A 13 3+L 13 3)%10+A 13 3%10 := by
    simpa only [h13,Nat.add_zero] using hodd 13 (Or.inr (Or.inr (Or.inl rfl))) 3 (by omega)
  have lo142 : L 14 3=(A 14 2+L 14 2)/10 := hlow 14 2 (by omega)
  have lo143 : L 14 4=(A 14 3+L 14 3)/10 := hlow 14 3 (by omega)
  have hi143 : H 14 3=A 14 3/10 := by
    simpa only [h14,Nat.add_zero] using hhigh 14 3 (by omega)
  have ev143 : A 15 3=(A 14 3+L 14 3)%10+(A 14 2+A 14 3/10)%10 := by
    simpa only [hi143] using heven 14 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) 3 (by omega) (by omega)

  have lo153 : L 15 4=(A 15 3+L 15 3)/10 := hlow 15 3 (by omega)
  have lo162 : L 16 3=(A 16 2+L 16 2)/10 := hlow 16 2 (by omega)
  have lo163 : L 16 4=(A 16 3+L 16 3)/10 := hlow 16 3 (by omega)
  have hi163 : H 16 3=(A 16 3+1)/10 := by
    simpa only [h16] using hhigh 16 3 (by omega)
  have ev163 : A 17 3=(A 16 3+L 16 3)%10+(A 16 2+(A 16 3+1)/10)%10 := by
    simpa only [hi163] using heven 16 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) 3 (by omega) (by omega)
  have lo173 : L 17 4=(A 17 3+L 17 3)/10 := hlow 17 3 (by omega)
  have od173 : A 18 3=(A 17 3+L 17 3)%10+A 17 3%10 := by
    simpa only [h17,Nat.add_zero] using hodd 17 (Or.inr (Or.inr (Or.inr rfl))) 3 (by omega)
  have lo183 : L 18 4=(A 18 3+L 18 3)/10 := hlow 18 3 (by omega)
  have last15 := cropped_last_profile
    (A 15 3) (L 15 3) (L 15 4) (A 16 2) (L 16 2)
    (A 16 3) (L 16 3) (A 17 3) (L 17 3) (A 18 3) (L 18 3)
    (hL 15 3) (hL 15 4) (hA 16 2) (hL 16 2) (hL 16 3)
    (hL 17 3) (hA 18 3) (hL 18 3)
    lo153 crop15 raw16 lo162 (by simpa only [lo163] using term16)
    ev163 (lo173.symm.trans exit17) od173 (by simpa only [lo183] using term18)
  have phase11 := middle_tail_projection
    (A 11 2) (A 11 1) (L 11 1) (L 11 2)
    (A 12 1) (A 12 2) (L 12 1) (L 12 2)
    (A 13 2) (A 13 3) (L 13 2) (L 13 3)
    (A 14 2) (A 14 3) (L 14 2) (L 14 3) (A 15 3)
    pc (hA 11 1) (hL 11 1) (hL 11 2) (hA 12 1) (hA 12 2)
    (hL 12 1) (hL 12 2) (hA 13 2) (hL 13 2) (hL 13 3)
    (hA 14 2) (hA 14 3) (hL 14 2) (hL 14 3)
    lo111 od111 od112 lo121 ev122 ev123norm lo132
    (lo133.symm.trans exit13) od132 od133 lo142
    (by simpa only [lo143] using term14) ev143 last15
  have late := starting_projection
    (A 9 1) (L 9 1) (A 9 0) (L 9 0) (A 10 0) (A 10 1)
    (L 10 0) (L 10 1) (A 11 1) (A 11 2) (L 11 1)
    hm (hA 9 0) (hL 9 0) (hL 10 0) (hL 10 1)
    lo90 od90 od91 lo100 ev101 ev102norm phase11
  have image : A 9 0=(A 8 0+L 8 0)%10+(z+(A 8 0+A 8 1/10)/10)%10 := by
    simpa only [hi80] using edge80
  have cover := fifth_cover_projection (A 8 0) (A 8 1) z d (L 8 0)
    (A 9 0) (L 9 0) (A 9 1) (L 9 1)
    hz hd (hL 8 0) (hL 9 0) hb hfour inlet8 image late
  exact ⟨hfour,inlet8,image,lo90,late,cover⟩

/-- Exact necessary fifth-cell profile for the SAME positive return.
The fifth cell and every displayed carry lie inside or at the boundary
of the original complete row; no equal-pair premise is used. -/
theorem returning_phase_eight_third_family_fifth_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 5≤(R 0).length)
    (hb : capCell k R 8 3=5 ∨ capCell k R 8 3=14)
    (hc : capCell k R 8 2=5 ∨ capCell k R 8 2=14) :
    FifthProfile (capCell k R 8 4) (capCell k R 8 3)
      (capCell k R 8 5) (capLow k R 8 5) (capLow k R 8 4)
      (capCell k R 9 4) (capLow k R 9 4)
      (capCell k R 9 3) (capLow k R 9 3) := by
  let Q := fun u => fullRow k R u
  let j := 4+(R 0).length
  let A := fun u i => cell (Q u) (j+i)
  let L := fun u i => lowAt (Q u) (rightFrameAt u).lowIn (j+i)
  let H := fun u i => highAt (Q u) (rightFrameAt u).highIn (j+i)
  let z := cell (Q 8) (j-1)
  let zlow := lowAt (Q 8) (rightFrameAt 8).lowIn (j-1)
  have hedge (u : Nat) : Accept (rightFrameAt u) (Q u) (Q (u+1)) :=
    existingFifthEdge k R hk h u
  have hlen (u : Nat) : (Q u).length=j+4 := by
    have hb := (existingFifthPorts u).1
    have hr := existingFifthWidth k R hk h u
    simp only [Q,fullRow,List.length_append,hb,hr,j] <;> omega
  have hcrop (u : Nat) (hu : (8≤u ∧ u≤14) ∨ (16≤u ∧ u≤18)) :
      (rightFrameAt u).targetLeft.length=0 := by
    have hc : u=8 ∨ u=9 ∨ u=10 ∨ u=11 ∨ u=12 ∨ u=13 ∨
        u=14 ∨ u=16 ∨ u=17 ∨ u=18 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hA (u i : Nat) : A u i≤18 :=
    existingFifthCellBound (Q u) (hedge u).1 (j+i)
  have hL (u i : Nat) : L u i≤1 :=
    existingFifthLowBound (Q u) (hedge u).1 (rightFrameAt u).lowIn
      (j+i) (low_in_le u)
  have hlow (u i : Nat) (hi : i≤3) :
      L u (i+1)=(A u i+L u i)/10 := by
    have hh := existingFifthLowSucc (Q u) (rightFrameAt u).lowIn (j+i)
      (by rw [hlen]; omega)
    simpa only [A,L,Nat.add_assoc] using hh
  have hhigh (u i : Nat) (hi : i≤3) :
      H u i=(A u i+H u (i+1))/10 := by
    have hh := existingFifthHighSucc (Q u) (rightFrameAt u).highIn (j+i)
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
    existingFifthReverseHead (Q u) (j+3) (by rw [hlen] <;> omega)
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
      have hh := existingFifthOddRaw (Q 15) (rightFrameAt 15).lowIn 0
        (5+exitCarry (Q 15) (rightFrameAt 15).lowIn) 5
      omega
    have hout := (hedge 15).2.2.1
    change frameWindow (rightFrameAt 15) (Q 15)=
      (rightFrameAt 15).targetLeft++Q 16++[] at hout
    have hc : (rightFrameAt 15).targetLeft.length=1 := rfl
    have hj : (rightFrameAt 15).targetLeft.length+(j+3)=(Q 15).length := by
      rw [hc,hlen]
      omega
    have hm := existingFifthMiddleGet (rightFrameAt 15).targetLeft (Q 16) []
      (j+3) (by rw [hlen]; omega)
    rw [hj] at hm
    have hh := congrArg (fun W : List Nat => W.getD (Q 15).length 0) hout
    have ht : (frameWindow (rightFrameAt 15) (Q 15)).getD (Q 15).length 0=A 16 3 :=
      hh.trans hm
    rw [hlowEnd]
    exact ht.symm.trans hraw
  have term14 : 1=L 14 4+A 14 3%10 := by
    have ht := even_edge_last_output 14 (periodicRow (304*k) R 14) (Q 15)
      (by rw [existingFifthWidth k R hk h 14]; omega) (hedge 14)
      (by rfl) (by rfl) (by change (Q 14).length=(Q 15).length; rw [hlen,hlen])
    change 5=4+exitCarry (Q 14) (rightFrameAt 14).lowIn+
      ((Q 14).reverse.headD 0+0)%10 at ht
    simp only [Nat.add_zero,←hlowEnd 14,hlast 14] at ht
    omega
  have term16 : 2=L 16 4+(A 16 3+1)%10 := by
    have ht := even_edge_last_output 16 (periodicRow (304*k) R 16) (Q 17)
      (by rw [existingFifthWidth k R hk h 16]; omega) (hedge 16)
      (by rfl) (by rfl) (by change (Q 16).length=(Q 17).length; rw [hlen,hlen])
    change 2=0+exitCarry (Q 16) (rightFrameAt 16).lowIn+
      ((Q 16).reverse.headD 0+1)%10 at ht
    simpa only [Nat.zero_add,←hlowEnd 16,hlast 16] using ht
  have term18 : 1=L 18 4+A 18 3%10 := by
    have ht := even_edge_last_output 18 (periodicRow (304*k) R 18) (Q 19)
      (by rw [existingFifthWidth k R hk h 18]; omega) (hedge 18)
      (by rfl) (by rfl) (by change (Q 18).length=(Q 19).length; rw [hlen,hlen])
    change 5=4+exitCarry (Q 18) (rightFrameAt 18).lowIn+
      ((Q 18).reverse.headD 0+0)%10 at ht
    simp only [Nat.add_zero,←hlowEnd 18,hlast 18] at ht
    omega
  have exit17 : L 17 4=0 := by
    rw [hlowEnd]
    exact existingFifthOddExit (rightFrameAt 17) (Q 17) (Q 18) 2
      (low_in_le 17) (hedge 17) (by rw [hlen,hlen])
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have hz : z≤18 := existingFifthCellBound (Q 8) (hedge 8).1 (j-1)
  have hzlow : zlow≤1 :=
    existingFifthLowBound (Q 8) (hedge 8).1 (rightFrameAt 8).lowIn
      (j-1) (low_in_le 8)
  have inlet8 : L 8 0=(z+zlow)/10 := by
    have hh := existingFifthLowSucc (Q 8) (rightFrameAt 8).lowIn (j-1)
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
  have exit13 : L 13 4=0 := by
    rw [hlowEnd]
    exact existingFifthOddExit (rightFrameAt 13) (Q 13) (Q 14) 2
      (low_in_le 13) (hedge 13) (by rw [hlen,hlen])
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have hcap (u i : Nat) (hi : i≤3) : A u i=capCell k R u (4-i) := by
    have hb : (word u).length=8 := (existingFifthPorts u).1
    have hj : j+i=(word u).length+((R 0).length-(4-i)) := by
      dsimp [j]
      omega
    change (word u++periodicRow (304*k) R u).getD (j+i) 0=
      (periodicRow (304*k) R u).getD ((R 0).length-(4-i)) 0
    rw [hj]
    exact existingFifthAppendGet (word u) (periodicRow (304*k) R u)
      ((R 0).length-(4-i))
  have hlowcap (u i : Nat) (hi : i≤3) : L u i=capLow k R u (4-i) := by
    have hj : j+i=8+(R 0).length-(4-i) := by dsimp [j]; omega
    change lowAt (Q u) (rightFrameAt u).lowIn (j+i)=
      lowAt (Q u) (rightFrameAt u).lowIn (8+(R 0).length-(4-i))
    exact congrArg (fun n => lowAt (Q u) (rightFrameAt u).lowIn n) hj
  have hzcap : z=capCell k R 8 5 := by
    have hb : (word 8).length=8 := (existingFifthPorts 8).1
    have hj : j-1=(word 8).length+((R 0).length-5) := by dsimp [j]; omega
    change (word 8++periodicRow (304*k) R 8).getD (j-1) 0=
      (periodicRow (304*k) R 8).getD ((R 0).length-5) 0
    rw [hj]
    exact existingFifthAppendGet (word 8) (periodicRow (304*k) R 8)
      ((R 0).length-5)
  have hzlowcap : zlow=capLow k R 8 5 := by
    have hj : j-1=8+(R 0).length-5 := by dsimp [j]; omega
    change lowAt (Q 8) (rightFrameAt 8).lowIn (j-1)=
      lowAt (Q 8) (rightFrameAt 8).lowIn (8+(R 0).length-5)
    exact congrArg (fun n => lowAt (Q 8) (rightFrameAt 8).lowIn n) hj
  have hc80 : A 8 0=capCell k R 8 4 := hcap 8 0 (by omega)
  have hc81 : A 8 1=capCell k R 8 3 := hcap 8 1 (by omega)
  have hc82 : A 8 2=capCell k R 8 2 := hcap 8 2 (by omega)
  have hc83 : A 8 3=capCell k R 8 1 := hcap 8 3 (by omega)
  have hc90 : A 9 0=capCell k R 9 4 := hcap 9 0 (by omega)
  have hc91 : A 9 1=capCell k R 9 3 := hcap 9 1 (by omega)
  have hl80 : L 8 0=capLow k R 8 4 := hlowcap 8 0 (by omega)
  have hl90 : L 9 0=capLow k R 9 4 := hlowcap 9 0 (by omega)
  have hl91 : L 9 1=capLow k R 9 3 := hlowcap 9 1 (by omega)
  have hw4 : 4≤(R 0).length := by omega
  have hd8 : A 8 3=10 :=
    hc83.trans (returning_phase_eight_suffix_alternatives k R hk h hw4).1
  have hb8 : A 8 1=5 ∨ A 8 1=14 := by simpa only [hc81] using hb
  have hc8 : A 8 2=5 ∨ A 8 2=14 := by simpa only [hc82] using hc
  have hfour : FourthProfile (A 8 0) (A 8 1) (A 9 1) (L 8 0) (L 9 1) := by
    simpa only [hc80,hc81,hc91,hl80,hl91] using
      returning_phase_eight_third_family_fourth_profile k R hk h hw4 hb hc
  have result := fifth_family_scalar A L H z zlow hA hL hlow hhigh
    (by rw [hhighEnd] <;> rfl) (by rw [hhighEnd] <;> rfl)
    (by rw [hhighEnd] <;> rfl) (by rw [hhighEnd] <;> rfl)
    (by rw [hhighEnd] <;> rfl) (by rw [hhighEnd] <;> rfl)
    (by rw [hhighEnd] <;> rfl) (by rw [hhighEnd] <;> rfl)
    (by rw [hhighEnd] <;> rfl)
    hodd heven hd8 hb8 hc8 hfour raw16 crop15 term14 term16 term18
    exit13 exit17 hz hzlow inlet8 edge80
  simpa only [hc80,hc81,hc90,hc91,hl80,hl90,hl91,hzcap,hzlowcap] using result

/-- The three independent reference-valued cells force their actual
fifth-last predecessor. Neighboring equality is not a premise. -/
theorem returning_phase_eight_reference_family_predecessor
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 5≤(R 0).length)
    (ha : capCell k R 8 4=5 ∨ capCell k R 8 4=14)
    (hb : capCell k R 8 3=5 ∨ capCell k R 8 3=14)
    (hc : capCell k R 8 2=5 ∨ capCell k R 8 2=14) :
    capCell k R 8 5=1 ∨ capCell k R 8 5=10 := by
  have hp := returning_phase_eight_third_family_fifth_profile k R hk h hw hb hc
  have cover := hp.2.2.2.2.2
  unfold FifthCover at cover
  omega

/-- This supplies the reviewed bridge for the entire reference-valued
third subfamily, including unequal fourth/third-last cells. All three
reference-value premises remain explicit on the SAME original return. -/
theorem returning_phase_eight_reference_family_supplies_phase_nine_suffix
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 5≤(R 0).length)
    (ha : capCell k R 8 4=5 ∨ capCell k R 8 4=14)
    (hb : capCell k R 8 3=5 ∨ capCell k R 8 3=14)
    (hc : capCell k R 8 2=5 ∨ capCell k R 8 2=14) :
    PhaseNineFourCellSuffix k R := by
  have hd := (returning_phase_eight_suffix_alternatives k R hk h (by omega)).1
  have hz := returning_phase_eight_reference_family_predecessor k R hk h hw ha hb hc
  exact (returning_phase_nine_suffix_iff_phase_eight_fiber k R hk h hw).mpr
    ⟨hd,hz,ha,hb,hc⟩

#print axioms returning_phase_eight_third_family_fifth_profile
#print axioms returning_phase_eight_reference_family_predecessor
#print axioms returning_phase_eight_reference_family_supplies_phase_nine_suffix

end NeutralNineCap.EightBulkPhaseEightFifthCellRestriction
