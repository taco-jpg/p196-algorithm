import P196.NeutralNineCap.EightBulkLocalColumns
import P196.NeutralNineCap.EightBulkEvenTerminalBoundary
import P196.NeutralNineCap.EightBulkWidthTwoScalarObstruction

/-! Actual phase-eleven and phase-nine tail obstructions for the SAME
complete positive 304*k return. Every scalar carry is supplied by the
actual forward or reverse scan. The phase-fifteen crop is used at its
true source and target coordinates. No clock observation, adjacent-pair
supplier, or realization of a candidate suffix is assumed.

SOURCE ONLY: this module has not been compiled.
-/
namespace NeutralNineCap.EightBulkPhaseElevenTailRestriction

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

macro "existingPhaseElevenPorts" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkRotation
    `NeutralNineCap.EightBulkRotation.port_facts))

macro "existingPhaseElevenWidth" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPrefixReturn
    `NeutralNineCap.EightBulkPrefixReturn.periodic_width))

macro "existingPhaseElevenEdge" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPrefixReturn
    `NeutralNineCap.EightBulkPrefixReturn.periodic_edge))

macro "existingPhaseElevenCellBound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.cell_bound))

macro "existingPhaseElevenLowBound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.low_bound))

macro "existingPhaseElevenLowSucc" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.low_succ))

macro "existingPhaseElevenHighSucc" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.high_succ))

macro "existingPhaseElevenAppendGet" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.append_get_right))

macro "existingPhaseElevenMiddleGet" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.middle_get))

macro "existingPhaseElevenZipGet" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.zip_get))

macro "existingPhaseElevenZipTerminal" : term =>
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
    have hg := existingPhaseElevenAppendGet P.reverse [a] 0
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
  have hz := existingPhaseElevenZipTerminal (digits Q F.lowIn)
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
  have hz := existingPhaseElevenZipGet (digits Q li++[a])
    ((digits Q.reverse hi).reverse++[b]) Q.length ha hb
  have hl : (digits Q li++[a]).getD Q.length 0=a := by
    have hh := existingPhaseElevenAppendGet (digits Q li) [a] 0
    simpa only [digits_length,Nat.add_zero] using hh
  have hr : ((digits Q.reverse hi).reverse++[b]).getD Q.length 0=b := by
    have hh := existingPhaseElevenAppendGet (digits Q.reverse hi).reverse [b] 0
    simpa only [digits_length,List.length_reverse,Nat.add_zero] using hh
  change (List.zipWith Nat.add (digits Q li++[a])
    ((digits Q.reverse hi).reverse++[b])).getD Q.length 0=a+b
  rw [hz,hl,hr]


/- Private arithmetic boundaries keep each decision confined to one row
   transition or one terminal consequence. No new hypothesis is added. -/

/- Source05: carry computations are discharged in small Nat-only lemmas.
   The actual row functions remain outside every new arithmetic decision.
   Native memory use has not been measured for this source. -/

private theorem memory05_low_scan (a e q : Nat)
    (ha : a≤8) (he : e≤1) (hq : q=(a+e)/10) : q=0 := by
  omega

private theorem memory05_high_scan (a e q : Nat)
    (ha : 10≤a) (hb : a≤18) (he : e≤1)
    (hq : q=(a+e)/10) : q=1 := by
  omega

private theorem memory05_high_neighbor (x y : Nat)
    (hx0 : 16≤x) (hx1 : x≤18) (hy : y=1+(x+1)%10) :
    y+8=x ∧ 8≤y ∧ y≤10 := by
  omega

private theorem memory05_high_plus_five (x y : Nat)
    (hx0 : 16≤x) (hx1 : x≤18) (hy : y=5+x%10) :
    11≤y ∧ y≤13 := by
  omega

private theorem memory05_five_double (x e : Nat)
    (he : e≤1) (hx : x=(5+e)%10+5%10) : x=10+e := by
  omega

private theorem memory05_nine_first (x e : Nat)
    (he : e≤1) (hx : x=(11+e)%10) : 1≤x ∧ x≤2 := by
  omega

private theorem memory05_small_double (a e out : Nat)
    (ha0 : 1≤a) (ha1 : a≤2) (he : e≤1)
    (ho : out=(a+e)%10+a%10) : 2≤out ∧ out≤5 := by
  omega

private theorem memory05_small_neighbor_plus_three (a out : Nat)
    (ha : a≤8) (ho : out=2+(a+1)%10) : out=a+3 := by
  omega

private theorem memory05_predecessor_small (p s t q : Nat)
    (hp : p=4+s) (hs : s≤1) (ht : t≤1)
    (hq : q=(p+t)/10) : q=0 := by
  omega

private theorem memory05_first_row11 (x p s : Nat)
    (hs : s≤1) (hp : p=4+s) (hx : x=(13+0)%10+(p+1)%10) :
    x=8 ∨ x=9 := by
  omega

private theorem memory05_odd_two (p s : Nat)
    (hs : s≤1) (hp : p=(2+s)%10+2%10) : p=4+s := by
  omega

private theorem memory05_bit_cases (e : Nat) (he : e≤1) : e=0 ∨ e=1 := by
  omega

private theorem memory05_first12_cell (a e c x y : Nat)
    (ha : a=8 ∨ a=9) (he : e≤1) (hc : c=(a+e)/10)
    (hx : x=(a+e)%10+a%10) (hy : y=(5+c)%10+5%10) :
    (16≤x ∧ x≤18 ∧ y=10) ∨ (x=9 ∧ y=11) := by
  rcases ha with rfl | rfl <;>
    rcases memory05_bit_cases e he with rfl | rfl <;>
    subst c <;> subst x <;> subst y <;> decide

private theorem memory05_scan_five (a e q : Nat)
    (ha : a=5 ∨ a=14) (he : e≤1) (hq : q=(a+e)/10) :
    q=a/10 ∧ q≤1 := by
  rcases ha with rfl | rfl
  · have hq0 := memory05_low_scan 5 e q (by decide) he hq
    exact ⟨hq0, by simpa only [hq0] using (show (0 : Nat)≤1 from by decide)⟩
  · have hq1 := memory05_high_scan 14 e q (by decide) (by decide) he hq
    exact ⟨hq1, by simpa only [hq1] using (Nat.le_refl 1)⟩

private theorem memory05_scan_one (a e q : Nat)
    (ha : a=1 ∨ a=10) (he : e≤1) (hq : q=(a+e)/10) :
    q=a/10 ∧ q≤1 := by
  rcases ha with rfl | rfl
  · have hq0 := memory05_low_scan 1 e q (by decide) he hq
    exact ⟨hq0, by simpa only [hq0] using (show (0 : Nat)≤1 from by decide)⟩
  · have hq1 := memory05_high_scan 10 e q (by decide) (by decide) he hq
    exact ⟨hq1, by simpa only [hq1] using (Nat.le_refl 1)⟩

private theorem memory05_pair_one (a b x : Nat)
    (ha : a=1 ∨ a=10) (hb : b=1 ∨ b=10)
    (hx : x=(a+b/10)%10+(b+a/10)%10) : x=2 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> exact hx

private theorem memory05_pair_one_five (z a x : Nat)
    (hz : z=1 ∨ z=10) (ha : a=5 ∨ a=14)
    (hx : x=(a+z/10)%10+(z+a/10)%10) : x=6 := by
  rcases hz with rfl | rfl <;> rcases ha with rfl | rfl <;> exact hx

private theorem memory05_pair_five (a b x : Nat)
    (ha : a=5 ∨ a=14) (hb : b=5 ∨ b=14)
    (hx : x=(a+b/10)%10+(b+a/10)%10) : x=10 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> exact hx

private theorem memory05_last_five (c x : Nat)
    (hc : c=5 ∨ c=14) (hx : x=(10+c/10)%10+(c+1)%10) : x=6 := by
  rcases hc with rfl | rfl <;> exact hx

private theorem isolated_late_at16
    (A L _H : Nat → Nat → Nat)
    (l154 : L 15 4≤1)
    (l163 : L 16 3≤1)
    (lo163 : L 16 4=(A 16 3+L 16 3)/10)
    (raw16 : A 16 3=10+L 15 4)
    (term16 : 2=L 16 4+(A 16 3+1)%10) :
    A 16 3=10 ∧ L 15 4=0 := by
  omega

private theorem isolated_late_small17
    (A L _H : Nat → Nat → Nat)
    (lo173 : L 17 4=(A 17 3+L 17 3)/10)
    (exit17 : L 17 4=0) :
    A 17 3+L 17 3<10 := by
  omega

private theorem isolated_late_next18
    (A L H : Nat → Nat → Nat)
    (small17 : A 17 3+L 17 3<10)
    (odd17 : A 18 3=(A 17 3+L 17 3)%10+(A 17 3+H 17 4)%10)
    (h17 : H 17 4=0) :
    A 18 3=2*A 17 3+L 17 3 := by
  omega

private theorem isolated_late_last17
    (A L _H : Nat → Nat → Nat)
    (last18 : A 18 3=1 ∨ A 18 3=10)
    (next18 : A 18 3=2*A 17 3+L 17 3)
    (l173 : L 17 3≤1) :
    (A 17 3=0 ∧ L 17 3=1) ∨ (A 17 3=5 ∧ L 17 3=0) := by
  rcases last18 with ha | ha <;> omega

private theorem isolated_late_last17eq
    (A L H : Nat → Nat → Nat)
    (at16 : A 16 3=10 ∧ L 15 4=0)
    (h16 : H 16 4=1)
    (hi163 : H 16 3=(A 16 3+H 16 4)/10)
    (lo162 : L 16 3=(A 16 2+L 16 2)/10)
    (l163 : L 16 3≤1)
    (even16 : A 17 3=(A 16 3+L 16 3)%10+(A 16 2+H 16 3)%10) :
    A 17 3=(A 16 2+L 16 2)/10+(A 16 2+1)%10 := by
  omega

private theorem isolated_late_penult16
    (A L _H : Nat → Nat → Nat)
    (a162 : A 16 2≤18)
    (l162 : L 16 2≤1)
    (last17eq : A 17 3=(A 16 2+L 16 2)/10+(A 16 2+1)%10)
    (last17 : (A 17 3=0 ∧ L 17 3=1) ∨ (A 17 3=5 ∧ L 17 3=0)) :
    A 16 2=4 ∨ A 16 2=9 ∨ A 16 2=13 := by
  rcases last17 with ⟨hz,_⟩ | ⟨hf,_⟩
  · have ff := terminal_fiber 0 1 (A 16 2) (L 16 2)
      (by decide) a162 l162 (by omega)
    have hh : A 16 2=0 ∨ A 16 2=9 := by
      simpa [terminalBase] using ff.2
    omega
  · have ff := terminal_fiber 5 1 (A 16 2) (L 16 2)
      (by decide) a162 l162 (by omega)
    have hh : A 16 2=4 ∨ A 16 2=13 := by
      simpa [terminalBase] using ff.2
    omega

private theorem isolated_scalar_last12
    (A L H : Nat → Nat → Nat)
    (hb : A 11 1=5)
    (hc : A 11 2=2)
    (hd : A 11 3=5)
    (h11 : H 11 4=0)
    (l111 : L 11 1≤1)
    (_l112 : L 11 2≤1)
    (_l113 : L 11 3≤1)
    (lo111 : L 11 2=(A 11 1+L 11 1)/10)
    (lo112 : L 11 3=(A 11 2+L 11 2)/10)
    (hi112 : H 11 2=(A 11 2+H 11 3)/10)
    (hi113 : H 11 3=(A 11 3+H 11 4)/10)
    (od112 : A 12 2=(A 11 2+L 11 2)%10+(A 11 2+H 11 3)%10)
    (od113 : A 12 3=(A 11 3+L 11 3)%10+(A 11 3+H 11 4)%10) :
    A 12 2=4 ∧ A 12 3=10 := by
  have hH3 : H 11 3=0 := by
    simpa only [hd,h11] using hi113
  have hH2 : H 11 2=0 := by
    simpa only [hc,hH3] using hi112
  have hL2 : L 11 2=0 := memory05_low_scan (A 11 1) (L 11 1) (L 11 2)
    (by simpa only [hb] using (show (5 : Nat)≤8 from by decide)) l111 lo111
  have hL3 : L 11 3=0 := by
    simpa only [hc,hL2] using lo112
  constructor
  · simpa only [hc,hL2,hH3] using od112
  · simpa only [hd,hL3,h11] using od113

private theorem isolated_scalar_first12
    (A L H : Nat → Nat → Nat)
    (ha : A 11 0=8 ∨ A 11 0=9)
    (hb : A 11 1=5)
    (hc : A 11 2=2)
    (hd : A 11 3=5)
    (h11 : H 11 4=0)
    (l110 : L 11 0≤1)
    (_l111 : L 11 1≤1)
    (lo110 : L 11 1=(A 11 0+L 11 0)/10)
    (hi111 : H 11 1=(A 11 1+H 11 2)/10)
    (hi112 : H 11 2=(A 11 2+H 11 3)/10)
    (hi113 : H 11 3=(A 11 3+H 11 4)/10)
    (od110 : A 12 0=(A 11 0+L 11 0)%10+(A 11 0+H 11 1)%10)
    (od111 : A 12 1=(A 11 1+L 11 1)%10+(A 11 1+H 11 2)%10) :
    (16≤A 12 0 ∧ A 12 0≤18 ∧ A 12 1=10) ∨ (A 12 0=9 ∧ A 12 1=11) := by
  have hH3 : H 11 3=0 := by
    simpa only [hd,h11] using hi113
  have hH2 : H 11 2=0 := by
    simpa only [hc,hH3] using hi112
  have hH1 : H 11 1=0 := by
    simpa only [hb,hH2] using hi111
  exact memory05_first12_cell (A 11 0) (L 11 0) (L 11 1) (A 12 0) (A 12 1)
    ha l110 lo110
    (by simpa only [hH1,Nat.add_zero] using od110)
    (by simpa only [hb,hH2,Nat.add_zero] using od111)

private theorem isolated_large_row13
    (A L H : Nat → Nat → Nat)
    (hlarge : 16≤A 12 0 ∧ A 12 0≤18 ∧ A 12 1=10)
    (last12 : A 12 2=4 ∧ A 12 3=10)
    (h12 : H 12 4=1)
    (l120 : L 12 0≤1)
    (_l121 : L 12 1≤1)
    (_l122 : L 12 2≤1)
    (_l123 : L 12 3≤1)
    (lo120 : L 12 1=(A 12 0+L 12 0)/10)
    (lo121 : L 12 2=(A 12 1+L 12 1)/10)
    (lo122 : L 12 3=(A 12 2+L 12 2)/10)
    (hi121 : H 12 1=(A 12 1+H 12 2)/10)
    (hi122 : H 12 2=(A 12 2+H 12 3)/10)
    (hi123 : H 12 3=(A 12 3+H 12 4)/10)
    (ev121 : A 13 1=(A 12 1+L 12 1)%10+(A 12 0+H 12 1)%10)
    (ev122 : A 13 2=(A 12 2+L 12 2)%10+(A 12 1+H 12 2)%10)
    (ev123 : A 13 3=(A 12 3+L 12 3)%10+(A 12 2+H 12 3)%10) :
    8≤A 13 1 ∧ A 13 1≤10 ∧ A 13 2=5 ∧ A 13 3=5 := by
  have hH3 : H 12 3=1 := by
    simpa only [last12.2,h12] using hi123
  have hH2 : H 12 2=0 := by
    simpa only [last12.1,hH3] using hi122
  have hH1 : H 12 1=1 := by
    simpa only [hlarge.2.2,hH2] using hi121
  have hL1 : L 12 1=1 := memory05_high_scan (A 12 0) (L 12 0) (L 12 1)
    (Nat.le_trans (show (10 : Nat)≤16 from by decide) hlarge.1) hlarge.2.1 l120 lo120
  have hL2 : L 12 2=1 := by
    simpa only [hlarge.2.2,hL1] using lo121
  have hL3 : L 12 3=0 := by
    simpa only [last12.1,hL2] using lo122
  have hfirst := memory05_high_neighbor (A 12 0) (A 13 1)
    hlarge.1 hlarge.2.1
    (by simpa only [hlarge.2.2,hL1,hH1] using ev121)
  refine ⟨hfirst.2.1,hfirst.2.2,?_,?_⟩
  · simpa only [last12.1,hL2,hlarge.2.2,hH2] using ev122
  · simpa only [last12.2,hL3,last12.1,hH3] using ev123

private theorem isolated_large_row14
    (A L H : Nat → Nat → Nat)
    (row13 : 8≤A 13 1 ∧ A 13 1≤10 ∧ A 13 2=5 ∧ A 13 3=5)
    (h13 : H 13 4=0)
    (l132 : L 13 2≤1)
    (_l133 : L 13 3≤1)
    (lo132 : L 13 3=(A 13 2+L 13 2)/10)
    (hi132 : H 13 2=(A 13 2+H 13 3)/10)
    (hi133 : H 13 3=(A 13 3+H 13 4)/10)
    (od132 : A 14 2=(A 13 2+L 13 2)%10+(A 13 2+H 13 3)%10)
    (od133 : A 14 3=(A 13 3+L 13 3)%10+(A 13 3+H 13 4)%10) :
    A 14 2=10+L 13 2 ∧ A 14 3=10 := by
  have hH3 : H 13 3=0 := by
    simpa only [row13.2.2.2,h13] using hi133
  have hH2 : H 13 2=0 := by
    simpa only [row13.2.2.1,hH3] using hi132
  have hL3 : L 13 3=0 := memory05_low_scan (A 13 2) (L 13 2) (L 13 3)
    (by simpa only [row13.2.2.1] using (show (5 : Nat)≤8 from by decide)) l132 lo132
  constructor
  · exact memory05_five_double (A 14 2) (L 13 2) l132
      (by simpa only [row13.2.2.1,hH3,Nat.add_zero] using od132)
  · simpa only [row13.2.2.2,hL3,h13] using od133

private theorem isolated_large_last15
    (A L H : Nat → Nat → Nat)
    (row14 : A 14 2=10+L 13 2 ∧ A 14 3=10)
    (h14 : H 14 4=0)
    (l132 : L 13 2≤1)
    (l142 : L 14 2≤1)
    (_l143 : L 14 3≤1)
    (lo142 : L 14 3=(A 14 2+L 14 2)/10)
    (hi143 : H 14 3=(A 14 3+H 14 4)/10)
    (ev143 : A 15 3=(A 14 3+L 14 3)%10+(A 14 2+H 14 3)%10) :
    A 15 3=2+L 13 2 := by
  omega

private theorem isolated_large_next16
    (A L _H : Nat → Nat → Nat)
    (last15 : A 15 3=2+L 13 2)
    (l132 : L 13 2≤1)
    (l153 : L 15 3≤1)
    (crop15last : A 16 2=(A 15 3+L 15 3)%10+A 15 3%10) :
    A 16 2=4+2*L 13 2+L 15 3 := by
  omega

private theorem isolated_large_fixed16
    (A L _H : Nat → Nat → Nat)
    (next16 : A 16 2=4+2*L 13 2+L 15 3)
    (l132 : L 13 2≤1)
    (l153 : L 15 3≤1)
    (p16 : A 16 2=4 ∨ A 16 2=9 ∨ A 16 2=13) :
    A 16 2=4 ∧ L 13 2=0 ∧ L 15 3=0 := by
  rcases p16 with hf | hn | ht <;> omega

private theorem isolated_large_small13
    (A L _H : Nat → Nat → Nat)
    (lo131 : L 13 2=(A 13 1+L 13 1)/10)
    (fixed16 : A 16 2=4 ∧ L 13 2=0 ∧ L 15 3=0) :
    A 13 1+L 13 1<10 := by
  omega

private theorem isolated_large_first14
    (A L H : Nat → Nat → Nat)
    (row13 : 8≤A 13 1 ∧ A 13 1≤10 ∧ A 13 2=5 ∧ A 13 3=5)
    (h13 : H 13 4=0)
    (hi132 : H 13 2=(A 13 2+H 13 3)/10)
    (hi133 : H 13 3=(A 13 3+H 13 4)/10)
    (od131 : A 14 1=(A 13 1+L 13 1)%10+(A 13 1+H 13 2)%10)
    (small13 : A 13 1+L 13 1<10)
    (hb14 : A 14 1≤18) :
    A 14 1=2*A 13 1+L 13 1 ∧ 16≤A 14 1 ∧ A 14 1≤18 := by
  omega

private theorem isolated_large_middle15
    (A L H : Nat → Nat → Nat)
    (row14 : A 14 2=10+L 13 2 ∧ A 14 3=10)
    (fixed16 : A 16 2=4 ∧ L 13 2=0 ∧ L 15 3=0)
    (first14 : A 14 1=2*A 13 1+L 13 1 ∧ 16≤A 14 1 ∧ A 14 1≤18)
    (h14 : H 14 4=0)
    (l141 : L 14 1≤1)
    (_l142 : L 14 2≤1)
    (lo141 : L 14 2=(A 14 1+L 14 1)/10)
    (hi142 : H 14 2=(A 14 2+H 14 3)/10)
    (hi143 : H 14 3=(A 14 3+H 14 4)/10)
    (ev142 : A 15 2=(A 14 2+L 14 2)%10+(A 14 1+H 14 2)%10) :
    A 15 2+8=A 14 1 ∧ 8≤A 15 2 := by
  have hA2 : A 14 2=10 := by
    simpa only [fixed16.2.1] using row14.1
  have hH3 : H 14 3=1 := by
    simpa only [row14.2,h14] using hi143
  have hH2 : H 14 2=1 := by
    simpa only [hA2,hH3] using hi142
  have hL2 : L 14 2=1 := memory05_high_scan (A 14 1) (L 14 1) (L 14 2)
    (Nat.le_trans (show (10 : Nat)≤16 from by decide) first14.2.1) first14.2.2 l141 lo141
  have hmiddle := memory05_high_neighbor (A 14 1) (A 15 2)
    first14.2.1 first14.2.2
    (by simpa only [hA2,hL2,hH2] using ev142)
  exact ⟨hmiddle.1,hmiddle.2.1⟩

private theorem isolated_large_middle15small
    (A L _H : Nat → Nat → Nat)
    (fixed16 : A 16 2=4 ∧ L 13 2=0 ∧ L 15 3=0)
    (lo152 : L 15 3=(A 15 2+L 15 2)/10) :
    A 15 2+L 15 2<10 := by
  omega

private theorem isolated_large_first16
    (A L H : Nat → Nat → Nat)
    (middle15 : A 15 2+8=A 14 1 ∧ 8≤A 15 2)
    (middle15small : A 15 2+L 15 2<10)
    (last15 : A 15 3=2+L 13 2)
    (fixed16 : A 16 2=4 ∧ L 13 2=0 ∧ L 15 3=0)
    (h15 : H 15 4=0)
    (hi153 : H 15 3=(A 15 3+H 15 4)/10)
    (crop15middle : A 16 1=(A 15 2+L 15 2)%10+(A 15 2+H 15 3)%10)
    (hb16 : A 16 1≤18) :
    A 16 1=2*A 15 2+L 15 2 ∧ 16≤A 16 1 ∧ A 16 1≤18 := by
  omega

private theorem isolated_large_row17
    (A L H : Nat → Nat → Nat)
    (first16 : A 16 1=2*A 15 2+L 15 2 ∧ 16≤A 16 1 ∧ A 16 1≤18)
    (fixed16 : A 16 2=4 ∧ L 13 2=0 ∧ L 15 3=0)
    (at16 : A 16 3=10 ∧ L 15 4=0)
    (h16 : H 16 4=1)
    (l161 : L 16 1≤1)
    (_l162 : L 16 2≤1)
    (_l163 : L 16 3≤1)
    (lo161 : L 16 2=(A 16 1+L 16 1)/10)
    (lo162 : L 16 3=(A 16 2+L 16 2)/10)
    (hi162 : H 16 2=(A 16 2+H 16 3)/10)
    (hi163 : H 16 3=(A 16 3+H 16 4)/10)
    (ev162 : A 17 2=(A 16 2+L 16 2)%10+(A 16 1+H 16 2)%10)
    (ev163 : A 17 3=(A 16 3+L 16 3)%10+(A 16 2+H 16 3)%10) :
    11≤A 17 2 ∧ A 17 2≤13 ∧ A 17 3=5 := by
  have hH3 : H 16 3=1 := by
    simpa only [at16.1,h16] using hi163
  have hH2 : H 16 2=0 := by
    simpa only [fixed16.1,hH3] using hi162
  have hL2 : L 16 2=1 := memory05_high_scan (A 16 1) (L 16 1) (L 16 2)
    (Nat.le_trans (show (10 : Nat)≤16 from by decide) first16.2.1) first16.2.2 l161 lo161
  have hL3 : L 16 3=0 := by
    simpa only [fixed16.1,hL2] using lo162
  have hmiddle := memory05_high_plus_five (A 16 1) (A 17 2)
    first16.2.1 first16.2.2
    (by simpa only [fixed16.1,hL2,hH2,Nat.add_zero] using ev162)
  refine ⟨hmiddle.1,hmiddle.2,?_⟩
  simpa only [at16.1,hL3,fixed16.1,hH3] using ev163

private theorem isolated_large_carry17
    (A L _H : Nat → Nat → Nat)
    (row17 : 11≤A 17 2 ∧ A 17 2≤13 ∧ A 17 3=5)
    (l172 : L 17 2≤1)
    (lo172 : L 17 3=(A 17 2+L 17 2)/10) :
    L 17 3=1 := by
  omega

private theorem isolated_large_contradiction
    (A L _H : Nat → Nat → Nat)
    (row17 : 11≤A 17 2 ∧ A 17 2≤13 ∧ A 17 3=5)
    (carry17 : L 17 3=1)
    (last17 : (A 17 3=0 ∧ L 17 3=1) ∨ (A 17 3=5 ∧ L 17 3=0)) :
    False := by
  rcases last17 with hz | hf <;> omega

private theorem isolated_nine_row13
    (A L H : Nat → Nat → Nat)
    (hnine : A 12 0=9 ∧ A 12 1=11)
    (last12 : A 12 2=4 ∧ A 12 3=10)
    (h12 : H 12 4=1)
    (_l120 : L 12 0≤1)
    (l121 : L 12 1≤1)
    (_l122 : L 12 2≤1)
    (_l123 : L 12 3≤1)
    (_lo120 : L 12 1=(A 12 0+L 12 0)/10)
    (lo121 : L 12 2=(A 12 1+L 12 1)/10)
    (lo122 : L 12 3=(A 12 2+L 12 2)/10)
    (hi121 : H 12 1=(A 12 1+H 12 2)/10)
    (hi122 : H 12 2=(A 12 2+H 12 3)/10)
    (hi123 : H 12 3=(A 12 3+H 12 4)/10)
    (ev121 : A 13 1=(A 12 1+L 12 1)%10+(A 12 0+H 12 1)%10)
    (ev122 : A 13 2=(A 12 2+L 12 2)%10+(A 12 1+H 12 2)%10)
    (ev123 : A 13 3=(A 12 3+L 12 3)%10+(A 12 2+H 12 3)%10) :
    1≤A 13 1 ∧ A 13 1≤2 ∧ A 13 2=6 ∧ A 13 3=5 := by
  have hH3 : H 12 3=1 := by
    simpa only [last12.2,h12] using hi123
  have hH2 : H 12 2=0 := by
    simpa only [last12.1,hH3] using hi122
  have hH1 : H 12 1=1 := by
    simpa only [hnine.2,hH2] using hi121
  have hL2 : L 12 2=1 := memory05_high_scan (A 12 1) (L 12 1) (L 12 2)
    (by simpa only [hnine.2] using (show (10 : Nat)≤11 from by decide))
    (by simpa only [hnine.2] using (show (11 : Nat)≤18 from by decide)) l121 lo121
  have hL3 : L 12 3=0 := by
    simpa only [last12.1,hL2] using lo122
  have hfirst := memory05_nine_first (A 13 1) (L 12 1) l121
    (by simpa only [hnine.1,hnine.2,hH1,Nat.add_zero] using ev121)
  refine ⟨hfirst.1,hfirst.2,?_,?_⟩
  · simpa only [last12.1,hL2,hnine.2,hH2] using ev122
  · simpa only [last12.2,hL3,last12.1,hH3] using ev123

private theorem isolated_nine_row14
    (A L H : Nat → Nat → Nat)
    (row13 : 1≤A 13 1 ∧ A 13 1≤2 ∧ A 13 2=6 ∧ A 13 3=5)
    (h13 : H 13 4=0)
    (l131 : L 13 1≤1)
    (_l132 : L 13 2≤1)
    (_l133 : L 13 3≤1)
    (lo131 : L 13 2=(A 13 1+L 13 1)/10)
    (lo132 : L 13 3=(A 13 2+L 13 2)/10)
    (hi132 : H 13 2=(A 13 2+H 13 3)/10)
    (hi133 : H 13 3=(A 13 3+H 13 4)/10)
    (od131 : A 14 1=(A 13 1+L 13 1)%10+(A 13 1+H 13 2)%10)
    (od132 : A 14 2=(A 13 2+L 13 2)%10+(A 13 2+H 13 3)%10)
    (od133 : A 14 3=(A 13 3+L 13 3)%10+(A 13 3+H 13 4)%10) :
    2≤A 14 1 ∧ A 14 1≤5 ∧ A 14 2=12 ∧ A 14 3=10 := by
  have hH3 : H 13 3=0 := by
    simpa only [row13.2.2.2,h13] using hi133
  have hH2 : H 13 2=0 := by
    simpa only [row13.2.2.1,hH3] using hi132
  have hL2 : L 13 2=0 := memory05_low_scan (A 13 1) (L 13 1) (L 13 2)
    (Nat.le_trans row13.2.1 (by decide)) l131 lo131
  have hL3 : L 13 3=0 := by
    simpa only [row13.2.2.1,hL2] using lo132
  have hfirst := memory05_small_double (A 13 1) (L 13 1) (A 14 1)
    row13.1 row13.2.1 l131
    (by simpa only [hH2,Nat.add_zero] using od131)
  refine ⟨hfirst.1,hfirst.2,?_,?_⟩
  · simpa only [row13.2.2.1,hL2,hH3] using od132
  · simpa only [row13.2.2.2,hL3,h13] using od133

private theorem isolated_nine_row15
    (A L H : Nat → Nat → Nat)
    (row14 : 2≤A 14 1 ∧ A 14 1≤5 ∧ A 14 2=12 ∧ A 14 3=10)
    (h14 : H 14 4=0)
    (l141 : L 14 1≤1)
    (_l142 : L 14 2≤1)
    (_l143 : L 14 3≤1)
    (lo141 : L 14 2=(A 14 1+L 14 1)/10)
    (lo142 : L 14 3=(A 14 2+L 14 2)/10)
    (hi142 : H 14 2=(A 14 2+H 14 3)/10)
    (hi143 : H 14 3=(A 14 3+H 14 4)/10)
    (ev142 : A 15 2=(A 14 2+L 14 2)%10+(A 14 1+H 14 2)%10)
    (ev143 : A 15 3=(A 14 3+L 14 3)%10+(A 14 2+H 14 3)%10) :
    A 15 2=A 14 1+3 ∧ A 15 3=4 := by
  have hH3 : H 14 3=1 := by
    simpa only [row14.2.2.2,h14] using hi143
  have hH2 : H 14 2=1 := by
    simpa only [row14.2.2.1,hH3] using hi142
  have hL2 : L 14 2=0 := memory05_low_scan (A 14 1) (L 14 1) (L 14 2)
    (Nat.le_trans row14.2.1 (by decide)) l141 lo141
  have hL3 : L 14 3=1 := by
    simpa only [row14.2.2.1,hL2] using lo142
  constructor
  · exact memory05_small_neighbor_plus_three (A 14 1) (A 15 2)
      (Nat.le_trans row14.2.1 (by decide))
      (by simpa only [row14.2.2.1,hL2,hH2] using ev142)
  · simpa only [row14.2.2.2,hL3,row14.2.2.1,hH3] using ev143

private theorem isolated_nine_carry15
    (A L _H : Nat → Nat → Nat)
    (row14 : 2≤A 14 1 ∧ A 14 1≤5 ∧ A 14 2=12 ∧ A 14 3=10)
    (row15 : A 15 2=A 14 1+3 ∧ A 15 3=4)
    (l152 : L 15 2≤1)
    (lo152 : L 15 3=(A 15 2+L 15 2)/10) :
    L 15 3=0 := by
  omega

private theorem isolated_nine_next16
    (A L _H : Nat → Nat → Nat)
    (row15 : A 15 2=A 14 1+3 ∧ A 15 3=4)
    (carry15 : L 15 3=0)
    (crop15last : A 16 2=(A 15 3+L 15 3)%10+A 15 3%10) :
    A 16 2=8 := by
  omega

private theorem isolated_nine_contradiction
    (A _L _H : Nat → Nat → Nat)
    (next16 : A 16 2=8)
    (p16 : A 16 2=4 ∨ A 16 2=9 ∨ A 16 2=13) :
    False := by
  rcases p16 with hf | hn | ht <;> omega

private theorem isolated_nine_row10
    (A L H : Nat → Nat → Nat)
    (y p s9 : Nat)
    (start : A 9 0=6 ∧ A 9 1=10 ∧ A 9 2=10 ∧ A 9 3=6 ∧ y=2)
    (hs9 : s9≤1)
    (inlet9 : L 9 0=(y+s9)/10)
    (predecessor9 : p=(y+s9)%10+(y+H 9 0)%10)
    (h9 : H 9 4=0)
    (_l90 : L 9 0≤1)
    (_l91 : L 9 1≤1)
    (_l92 : L 9 2≤1)
    (_l93 : L 9 3≤1)
    (lo90 : L 9 1=(A 9 0+L 9 0)/10)
    (lo91 : L 9 2=(A 9 1+L 9 1)/10)
    (lo92 : L 9 3=(A 9 2+L 9 2)/10)
    (hi90 : H 9 0=(A 9 0+H 9 1)/10)
    (hi91 : H 9 1=(A 9 1+H 9 2)/10)
    (hi92 : H 9 2=(A 9 2+H 9 3)/10)
    (hi93 : H 9 3=(A 9 3+H 9 4)/10)
    (od90 : A 10 0=(A 9 0+L 9 0)%10+(A 9 0+H 9 1)%10)
    (od91 : A 10 1=(A 9 1+L 9 1)%10+(A 9 1+H 9 2)%10)
    (od92 : A 10 2=(A 9 2+L 9 2)%10+(A 9 2+H 9 3)%10)
    (od93 : A 10 3=(A 9 3+L 9 3)%10+(A 9 3+H 9 4)%10) :
    A 10 0=13 ∧ A 10 1=1 ∧ A 10 2=1 ∧ A 10 3=13 ∧ p=4+s9 := by
  have hH3 : H 9 3=0 := by
    simpa only [start.2.2.2.1,h9] using hi93
  have hH2 : H 9 2=1 := by
    simpa only [start.2.2.1,hH3] using hi92
  have hH1 : H 9 1=1 := by
    simpa only [start.2.1,hH2] using hi91
  have hH0 : H 9 0=0 := by
    simpa only [start.1,hH1] using hi90
  have hL0 : L 9 0=0 := memory05_low_scan y s9 (L 9 0)
    (by simpa only [start.2.2.2.2] using (show (2 : Nat)≤8 from by decide)) hs9 inlet9
  have hL1 : L 9 1=0 := by
    simpa only [start.1,hL0] using lo90
  have hL2 : L 9 2=1 := by
    simpa only [start.2.1,hL1] using lo91
  have hL3 : L 9 3=1 := by
    simpa only [start.2.2.1,hL2] using lo92
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [start.1,hL0,hH1] using od90
  · simpa only [start.2.1,hL1,hH2] using od91
  · simpa only [start.2.2.1,hL2,hH3] using od92
  · simpa only [start.2.2.2.1,hL3,h9] using od93
  · exact memory05_odd_two p s9 hs9
      (by simpa only [start.2.2.2.2,hH0,Nat.add_zero] using predecessor9)

private theorem isolated_nine_row11
    (A L H : Nat → Nat → Nat)
    (p s9 s10 : Nat)
    (row10 : A 10 0=13 ∧ A 10 1=1 ∧ A 10 2=1 ∧ A 10 3=13 ∧ p=4+s9)
    (hs9 : s9≤1)
    (hs10 : s10≤1)
    (inlet10 : L 10 0=(p+s10)/10)
    (h10 : H 10 4=1)
    (_l100 : L 10 0≤1)
    (_l101 : L 10 1≤1)
    (_l102 : L 10 2≤1)
    (_l103 : L 10 3≤1)
    (lo100 : L 10 1=(A 10 0+L 10 0)/10)
    (lo101 : L 10 2=(A 10 1+L 10 1)/10)
    (lo102 : L 10 3=(A 10 2+L 10 2)/10)
    (hi100 : H 10 0=(A 10 0+H 10 1)/10)
    (hi101 : H 10 1=(A 10 1+H 10 2)/10)
    (hi102 : H 10 2=(A 10 2+H 10 3)/10)
    (hi103 : H 10 3=(A 10 3+H 10 4)/10)
    (edge100 : A 11 0=(A 10 0+L 10 0)%10+(p+H 10 0)%10)
    (ev101 : A 11 1=(A 10 1+L 10 1)%10+(A 10 0+H 10 1)%10)
    (ev102 : A 11 2=(A 10 2+L 10 2)%10+(A 10 1+H 10 2)%10)
    (ev103 : A 11 3=(A 10 3+L 10 3)%10+(A 10 2+H 10 3)%10) :
    (A 11 0=8 ∨ A 11 0=9) ∧ A 11 1=5 ∧ A 11 2=2 ∧ A 11 3=5 := by
  have hH3 : H 10 3=1 := by
    simpa only [row10.2.2.2.1,h10] using hi103
  have hH2 : H 10 2=0 := by
    simpa only [row10.2.2.1,hH3] using hi102
  have hH1 : H 10 1=0 := by
    simpa only [row10.2.1,hH2] using hi101
  have hH0 : H 10 0=1 := by
    simpa only [row10.1,hH1] using hi100
  have hL0 : L 10 0=0 := memory05_predecessor_small p s9 s10 (L 10 0)
    row10.2.2.2.2 hs9 hs10 inlet10
  have hL1 : L 10 1=1 := by
    simpa only [row10.1,hL0] using lo100
  have hL2 : L 10 2=0 := by
    simpa only [row10.2.1,hL1] using lo101
  have hL3 : L 10 3=0 := by
    simpa only [row10.2.2.1,hL2] using lo102
  refine ⟨?_,?_,?_,?_⟩
  · exact memory05_first_row11 (A 11 0) p s9 hs9 row10.2.2.2.2
      (by simpa only [row10.1,hL0,hH0] using edge100)
  · simpa only [row10.2.1,hL1,row10.1,hH1] using ev101
  · simpa only [row10.2.2.1,hL2,row10.2.1,hH2] using ev102
  · simpa only [row10.2.2.2.1,hL3,row10.2.2.1,hH3] using ev103

private theorem isolated_eight_row9
    (A : Nat → Nat → Nat) (L H : Nat → Nat) (p plow : Nat)
    (hz0 : A 8 0=1 ∨ A 8 0=10)
    (hp0 : p=1 ∨ p=10)
    (hpair12 : A 8 1=A 8 2)
    (ha2 : A 8 2=5 ∨ A 8 2=14)
    (hc3 : A 8 3=5 ∨ A 8 3=14)
    (hd4 : A 8 4=10)
    (hplow : plow≤1)
    (inlet8 : L 0=(p+plow)/10)
    (hhighEnd : H 5=0)
    (l0 : L 0≤1)
    (l1 : L 1≤1)
    (l2 : L 2≤1)
    (l3 : L 3≤1)
    (_l4 : L 4≤1)
    (lo0 : L 1=(A 8 0+L 0)/10)
    (lo1 : L 2=(A 8 1+L 1)/10)
    (lo2 : L 3=(A 8 2+L 2)/10)
    (lo3 : L 4=(A 8 3+L 3)/10)
    (hi0 : H 0=(A 8 0+H 1)/10)
    (hi1 : H 1=(A 8 1+H 2)/10)
    (hi2 : H 2=(A 8 2+H 3)/10)
    (hi3 : H 3=(A 8 3+H 4)/10)
    (hi4 : H 4=(A 8 4+H 5)/10)
    (edge0 : A 9 0=(A 8 0+L 0)%10+(p+H 0)%10)
    (ev1 : A 9 1=(A 8 1+L 1)%10+(A 8 0+H 1)%10)
    (ev2 : A 9 2=(A 8 2+L 2)%10+(A 8 1+H 2)%10)
    (ev3 : A 9 3=(A 8 3+L 3)%10+(A 8 2+H 3)%10)
    (ev4 : A 9 4=(A 8 4+L 4)%10+(A 8 3+H 4)%10) :
    A 9 0=2 ∧ A 9 1=6 ∧ A 9 2=10 ∧ A 9 3=10 ∧ A 9 4=6 := by
  have ha1 : A 8 1=5 ∨ A 8 1=14 := by
    simpa only [hpair12] using ha2
  have hH4 : H 4=1 := by
    simpa only [hd4,hhighEnd] using hi4
  have hH3 := memory05_scan_five (A 8 3) (H 4) (H 3) hc3
    (by simpa only [hH4] using (Nat.le_refl 1)) hi3
  have hH2 := memory05_scan_five (A 8 2) (H 3) (H 2) ha2 hH3.2 hi2
  have hH1 := memory05_scan_five (A 8 1) (H 2) (H 1) ha1 hH2.2 hi1
  have hH0 := memory05_scan_one (A 8 0) (H 1) (H 0) hz0 hH1.2 hi0
  have hL0 := memory05_scan_one p plow (L 0) hp0 hplow inlet8
  have hL1 := memory05_scan_one (A 8 0) (L 0) (L 1) hz0 l0 lo0
  have hL2 := memory05_scan_five (A 8 1) (L 1) (L 2) ha1 l1 lo1
  have hL3 := memory05_scan_five (A 8 2) (L 2) (L 3) ha2 l2 lo2
  have hL4 := memory05_scan_five (A 8 3) (L 3) (L 4) hc3 l3 lo3
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact memory05_pair_one (A 8 0) p (A 9 0) hz0 hp0
      (by simpa only [hL0.1,hH0.1] using edge0)
  · exact memory05_pair_one_five (A 8 0) (A 8 2) (A 9 1) hz0 ha2
      (by simpa only [hL1.1,hH1.1,hpair12] using ev1)
  · exact memory05_pair_five (A 8 2) (A 8 2) (A 9 2) ha2 ha2
      (by simpa only [hL2.1,hH2.1,hpair12] using ev2)
  · exact memory05_pair_five (A 8 3) (A 8 2) (A 9 3) hc3 ha2
      (by simpa only [hL3.1,hH3.1] using ev3)
  · exact memory05_last_five (A 8 3) (A 9 4) hc3
      (by simpa only [hd4,hL4.1,hH4] using ev4)

/- Arithmetic for the actual-row adapters is proved with only Nat inputs.
   No ReturningRightCaps, row function, or carry recurrence enters these
   small goals. Closed numerical obligations below use kernel decision. -/

private theorem scoped_tail_lt (j m i : Nat) (hi : i≤m) :
    j+i<j+(m+1) := by
  omega

private theorem scoped_anchor_positive (b w i : Nat) (hb : 0<b) :
    0<(b+w)+i := by
  omega

private theorem scoped_predecessor_positive (b w : Nat) (hb : 2≤b) :
    0<(b+w)-1 := by
  omega

private theorem scoped_predecessor_lt (j n : Nat) (hn : 0<n) :
    j-1<j+n := by
  omega

private theorem scoped_predecessor_succ (b w : Nat) (hb : 0<b) :
    (b+w)-1+1=b+w := by
  omega

private theorem scoped_predecessor_index (j i : Nat) (hi : 1≤i) :
    j+i-1=j+(i-1) := by
  omega

private theorem scoped_crop_index (j i : Nat) :
    j+(i+1)-1=j+i := by
  omega

private theorem scoped_last_length (j i : Nat) :
    j+(i+1)=(j+i)+1 := by
  omega

private theorem scoped_anchor_length (b w d : Nat) (hbd : b+d=8) :
    8+w=(b+w)+d := by
  omega

private theorem scoped_crop_length (j i : Nat) :
    1+(j+i)=j+(i+1) := by
  omega

private theorem scoped_cap_index (b w d i : Nat)
    (hbd : b+d=8) (hw : d≤w) (hi : i≤d) :
    (b+w)+i=8+(w-(d-i)) := by
  omega

private theorem scoped_cap_predecessor (b w d : Nat)
    (hbd : b+d=8) (hw : d+1≤w) :
    (b+w)-1=8+(w-(d+1)) := by
  omega

private theorem scoped_bit_cases (e : Nat) (he : e≤1) :
    e=0 ∨ e=1 := by
  omega

private theorem scoped_raw_five (e : Nat) :
    (5+e)+5=10+e := by
  omega

private theorem scoped_terminal_eighteen (e d : Nat)
    (h : 5=4+e+d) : 1=e+d := by
  omega

private theorem scoped_zero_crop_phases (u : Nat)
    (hu : (11≤u ∧ u≤14) ∨ (16≤u ∧ u≤18)) :
    u=11 ∨ u=12 ∨ u=13 ∨ u=14 ∨ u=16 ∨ u=17 ∨ u=18 := by
  omega

private theorem scoped_width_positive (w : Nat) (hw : 4≤w) :
    0<w := by
  omega

private theorem late_tail_fibers
    (A L H : Nat → Nat → Nat)
    (hA : ∀ u i, A u i≤18) (hL : ∀ u i, L u i≤1)
    (hlow : ∀ u i, i≤3 → L u (i+1)=(A u i+L u i)/10)
    (hhigh : ∀ u i, i≤3 → H u i=(A u i+H u (i+1))/10)
    (h16 : H 16 4=1) (h17 : H 17 4=0)
    (even16 : A 17 3=(A 16 3+L 16 3)%10+(A 16 2+H 16 3)%10)
    (odd17 : A 18 3=(A 17 3+L 17 3)%10+(A 17 3+H 17 4)%10)
    (raw16 : A 16 3=10+L 15 4)
    (term16 : 2=L 16 4+(A 16 3+1)%10)
    (term18 : 1=L 18 4+A 18 3%10)
    (exit17 : L 17 4=0) :
    A 16 3=10 ∧ L 15 4=0 ∧
      ((A 17 3=0 ∧ L 17 3=1) ∨ (A 17 3=5 ∧ L 17 3=0)) ∧
      (A 16 2=4 ∨ A 16 2=9 ∨ A 16 2=13) := by
  have l154 := hL 15 4
  have l162 := hL 16 2
  have l163 := hL 16 3
  have lo162 : L 16 3=(A 16 2+L 16 2)/10 := hlow 16 2 (by decide)
  have lo163 : L 16 4=(A 16 3+L 16 3)/10 := hlow 16 3 (by decide)
  have hi163 : H 16 3=(A 16 3+H 16 4)/10 := hhigh 16 3 (by decide)
  have at16 : A 16 3=10 ∧ L 15 4=0 := isolated_late_at16 A L H l154 l163 lo163 raw16 term16
  have l173 := hL 17 3
  have lo173 : L 17 4=(A 17 3+L 17 3)/10 := hlow 17 3 (by decide)
  have lo183 : L 18 4=(A 18 3+L 18 3)/10 := hlow 18 3 (by decide)
  have fiber18 := terminal_fiber 1 0 (A 18 3) (L 18 3)
    (by decide) (hA 18 3) (hL 18 3)
    (by simpa only [Nat.add_zero,lo183] using term18)
  have last18 : A 18 3=1 ∨ A 18 3=10 := by
    simpa [terminalBase] using fiber18.2
  have small17 : A 17 3+L 17 3<10 := isolated_late_small17 A L H lo173 exit17
  have next18 : A 18 3=2*A 17 3+L 17 3 := isolated_late_next18 A L H small17 odd17 h17
  have last17 : (A 17 3=0 ∧ L 17 3=1) ∨
      (A 17 3=5 ∧ L 17 3=0) := isolated_late_last17 A L H last18 next18 l173
  have last17eq : A 17 3=(A 16 2+L 16 2)/10+(A 16 2+1)%10 := isolated_late_last17eq A L H at16 h16 hi163 lo162 l163 even16
  have p16 : A 16 2=4 ∨ A 16 2=9 ∨ A 16 2=13 := isolated_late_penult16 A L H (hA 16 2) l162 last17eq last17
  exact ⟨at16.1,at16.2,last17,p16⟩


private theorem phase_eleven_tail_scalar
    (A L H : Nat → Nat → Nat)
    (hA : ∀ u i, A u i≤18) (hL : ∀ u i, L u i≤1)
    (hlow : ∀ u i, i≤3 → L u (i+1)=(A u i+L u i)/10)
    (hhigh : ∀ u i, i≤3 → H u i=(A u i+H u (i+1))/10)
    (h11 : H 11 4=0) (h12 : H 12 4=1) (h13 : H 13 4=0)
    (h14 : H 14 4=0) (h15 : H 15 4=0)
    (h16 : H 16 4=1) (h17 : H 17 4=0)
    (hodd : ∀ u, u=11 ∨ u=13 ∨ u=17 → ∀ i, i≤3 →
      A (u+1) i=(A u i+L u i)%10+(A u i+H u (i+1))%10)
    (heven : ∀ u, u=12 ∨ u=14 ∨ u=16 → ∀ i, 1≤i → i≤3 →
      A (u+1) i=(A u i+L u i)%10+(A u (i-1)+H u i)%10)
    (ha : A 11 0=8 ∨ A 11 0=9)
    (hb : A 11 1=5) (hc : A 11 2=2) (hd : A 11 3=5)
    (raw16 : A 16 3=10+L 15 4)
    (crop15last : A 16 2=(A 15 3+L 15 3)%10+A 15 3%10)
    (crop15middle : A 16 1=
      (A 15 2+L 15 2)%10+(A 15 2+H 15 3)%10)
    (term16 : 2=L 16 4+(A 16 3+1)%10)
    (term18 : 1=L 18 4+A 18 3%10)
    (exit17 : L 17 4=0) : False := by
  have late := late_tail_fibers A L H hA hL hlow hhigh h16 h17
    (heven 16 (Or.inr (Or.inr rfl)) 3 (by decide) (by decide))
    (hodd 17 (Or.inr (Or.inr rfl)) 3 (by decide))
    raw16 term16 term18 exit17

  have l110 := hL 11 0
  have l111 := hL 11 1
  have l112 := hL 11 2
  have l113 := hL 11 3
  have lo110 : L 11 1=(A 11 0+L 11 0)/10 := hlow 11 0 (by decide)
  have lo111 : L 11 2=(A 11 1+L 11 1)/10 := hlow 11 1 (by decide)
  have lo112 : L 11 3=(A 11 2+L 11 2)/10 := hlow 11 2 (by decide)
  have hi111 : H 11 1=(A 11 1+H 11 2)/10 := hhigh 11 1 (by decide)
  have hi112 : H 11 2=(A 11 2+H 11 3)/10 := hhigh 11 2 (by decide)
  have hi113 : H 11 3=(A 11 3+H 11 4)/10 := hhigh 11 3 (by decide)
  have od110 : A 12 0=(A 11 0+L 11 0)%10+(A 11 0+H 11 1)%10 := hodd 11 (Or.inl rfl) 0 (by decide)
  have od111 : A 12 1=(A 11 1+L 11 1)%10+(A 11 1+H 11 2)%10 := hodd 11 (Or.inl rfl) 1 (by decide)
  have od112 : A 12 2=(A 11 2+L 11 2)%10+(A 11 2+H 11 3)%10 := hodd 11 (Or.inl rfl) 2 (by decide)
  have od113 : A 12 3=(A 11 3+L 11 3)%10+(A 11 3+H 11 4)%10 := hodd 11 (Or.inl rfl) 3 (by decide)
  have last12 : A 12 2=4 ∧ A 12 3=10 := isolated_scalar_last12 A L H hb hc hd h11 l111 l112 l113 lo111 lo112 hi112 hi113 od112 od113
  have first12 :
      (16≤A 12 0 ∧ A 12 0≤18 ∧ A 12 1=10) ∨
      (A 12 0=9 ∧ A 12 1=11) := isolated_scalar_first12 A L H ha hb hc hd h11 l110 l111 lo110 hi111 hi112 hi113 od110 od111
  have l120 := hL 12 0
  have l121 := hL 12 1
  have l122 := hL 12 2
  have l123 := hL 12 3
  have lo120 : L 12 1=(A 12 0+L 12 0)/10 := hlow 12 0 (by decide)
  have lo121 : L 12 2=(A 12 1+L 12 1)/10 := hlow 12 1 (by decide)
  have lo122 : L 12 3=(A 12 2+L 12 2)/10 := hlow 12 2 (by decide)
  have hi121 : H 12 1=(A 12 1+H 12 2)/10 := hhigh 12 1 (by decide)
  have hi122 : H 12 2=(A 12 2+H 12 3)/10 := hhigh 12 2 (by decide)
  have hi123 : H 12 3=(A 12 3+H 12 4)/10 := hhigh 12 3 (by decide)
  have ev121 : A 13 1=(A 12 1+L 12 1)%10+(A 12 0+H 12 1)%10 := heven 12 (Or.inl rfl) 1 (by decide) (by decide)
  have ev122 : A 13 2=(A 12 2+L 12 2)%10+(A 12 1+H 12 2)%10 := heven 12 (Or.inl rfl) 2 (by decide) (by decide)
  have ev123 : A 13 3=(A 12 3+L 12 3)%10+(A 12 2+H 12 3)%10 := heven 12 (Or.inl rfl) 3 (by decide) (by decide)

  have l131 := hL 13 1
  have l132 := hL 13 2
  have l133 := hL 13 3
  have lo131 : L 13 2=(A 13 1+L 13 1)/10 := hlow 13 1 (by decide)
  have lo132 : L 13 3=(A 13 2+L 13 2)/10 := hlow 13 2 (by decide)
  have hi132 : H 13 2=(A 13 2+H 13 3)/10 := hhigh 13 2 (by decide)
  have hi133 : H 13 3=(A 13 3+H 13 4)/10 := hhigh 13 3 (by decide)
  have od131 : A 14 1=(A 13 1+L 13 1)%10+(A 13 1+H 13 2)%10 := hodd 13 (Or.inr (Or.inl rfl)) 1 (by decide)
  have od132 : A 14 2=(A 13 2+L 13 2)%10+(A 13 2+H 13 3)%10 := hodd 13 (Or.inr (Or.inl rfl)) 2 (by decide)
  have od133 : A 14 3=(A 13 3+L 13 3)%10+(A 13 3+H 13 4)%10 := hodd 13 (Or.inr (Or.inl rfl)) 3 (by decide)

  have l141 := hL 14 1
  have l142 := hL 14 2
  have l143 := hL 14 3
  have lo141 : L 14 2=(A 14 1+L 14 1)/10 := hlow 14 1 (by decide)
  have lo142 : L 14 3=(A 14 2+L 14 2)/10 := hlow 14 2 (by decide)
  have hi142 : H 14 2=(A 14 2+H 14 3)/10 := hhigh 14 2 (by decide)
  have hi143 : H 14 3=(A 14 3+H 14 4)/10 := hhigh 14 3 (by decide)
  have ev142 : A 15 2=(A 14 2+L 14 2)%10+(A 14 1+H 14 2)%10 := heven 14 (Or.inr (Or.inl rfl)) 2 (by decide) (by decide)
  have ev143 : A 15 3=(A 14 3+L 14 3)%10+(A 14 2+H 14 3)%10 := heven 14 (Or.inr (Or.inl rfl)) 3 (by decide) (by decide)

  have l152 := hL 15 2
  have l153 := hL 15 3
  have lo152 : L 15 3=(A 15 2+L 15 2)/10 := hlow 15 2 (by decide)
  have hi153 : H 15 3=(A 15 3+H 15 4)/10 := hhigh 15 3 (by decide)
  have l161 := hL 16 1
  have l162 := hL 16 2
  have l163 := hL 16 3
  have lo161 : L 16 2=(A 16 1+L 16 1)/10 := hlow 16 1 (by decide)
  have lo162 : L 16 3=(A 16 2+L 16 2)/10 := hlow 16 2 (by decide)
  have hi162 : H 16 2=(A 16 2+H 16 3)/10 := hhigh 16 2 (by decide)
  have hi163 : H 16 3=(A 16 3+H 16 4)/10 := hhigh 16 3 (by decide)
  have ev162 : A 17 2=(A 16 2+L 16 2)%10+(A 16 1+H 16 2)%10 := heven 16 (Or.inr (Or.inr rfl)) 2 (by decide) (by decide)
  have ev163 : A 17 3=(A 16 3+L 16 3)%10+(A 16 2+H 16 3)%10 := heven 16 (Or.inr (Or.inr rfl)) 3 (by decide) (by decide)
  have l172 := hL 17 2
  have lo172 : L 17 3=(A 17 2+L 17 2)/10 := hlow 17 2 (by decide)

  rcases first12 with hlarge | hnine
  · have row13 : 8≤A 13 1 ∧ A 13 1≤10 ∧
        A 13 2=5 ∧ A 13 3=5 := isolated_large_row13 A L H hlarge last12 h12 l120 l121 l122 l123 lo120 lo121 lo122 hi121 hi122 hi123 ev121 ev122 ev123
    have row14 : A 14 2=10+L 13 2 ∧ A 14 3=10 := isolated_large_row14 A L H row13 h13 l132 l133 lo132 hi132 hi133 od132 od133
    have last15 : A 15 3=2+L 13 2 := isolated_large_last15 A L H row14 h14 l132 l142 l143 lo142 hi143 ev143
    have next16 : A 16 2=4+2*L 13 2+L 15 3 := isolated_large_next16 A L H last15 l132 l153 crop15last
    have fixed16 : A 16 2=4 ∧ L 13 2=0 ∧ L 15 3=0 := isolated_large_fixed16 A L H next16 l132 l153 late.2.2.2
    have small13 : A 13 1+L 13 1<10 := isolated_large_small13 A L H lo131 fixed16
    have first14 : A 14 1=2*A 13 1+L 13 1 ∧
        16≤A 14 1 ∧ A 14 1≤18 := isolated_large_first14 A L H row13 h13 hi132 hi133 od131 small13 (hA 14 1)
    have middle15 : A 15 2+8=A 14 1 ∧ 8≤A 15 2 := isolated_large_middle15 A L H row14 fixed16 first14 h14 l141 l142 lo141 hi142 hi143 ev142
    have middle15small : A 15 2+L 15 2<10 := isolated_large_middle15small A L H fixed16 lo152
    have first16 : A 16 1=2*A 15 2+L 15 2 ∧
        16≤A 16 1 ∧ A 16 1≤18 := isolated_large_first16 A L H middle15 middle15small last15 fixed16 h15 hi153 crop15middle (hA 16 1)
    have row17 : 11≤A 17 2 ∧ A 17 2≤13 ∧ A 17 3=5 := isolated_large_row17 A L H first16 fixed16 ⟨late.1,late.2.1⟩ h16 l161 l162 l163 lo161 lo162 hi162 hi163 ev162 ev163
    have carry17 : L 17 3=1 := isolated_large_carry17 A L H row17 l172 lo172
    exact isolated_large_contradiction A L H row17 carry17 late.2.2.1
  · have row13 : 1≤A 13 1 ∧ A 13 1≤2 ∧
        A 13 2=6 ∧ A 13 3=5 := isolated_nine_row13 A L H hnine last12 h12 l120 l121 l122 l123 lo120 lo121 lo122 hi121 hi122 hi123 ev121 ev122 ev123
    have row14 : 2≤A 14 1 ∧ A 14 1≤5 ∧
        A 14 2=12 ∧ A 14 3=10 := isolated_nine_row14 A L H row13 h13 l131 l132 l133 lo131 lo132 hi132 hi133 od131 od132 od133
    have row15 : A 15 2=A 14 1+3 ∧ A 15 3=4 := isolated_nine_row15 A L H row14 h14 l141 l142 l143 lo141 lo142 hi142 hi143 ev142 ev143
    have carry15 : L 15 3=0 := isolated_nine_carry15 A L H row14 row15 l152 lo152
    have next16 : A 16 2=8 := isolated_nine_next16 A L H row15 carry15 crop15last
    exact isolated_nine_contradiction A L H next16 late.2.2.2

/-- Actual cap coordinate counted from the right; depth1 is the last
cap coefficient. The public width bounds keep every displayed depth in range. -/
def capCell (k : Nat) (R : Nat → List Nat) (u d : Nat) : Nat :=
  (periodicRow (304*k) R u).getD ((R 0).length-d) 0

/-- The two phase-eleven terminal cap tails [8,5,2,5] and [9,5,2,5]
cannot occur in the SAME complete positive304*k return. All four displayed
coordinates are inside the cap, including at the minimal width4. -/
theorem returning_phase_eleven_tail_obstruction
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 4≤(R 0).length)
    (hb : capCell k R 11 3=5)
    (hc : capCell k R 11 2=2)
    (hd : capCell k R 11 1=5) :
    capCell k R 11 4≠8 ∧ capCell k R 11 4≠9 := by
  have impossible (ha : capCell k R 11 4=8 ∨ capCell k R 11 4=9) : False := by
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
      simpa only [Q,fullRow,List.length_append,hb,hr,j] using
        scoped_anchor_length 4 (R 0).length 4 (by decide)
    have hcrop (u : Nat) (hu : (11≤u ∧ u≤14) ∨ (16≤u ∧ u≤18)) :
        (rightFrameAt u).targetLeft.length=0 := by
      have hc : u=11 ∨ u=12 ∨ u=13 ∨ u=14 ∨ u=16 ∨ u=17 ∨ u=18 :=
        scoped_zero_crop_phases u hu
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have hA (u i : Nat) : A u i≤18 :=
      existingPhaseElevenCellBound (Q u) (hedge u).1 (j+i)
    have hL (u i : Nat) : L u i≤1 :=
      existingPhaseElevenLowBound (Q u) (hedge u).1 (rightFrameAt u).lowIn
        (j+i) (low_in_le u)
    have hlow (u i : Nat) (hi : i≤3) :
        L u (i+1)=(A u i+L u i)/10 := by
      have hh := existingPhaseElevenLowSucc (Q u) (rightFrameAt u).lowIn (j+i)
        (by rw [hlen] <;> exact scoped_tail_lt j 3 i hi)
      simpa only [A,L,Nat.add_assoc] using hh
    have hhigh (u i : Nat) (hi : i≤3) :
        H u i=(A u i+H u (i+1))/10 := by
      have hh := existingPhaseElevenHighSucc (Q u) (rightFrameAt u).highIn (j+i)
        (by rw [hlen] <;> exact scoped_tail_lt j 3 i hi)
      simpa only [A,H,Nat.add_assoc] using hh
    have hhighEnd (u : Nat) : H u 4=(rightFrameAt u).highIn := by
      change exitCarry ((Q u).drop (j+4)).reverse (rightFrameAt u).highIn=_
      rw [←hlen u,List.drop_length] <;> rfl
    have hlowEnd (u : Nat) : L u 4=exitCarry (Q u) (rightFrameAt u).lowIn := by
      change exitCarry ((Q u).take (j+4)) (rightFrameAt u).lowIn=_
      rw [←hlen u,List.take_length]
    have hlast (u : Nat) : (Q u).reverse.headD 0=A u 3 :=
      reverse_head_at_last (Q u) (j+3) (by rw [hlen] <;> exact scoped_last_length j 3)
    have hodd (u : Nat) (hu : u=11 ∨ u=13 ∨ u=17)
        (i : Nat) (hi : i≤3) :
        A (u+1) i=(A u i+L u i)%10+(A u i+H u (i+1))%10 := by
      have hb : (11≤u ∧ u≤14) ∨ (16≤u ∧ u≤18) := by
        rcases hu with rfl | rfl | rfl <;> decide
      have hp : ¬u%2=0 := by
        rcases hu with rfl | rfl | rfl <;> decide
      have hs := right_cap_interior_step u (j+i) (Q u) (Q (u+1))
        (hedge u) (scoped_anchor_positive 4 (R 0).length i (by decide))
        (by rw [hlen] <;> exact scoped_tail_lt j 3 i hi)
        (by rw [hcrop u hb] <;> exact Nat.zero_le _)
        (by rw [hcrop u hb,Nat.sub_zero,hlen] <;> exact scoped_tail_lt j 3 i hi)
      simpa only [A,L,H,cell,hcrop u hb,Nat.sub_zero,hp,ite_false,Nat.add_assoc] using hs
    have heven (u : Nat) (hu : u=12 ∨ u=14 ∨ u=16)
        (i : Nat) (hi : 1≤i) (hi3 : i≤3) :
        A (u+1) i=(A u i+L u i)%10+(A u (i-1)+H u i)%10 := by
      have hb : (11≤u ∧ u≤14) ∨ (16≤u ∧ u≤18) := by
        rcases hu with rfl | rfl | rfl <;> decide
      have hp : u%2=0 := by
        rcases hu with rfl | rfl | rfl <;> decide
      have hj : j+i-1=j+(i-1) := scoped_predecessor_index j i hi
      have hs := right_cap_interior_step u (j+i) (Q u) (Q (u+1))
        (hedge u) (scoped_anchor_positive 4 (R 0).length i (by decide))
        (by rw [hlen] <;> exact scoped_tail_lt j 3 i hi3)
        (by rw [hcrop u hb] <;> exact Nat.zero_le _)
        (by rw [hcrop u hb,Nat.sub_zero,hlen] <;> exact scoped_tail_lt j 3 i hi3)
      simpa only [A,L,H,cell,hcrop u hb,Nat.sub_zero,hp,ite_true,hj] using hs
    have crop15last : A 16 2=(A 15 3+L 15 3)%10+A 15 3%10 := by
      have hc : (rightFrameAt 15).targetLeft.length=1 := rfl
      have hp : ¬15%2=0 := by decide
      have hj : j+3-1=j+2 := scoped_crop_index j 2
      have hh : highAt (Q 15) (rightFrameAt 15).highIn (j+4)=0 := by
        change H 15 4=0
        rw [hhighEnd] <;> rfl
      have hs := right_cap_interior_step 15 (j+3) (Q 15) (Q 16)
        (hedge 15) (scoped_anchor_positive 4 (R 0).length 3 (by decide))
        (by rw [hlen] <;> exact scoped_tail_lt j 3 3 (by decide))
        (by rw [hc] <;> exact scoped_anchor_positive 4 (R 0).length 3 (by decide))
        (by rw [hc,hlen,hj] <;> exact scoped_tail_lt j 3 2 (by decide))
      simpa only [A,L,H,cell,hc,hj,hp,ite_false,Nat.add_assoc,hh,Nat.add_zero] using hs
    have crop15middle : A 16 1=
        (A 15 2+L 15 2)%10+(A 15 2+H 15 3)%10 := by
      have hc : (rightFrameAt 15).targetLeft.length=1 := rfl
      have hp : ¬15%2=0 := by decide
      have hj : j+2-1=j+1 := scoped_crop_index j 1
      have hs := right_cap_interior_step 15 (j+2) (Q 15) (Q 16)
        (hedge 15) (scoped_anchor_positive 4 (R 0).length 2 (by decide))
        (by rw [hlen] <;> exact scoped_tail_lt j 3 2 (by decide))
        (by rw [hc] <;> exact scoped_anchor_positive 4 (R 0).length 2 (by decide))
        (by rw [hc,hlen,hj] <;> exact scoped_tail_lt j 3 1 (by decide))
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
            exitCarry (Q 15) (rightFrameAt 15).lowIn=1 :=
          scoped_bit_cases _ he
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
        have hh := odd_raw_terminal_cell (Q 15) (rightFrameAt 15).lowIn 0
          (5+exitCarry (Q 15) (rightFrameAt 15).lowIn) 5
        exact hh.trans (scoped_raw_five _)
      have hout := (hedge 15).2.2.1
      change frameWindow (rightFrameAt 15) (Q 15)=
        (rightFrameAt 15).targetLeft++Q 16++[] at hout
      have hc : (rightFrameAt 15).targetLeft.length=1 := rfl
      have hj : (rightFrameAt 15).targetLeft.length+(j+3)=(Q 15).length := by
        rw [hc,hlen]
        exact scoped_crop_length j 3
      have hm := existingPhaseElevenMiddleGet (rightFrameAt 15).targetLeft (Q 16) []
        (j+3) (by rw [hlen] <;> exact scoped_tail_lt j 3 3 (by decide))
      rw [hj] at hm
      have hh := congrArg (fun W : List Nat => W.getD (Q 15).length 0) hout
      have ht : (frameWindow (rightFrameAt 15) (Q 15)).getD (Q 15).length 0=A 16 3 :=
        hh.trans hm
      rw [hlowEnd]
      exact ht.symm.trans hraw
    have term16 : 2=L 16 4+(A 16 3+1)%10 := by
      have ht := even_edge_last_output 16 (periodicRow (304*k) R 16) (Q 17)
        (by rw [existingPhaseElevenWidth k R hk h 16]
            exact scoped_width_positive (R 0).length hw) (hedge 16)
        (by rfl) (by rfl) (by change (Q 16).length=(Q 17).length; rw [hlen,hlen])
      change 2=0+exitCarry (Q 16) (rightFrameAt 16).lowIn+
        ((Q 16).reverse.headD 0+1)%10 at ht
      simpa only [Nat.zero_add,←hlowEnd 16,hlast 16] using ht
    have term18 : 1=L 18 4+A 18 3%10 := by
      have ht := even_edge_last_output 18 (periodicRow (304*k) R 18) (Q 19)
        (by rw [existingPhaseElevenWidth k R hk h 18]
            exact scoped_width_positive (R 0).length hw) (hedge 18)
        (by rfl) (by rfl) (by change (Q 18).length=(Q 19).length; rw [hlen,hlen])
      change 5=4+exitCarry (Q 18) (rightFrameAt 18).lowIn+
        ((Q 18).reverse.headD 0+0)%10 at ht
      simp only [Nat.add_zero,←hlowEnd 18,hlast 18] at ht
      exact scoped_terminal_eighteen _ _ ht
    have exit17 : L 17 4=0 := by
      rw [hlowEnd]
      exact odd_terminal_exit_zero (rightFrameAt 17) (Q 17) (Q 18) 2
        (low_in_le 17) (hedge 17) (by rw [hlen,hlen])
        ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    have hcap (i : Nat) (hi : i≤3) : A 11 i=capCell k R 11 (4-i) := by
      have hb : (word 11).length=8 := (existingPhaseElevenPorts 11).1
      have hj : j+i=(word 11).length+((R 0).length-(4-i)) := by
        simpa only [j,hb] using scoped_cap_index 4 (R 0).length 4 i
          (by decide) hw (Nat.le_trans hi (by decide))
      change (word 11++periodicRow (304*k) R 11).getD (j+i) 0=
        (periodicRow (304*k) R 11).getD ((R 0).length-(4-i)) 0
      rw [hj]
      exact existingPhaseElevenAppendGet (word 11) (periodicRow (304*k) R 11)
        ((R 0).length-(4-i))
    have hc0 : A 11 0=capCell k R 11 4 := hcap 0 (by decide)
    have hc1 : A 11 1=capCell k R 11 3 := hcap 1 (by decide)
    have hc2 : A 11 2=capCell k R 11 2 := hcap 2 (by decide)
    have hc3 : A 11 3=capCell k R 11 1 := hcap 3 (by decide)
    exact phase_eleven_tail_scalar A L H hA hL hlow hhigh
      (by rw [hhighEnd] <;> rfl) (by rw [hhighEnd] <;> rfl)
      (by rw [hhighEnd] <;> rfl) (by rw [hhighEnd] <;> rfl)
      (by rw [hhighEnd] <;> rfl) (by rw [hhighEnd] <;> rfl)
      (by rw [hhighEnd] <;> rfl) hodd heven
      (by simpa only [hc0] using ha) (by simpa only [hc1] using hb)
      (by simpa only [hc2] using hc) (by simpa only [hc3] using hd)
      raw16 crop15last crop15middle term16 term18 exit17
  exact ⟨fun ha => impossible (Or.inl ha),fun ha => impossible (Or.inr ha)⟩

/-- The actual next-row fifth-last cap coefficient cannot be2 when
the final four phase-nine cap coefficients are [6,10,10,6]. The proof
uses the actual predecessor inlet at phase9, the SAME rows at phases9
and10, and the phase-eleven obstruction above. -/
theorem returning_phase_nine_fifth_last_not_two
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 5≤(R 0).length)
    (ha : capCell k R 9 4=6)
    (hb : capCell k R 9 3=10)
    (hc : capCell k R 9 2=10)
    (hd : capCell k R 9 1=6) :
    capCell k R 9 5≠2 := by
  intro hy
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
    simpa only [Q,fullRow,List.length_append,hb,hr,j] using
      scoped_anchor_length 4 (R 0).length 4 (by decide)
  have hcap (u i : Nat) (hi : i≤3) : A u i=capCell k R u (4-i) := by
    have hb : (word u).length=8 := (existingPhaseElevenPorts u).1
    have hj : j+i=(word u).length+((R 0).length-(4-i)) := by
      simpa only [j,hb] using scoped_cap_index 4 (R 0).length 4 i
        (by decide) (Nat.le_trans (show 4≤5 by decide) hw)
        (Nat.le_trans hi (by decide))
    change (word u++periodicRow (304*k) R u).getD (j+i) 0=
      (periodicRow (304*k) R u).getD ((R 0).length-(4-i)) 0
    rw [hj]
    exact existingPhaseElevenAppendGet (word u) (periodicRow (304*k) R u)
      ((R 0).length-(4-i))
  have hycap : y=capCell k R 9 5 := by
    have hb : (word 9).length=8 := (existingPhaseElevenPorts 9).1
    have hj : j-1=(word 9).length+((R 0).length-5) := by
      simpa only [j,hb] using scoped_cap_predecessor 4 (R 0).length 4
        (by decide) hw
    change (word 9++periodicRow (304*k) R 9).getD (j-1) 0=
      (periodicRow (304*k) R 9).getD ((R 0).length-5) 0
    rw [hj]
    exact existingPhaseElevenAppendGet (word 9) (periodicRow (304*k) R 9)
      ((R 0).length-5)
  have start : A 9 0=6 ∧ A 9 1=10 ∧ A 9 2=10 ∧ A 9 3=6 ∧ y=2 := by
    have h0 : A 9 0=capCell k R 9 4 := hcap 9 0 (by decide)
    have h1 : A 9 1=capCell k R 9 3 := hcap 9 1 (by decide)
    have h2 : A 9 2=capCell k R 9 2 := hcap 9 2 (by decide)
    have h3 : A 9 3=capCell k R 9 1 := hcap 9 3 (by decide)
    exact ⟨h0.trans ha,h1.trans hb,h2.trans hc,h3.trans hd,hycap.trans hy⟩
  have hL (u i : Nat) : L u i≤1 :=
    existingPhaseElevenLowBound (Q u) (hedge u).1 (rightFrameAt u).lowIn
      (j+i) (low_in_le u)
  have hs9 : s9≤1 :=
    existingPhaseElevenLowBound (Q 9) (hedge 9).1 (rightFrameAt 9).lowIn
      (j-1) (low_in_le 9)
  have hs10 : s10≤1 :=
    existingPhaseElevenLowBound (Q 10) (hedge 10).1 (rightFrameAt 10).lowIn
      (j-1) (low_in_le 10)
  have hlow (u i : Nat) (hi : i≤3) :
      L u (i+1)=(A u i+L u i)/10 := by
    have hh := existingPhaseElevenLowSucc (Q u) (rightFrameAt u).lowIn (j+i)
      (by rw [hlen] <;> exact scoped_tail_lt j 3 i hi)
    simpa only [A,L,Nat.add_assoc] using hh
  have hhigh (u i : Nat) (hi : i≤3) :
      H u i=(A u i+H u (i+1))/10 := by
    have hh := existingPhaseElevenHighSucc (Q u) (rightFrameAt u).highIn (j+i)
      (by rw [hlen] <;> exact scoped_tail_lt j 3 i hi)
    simpa only [A,H,Nat.add_assoc] using hh
  have hhighEnd (u : Nat) : H u 4=(rightFrameAt u).highIn := by
    change exitCarry ((Q u).drop (j+4)).reverse (rightFrameAt u).highIn=_
    rw [←hlen u,List.drop_length] <;> rfl
  have h9 : H 9 4=0 := by rw [hhighEnd] <;> rfl
  have h10 : H 10 4=1 := by rw [hhighEnd] <;> rfl
  have inlet9 : L 9 0=(y+s9)/10 := by
    have hh := existingPhaseElevenLowSucc (Q 9) (rightFrameAt 9).lowIn (j-1)
      (by rw [hlen] <;> exact scoped_predecessor_lt j 4 (by decide))
    have hj : j-1+1=j :=
      scoped_predecessor_succ 4 (R 0).length (by decide)
    simpa only [L,y,s9,hj,Nat.add_zero] using hh
  have inlet10 : L 10 0=(p+s10)/10 := by
    have hh := existingPhaseElevenLowSucc (Q 10) (rightFrameAt 10).lowIn (j-1)
      (by rw [hlen] <;> exact scoped_predecessor_lt j 4 (by decide))
    have hj : j-1+1=j :=
      scoped_predecessor_succ 4 (R 0).length (by decide)
    simpa only [L,p,s10,hj,Nat.add_zero] using hh
  have predecessor9 : p=(y+s9)%10+(y+H 9 0)%10 := by
    have hc : (rightFrameAt 9).targetLeft.length=0 := rfl
    have hp : ¬9%2=0 := by decide
    have hj : j-1+1=j :=
      scoped_predecessor_succ 4 (R 0).length (by decide)
    have hs := right_cap_interior_step 9 (j-1) (Q 9) (Q 10)
      (hedge 9) (scoped_predecessor_positive 4 (R 0).length (by decide))
      (by rw [hlen] <;> exact scoped_predecessor_lt j 4 (by decide))
      (by rw [hc] <;> exact Nat.zero_le _)
      (by rw [hc,Nat.sub_zero,hlen] <;> exact scoped_predecessor_lt j 4 (by decide))
    simpa only [p,y,s9,H,cell,hc,Nat.sub_zero,hp,ite_false,hj,Nat.add_zero] using hs
  have hodd9 (i : Nat) (hi : i≤3) :
      A 10 i=(A 9 i+L 9 i)%10+(A 9 i+H 9 (i+1))%10 := by
    have hc : (rightFrameAt 9).targetLeft.length=0 := rfl
    have hp : ¬9%2=0 := by decide
    have hs := right_cap_interior_step 9 (j+i) (Q 9) (Q 10)
      (hedge 9) (scoped_anchor_positive 4 (R 0).length i (by decide))
      (by rw [hlen] <;> exact scoped_tail_lt j 3 i hi)
      (by rw [hc] <;> exact Nat.zero_le _)
      (by rw [hc,Nat.sub_zero,hlen] <;> exact scoped_tail_lt j 3 i hi)
    simpa only [A,L,H,cell,hc,Nat.sub_zero,hp,ite_false,Nat.add_assoc] using hs
  have edge100 : A 11 0=(A 10 0+L 10 0)%10+(p+H 10 0)%10 := by
    have hc : (rightFrameAt 10).targetLeft.length=0 := rfl
    have hp : 10%2=0 := by decide
    have hs := right_cap_interior_step 10 j (Q 10) (Q 11)
      (hedge 10) (scoped_anchor_positive 4 (R 0).length 0 (by decide))
      (by rw [hlen] <;> exact scoped_tail_lt j 3 0 (by decide))
      (by rw [hc] <;> exact Nat.zero_le _)
      (by rw [hc,Nat.sub_zero,hlen] <;> exact scoped_tail_lt j 3 0 (by decide))
    simpa only [A,L,H,p,cell,hc,Nat.sub_zero,Nat.add_zero,hp,ite_true] using hs
  have heven10 (i : Nat) (hi : 1≤i) (hi3 : i≤3) :
      A 11 i=(A 10 i+L 10 i)%10+(A 10 (i-1)+H 10 i)%10 := by
    have hc : (rightFrameAt 10).targetLeft.length=0 := rfl
    have hp : 10%2=0 := by decide
    have hj : j+i-1=j+(i-1) := scoped_predecessor_index j i hi
    have hs := right_cap_interior_step 10 (j+i) (Q 10) (Q 11)
      (hedge 10) (scoped_anchor_positive 4 (R 0).length i (by decide))
      (by rw [hlen] <;> exact scoped_tail_lt j 3 i hi3)
      (by rw [hc] <;> exact Nat.zero_le _)
      (by rw [hc,Nat.sub_zero,hlen] <;> exact scoped_tail_lt j 3 i hi3)
    simpa only [A,L,H,cell,hc,Nat.sub_zero,hp,ite_true,hj] using hs
  have l90 := hL 9 0
  have l91 := hL 9 1
  have l92 := hL 9 2
  have l93 := hL 9 3
  have lo90 : L 9 1=(A 9 0+L 9 0)/10 := hlow 9 0 (by decide)
  have lo91 : L 9 2=(A 9 1+L 9 1)/10 := hlow 9 1 (by decide)
  have lo92 : L 9 3=(A 9 2+L 9 2)/10 := hlow 9 2 (by decide)
  have hi90 : H 9 0=(A 9 0+H 9 1)/10 := hhigh 9 0 (by decide)
  have hi91 : H 9 1=(A 9 1+H 9 2)/10 := hhigh 9 1 (by decide)
  have hi92 : H 9 2=(A 9 2+H 9 3)/10 := hhigh 9 2 (by decide)
  have hi93 : H 9 3=(A 9 3+H 9 4)/10 := hhigh 9 3 (by decide)
  have od90 : A 10 0=(A 9 0+L 9 0)%10+(A 9 0+H 9 1)%10 := hodd9 0 (by decide)
  have od91 : A 10 1=(A 9 1+L 9 1)%10+(A 9 1+H 9 2)%10 := hodd9 1 (by decide)
  have od92 : A 10 2=(A 9 2+L 9 2)%10+(A 9 2+H 9 3)%10 := hodd9 2 (by decide)
  have od93 : A 10 3=(A 9 3+L 9 3)%10+(A 9 3+H 9 4)%10 := hodd9 3 (by decide)
  have row10 : A 10 0=13 ∧ A 10 1=1 ∧ A 10 2=1 ∧ A 10 3=13 ∧ p=4+s9 := isolated_nine_row10 A L H y p s9 start hs9 inlet9 predecessor9 h9 l90 l91 l92 l93 lo90 lo91 lo92 hi90 hi91 hi92 hi93 od90 od91 od92 od93
  have l100 := hL 10 0
  have l101 := hL 10 1
  have l102 := hL 10 2
  have l103 := hL 10 3
  have lo100 : L 10 1=(A 10 0+L 10 0)/10 := hlow 10 0 (by decide)
  have lo101 : L 10 2=(A 10 1+L 10 1)/10 := hlow 10 1 (by decide)
  have lo102 : L 10 3=(A 10 2+L 10 2)/10 := hlow 10 2 (by decide)
  have hi100 : H 10 0=(A 10 0+H 10 1)/10 := hhigh 10 0 (by decide)
  have hi101 : H 10 1=(A 10 1+H 10 2)/10 := hhigh 10 1 (by decide)
  have hi102 : H 10 2=(A 10 2+H 10 3)/10 := hhigh 10 2 (by decide)
  have hi103 : H 10 3=(A 10 3+H 10 4)/10 := hhigh 10 3 (by decide)
  have ev101 : A 11 1=(A 10 1+L 10 1)%10+(A 10 0+H 10 1)%10 := heven10 1 (by decide) (by decide)
  have ev102 : A 11 2=(A 10 2+L 10 2)%10+(A 10 1+H 10 2)%10 := heven10 2 (by decide) (by decide)
  have ev103 : A 11 3=(A 10 3+L 10 3)%10+(A 10 2+H 10 3)%10 := heven10 3 (by decide) (by decide)
  have row11 : (A 11 0=8 ∨ A 11 0=9) ∧
      A 11 1=5 ∧ A 11 2=2 ∧ A 11 3=5 := isolated_nine_row11 A L H p s9 s10 row10 hs9 hs10 inlet10 h10 l100 l101 l102 l103 lo100 lo101 lo102 hi100 hi101 hi102 hi103 edge100 ev101 ev102 ev103
  have c0 : A 11 0=capCell k R 11 4 := hcap 11 0 (by decide)
  have c1 : A 11 1=capCell k R 11 3 := hcap 11 1 (by decide)
  have c2 : A 11 2=capCell k R 11 2 := hcap 11 2 (by decide)
  have c3 : A 11 3=capCell k R 11 1 := hcap 11 3 (by decide)
  have impossible := returning_phase_eleven_tail_obstruction k R hk h
    (Nat.le_trans (show 4≤5 by decide) hw)
    (c1.symm.trans row11.2.1) (c2.symm.trans row11.2.2.1)
    (c3.symm.trans row11.2.2.2)
  rcases row11.1 with he | he
  · exact impossible.1 (c0.symm.trans he)
  · exact impossible.2 (c0.symm.trans he)

/-- A conditional leftward obstruction for the actual phase-eight cap.
If the last five coefficients have the necessary pattern
[z,a,a,c,10], with z in{1,10} and a,c in{5,14}, then the sixth-last
coefficient is neither1 nor10. These suffix conditions remain explicit;
this theorem does not supply the adjacent-pair equality. -/
theorem returning_phase_eight_sixth_last_not_one_or_ten
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 6≤(R 0).length)
    (hz : capCell k R 8 5=1 ∨ capCell k R 8 5=10)
    (hpair : capCell k R 8 4=capCell k R 8 3)
    (ha : capCell k R 8 3=5 ∨ capCell k R 8 3=14)
    (hc : capCell k R 8 2=5 ∨ capCell k R 8 2=14)
    (hd : capCell k R 8 1=10) :
    capCell k R 8 6≠1 ∧ capCell k R 8 6≠10 := by
  have impossible (hp : capCell k R 8 6=1 ∨ capCell k R 8 6=10) : False := by
    let Q := fun u => fullRow k R u
    let j := 3+(R 0).length
    let A := fun u i => cell (Q u) (j+i)
    let L := fun i => lowAt (Q 8) (rightFrameAt 8).lowIn (j+i)
    let H := fun i => highAt (Q 8) (rightFrameAt 8).highIn (j+i)
    let p := cell (Q 8) (j-1)
    let plow := lowAt (Q 8) (rightFrameAt 8).lowIn (j-1)
    have hedge (u : Nat) : Accept (rightFrameAt u) (Q u) (Q (u+1)) :=
      existingPhaseElevenEdge k R hk h u
    have hlen (u : Nat) : (Q u).length=j+5 := by
      have hb := (existingPhaseElevenPorts u).1
      have hr := existingPhaseElevenWidth k R hk h u
      simpa only [Q,fullRow,List.length_append,hb,hr,j] using
        scoped_anchor_length 3 (R 0).length 5 (by decide)
    have hcap (u i : Nat) (hi : i≤4) : A u i=capCell k R u (5-i) := by
      have hb : (word u).length=8 := (existingPhaseElevenPorts u).1
      have hj : j+i=(word u).length+((R 0).length-(5-i)) := by
        simpa only [j,hb] using scoped_cap_index 3 (R 0).length 5 i
          (by decide) (Nat.le_trans (show 5≤6 by decide) hw)
          (Nat.le_trans hi (by decide))
      change (word u++periodicRow (304*k) R u).getD (j+i) 0=
        (periodicRow (304*k) R u).getD ((R 0).length-(5-i)) 0
      rw [hj]
      exact existingPhaseElevenAppendGet (word u) (periodicRow (304*k) R u)
        ((R 0).length-(5-i))
    have hpcap : p=capCell k R 8 6 := by
      have hb : (word 8).length=8 := (existingPhaseElevenPorts 8).1
      have hj : j-1=(word 8).length+((R 0).length-6) := by
        simpa only [j,hb] using scoped_cap_predecessor 3 (R 0).length 5
          (by decide) hw
      change (word 8++periodicRow (304*k) R 8).getD (j-1) 0=
        (periodicRow (304*k) R 8).getD ((R 0).length-6) 0
      rw [hj]
      exact existingPhaseElevenAppendGet (word 8) (periodicRow (304*k) R 8)
        ((R 0).length-6)
    have hz0 : A 8 0=1 ∨ A 8 0=10 := by
      have hh : A 8 0=capCell k R 8 5 := hcap 8 0 (by decide)
      simpa only [hh] using hz
    have hpair12 : A 8 1=A 8 2 := by
      have h1 : A 8 1=capCell k R 8 4 := hcap 8 1 (by decide)
      have h2 : A 8 2=capCell k R 8 3 := hcap 8 2 (by decide)
      exact h1.trans (hpair.trans h2.symm)
    have ha2 : A 8 2=5 ∨ A 8 2=14 := by
      have hh : A 8 2=capCell k R 8 3 := hcap 8 2 (by decide)
      simpa only [hh] using ha
    have hc3 : A 8 3=5 ∨ A 8 3=14 := by
      have hh : A 8 3=capCell k R 8 2 := hcap 8 3 (by decide)
      simpa only [hh] using hc
    have hd4 : A 8 4=10 := by
      have hh : A 8 4=capCell k R 8 1 := hcap 8 4 (by decide)
      exact hh.trans hd
    have hp0 : p=1 ∨ p=10 := by simpa only [hpcap] using hp
    have hL (i : Nat) : L i≤1 :=
      existingPhaseElevenLowBound (Q 8) (hedge 8).1 (rightFrameAt 8).lowIn
        (j+i) (low_in_le 8)
    have hplow : plow≤1 :=
      existingPhaseElevenLowBound (Q 8) (hedge 8).1 (rightFrameAt 8).lowIn
        (j-1) (low_in_le 8)
    have hlow (i : Nat) (hi : i≤4) : L (i+1)=(A 8 i+L i)/10 := by
      have hh := existingPhaseElevenLowSucc (Q 8) (rightFrameAt 8).lowIn (j+i)
        (by rw [hlen] <;> exact scoped_tail_lt j 4 i hi)
      simpa only [A,L,Nat.add_assoc] using hh
    have hhigh (i : Nat) (hi : i≤4) : H i=(A 8 i+H (i+1))/10 := by
      have hh := existingPhaseElevenHighSucc (Q 8) (rightFrameAt 8).highIn (j+i)
        (by rw [hlen] <;> exact scoped_tail_lt j 4 i hi)
      simpa only [A,H,Nat.add_assoc] using hh
    have hhighEnd : H 5=0 := by
      change exitCarry ((Q 8).drop (j+5)).reverse (rightFrameAt 8).highIn=0
      rw [←hlen 8,List.drop_length] <;> rfl
    have inlet8 : L 0=(p+plow)/10 := by
      have hh := existingPhaseElevenLowSucc (Q 8) (rightFrameAt 8).lowIn (j-1)
        (by rw [hlen] <;> exact scoped_predecessor_lt j 5 (by decide))
      have hj : j-1+1=j :=
        scoped_predecessor_succ 3 (R 0).length (by decide)
      simpa only [L,p,plow,hj,Nat.add_zero] using hh
    have edge0 : A 9 0=(A 8 0+L 0)%10+(p+H 0)%10 := by
      have hc : (rightFrameAt 8).targetLeft.length=0 := rfl
      have hp : 8%2=0 := by decide
      have hs := right_cap_interior_step 8 j (Q 8) (Q 9)
        (hedge 8) (scoped_anchor_positive 3 (R 0).length 0 (by decide))
        (by rw [hlen] <;> exact scoped_tail_lt j 4 0 (by decide))
        (by rw [hc] <;> exact Nat.zero_le _)
        (by rw [hc,Nat.sub_zero,hlen] <;> exact scoped_tail_lt j 4 0 (by decide))
      simpa only [A,L,H,p,cell,hc,Nat.sub_zero,Nat.add_zero,hp,ite_true] using hs
    have edge (i : Nat) (hi : 1≤i) (hi4 : i≤4) :
        A 9 i=(A 8 i+L i)%10+(A 8 (i-1)+H i)%10 := by
      have hc : (rightFrameAt 8).targetLeft.length=0 := rfl
      have hp : 8%2=0 := by decide
      have hj : j+i-1=j+(i-1) := scoped_predecessor_index j i hi
      have hs := right_cap_interior_step 8 (j+i) (Q 8) (Q 9)
        (hedge 8) (scoped_anchor_positive 3 (R 0).length i (by decide))
        (by rw [hlen] <;> exact scoped_tail_lt j 4 i hi4)
        (by rw [hc] <;> exact Nat.zero_le _)
        (by rw [hc,Nat.sub_zero,hlen] <;> exact scoped_tail_lt j 4 i hi4)
      simpa only [A,L,H,cell,hc,Nat.sub_zero,hp,ite_true,hj] using hs
    have l0 := hL 0
    have l1 := hL 1
    have l2 := hL 2
    have l3 := hL 3
    have l4 := hL 4
    have lo0 : L 1=(A 8 0+L 0)/10 := hlow 0 (by decide)
    have lo1 : L 2=(A 8 1+L 1)/10 := hlow 1 (by decide)
    have lo2 : L 3=(A 8 2+L 2)/10 := hlow 2 (by decide)
    have lo3 : L 4=(A 8 3+L 3)/10 := hlow 3 (by decide)
    have hi0 : H 0=(A 8 0+H 1)/10 := hhigh 0 (by decide)
    have hi1 : H 1=(A 8 1+H 2)/10 := hhigh 1 (by decide)
    have hi2 : H 2=(A 8 2+H 3)/10 := hhigh 2 (by decide)
    have hi3 : H 3=(A 8 3+H 4)/10 := hhigh 3 (by decide)
    have hi4 : H 4=(A 8 4+H 5)/10 := hhigh 4 (by decide)
    have ev1 : A 9 1=(A 8 1+L 1)%10+(A 8 0+H 1)%10 := edge 1 (by decide) (by decide)
    have ev2 : A 9 2=(A 8 2+L 2)%10+(A 8 1+H 2)%10 := edge 2 (by decide) (by decide)
    have ev3 : A 9 3=(A 8 3+L 3)%10+(A 8 2+H 3)%10 := edge 3 (by decide) (by decide)
    have ev4 : A 9 4=(A 8 4+L 4)%10+(A 8 3+H 4)%10 := edge 4 (by decide) (by decide)
    have row9 : A 9 0=2 ∧ A 9 1=6 ∧ A 9 2=10 ∧ A 9 3=10 ∧ A 9 4=6 := isolated_eight_row9 A L H p plow hz0 hp0 hpair12 ha2 hc3 hd4 hplow inlet8 hhighEnd l0 l1 l2 l3 l4 lo0 lo1 lo2 lo3 hi0 hi1 hi2 hi3 hi4 edge0 ev1 ev2 ev3 ev4
    have c0 : A 9 0=capCell k R 9 5 := hcap 9 0 (by decide)
    have c1 : A 9 1=capCell k R 9 4 := hcap 9 1 (by decide)
    have c2 : A 9 2=capCell k R 9 3 := hcap 9 2 (by decide)
    have c3 : A 9 3=capCell k R 9 2 := hcap 9 3 (by decide)
    have c4 : A 9 4=capCell k R 9 1 := hcap 9 4 (by decide)
    have contradiction := returning_phase_nine_fifth_last_not_two k R hk h
      (Nat.le_trans (show 5≤6 by decide) hw)
      (c1.symm.trans row9.2.1) (c2.symm.trans row9.2.2.1)
      (c3.symm.trans row9.2.2.2.1) (c4.symm.trans row9.2.2.2.2)
    exact contradiction (c0.symm.trans row9.1)
  exact ⟨fun hp => impossible (Or.inl hp),fun hp => impossible (Or.inr hp)⟩

#print axioms returning_phase_eleven_tail_obstruction
#print axioms returning_phase_nine_fifth_last_not_two
#print axioms returning_phase_eight_sixth_last_not_one_or_ten

end NeutralNineCap.EightBulkPhaseElevenTailRestriction
