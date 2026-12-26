import P196.NeutralNineCap.EightBulkPhaseEightSuffixRestriction

/-!
Exact same-history Phase8-to-Phase9 suffix correspondence.

The accepted Phase8 theorems supply the actual last coefficient 10.
One actual even edge then identifies the complete five-cell source
fiber for the Phase9 suffix [6,10,10,6]. The source fiber does not
require the fourth- and third-last coefficients to be equal.

The equal-pair corollary reuses the accepted Phase8 equal-pair and
predecessor endpoints. Neither theorem supplies occurrence of that
pair, source fiber, or target suffix. This module is source-only and
uncompiled. No new return or global exclusion is asserted.
-/
namespace NeutralNineCap.EightBulkPhaseEightNineSuffixBridge

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkWidthTwoScalarObstruction
open NeutralNineCap.EightBulkPhaseEightSuffixRestriction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

macro "existingSuffixBridgePorts" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkRotation
    `NeutralNineCap.EightBulkRotation.port_facts))

macro "existingSuffixBridgeWidth" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPrefixReturn
    `NeutralNineCap.EightBulkPrefixReturn.periodic_width))

macro "existingSuffixBridgeEdge" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPrefixReturn
    `NeutralNineCap.EightBulkPrefixReturn.periodic_edge))

macro "existingSuffixBridgeCellBound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.cell_bound))

macro "existingSuffixBridgeLowBound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.low_bound))

macro "existingSuffixBridgeLowSucc" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.low_succ))

macro "existingSuffixBridgeHighSucc" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.high_succ))

macro "existingSuffixBridgeAppendGet" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.append_get_right))

/-- The full source fiber, with all five actual cap cells explicit. -/
def PhaseEightFiveCellFiber (k : Nat) (R : Nat → List Nat) : Prop :=
  capCell k R 8 1=10 ∧
    (capCell k R 8 5=1 ∨ capCell k R 8 5=10) ∧
    (capCell k R 8 4=5 ∨ capCell k R 8 4=14) ∧
    (capCell k R 8 3=5 ∨ capCell k R 8 3=14) ∧
    (capCell k R 8 2=5 ∨ capCell k R 8 2=14)

/-- The actual suffix required by the pending Phase9 consumers. -/
def PhaseNineFourCellSuffix (k : Nat) (R : Nat → List Nat) : Prop :=
  capCell k R 9 4=6 ∧ capCell k R 9 3=10 ∧
    capCell k R 9 2=10 ∧ capCell k R 9 1=6

/-- Backward classification is an application of the accepted terminal
fiber. The forward direction substitutes the two small source pairs. -/
private theorem even_pair_response_iff
    (v p x lp lx hn hx y : Nat)
    (hv1 : 1≤v) (hv8 : v≤8) (hp18 : p≤18)
    (hlp : lp≤1) (hlx : lx≤1) (hhn : hn≤1)
    (hcurrent : x=5 ∨ x=14)
    (hlow : lx=(p+lp)/10)
    (hhigh : hx=(x+hn)/10)
    (hedge : y=(x+lx)%10+(p+hx)%10) :
    (y=v+5 ↔ p=v ∨ p=v+9) := by
  have hv9 : v≤9 := by omega
  constructor
  · intro hy
    rcases hcurrent with h5 | h14
    · have hr : hx=0 := by omega
      have hd : (5+lx)%10=5+lx := by omega
      have he : v+5=(x+lx)%10+(p+hx)%10 := hy.symm.trans hedge
      rw [h5,hr,hd,hlow] at he
      have ht : v=(p+lp)/10+(p+0)%10 := by omega
      have hf := terminal_fiber v 0 p lp (by omega) hp18 hlp ht
      simpa only [terminalBase,Nat.sub_zero,if_pos hv9] using hf.2
    · have hr : hx=1 := by omega
      have hd : (14+lx)%10=4+lx := by omega
      have he : v+5=(x+lx)%10+(p+hx)%10 := hy.symm.trans hedge
      rw [h14,hr,hd,hlow] at he
      have ht : v+1=(p+lp)/10+(p+1)%10 := by omega
      have hf := terminal_fiber (v+1) 1 p lp (by omega) hp18 hlp ht
      have hs : v+1-1=v := by omega
      simpa only [terminalBase,hs,if_pos hv9] using hf.2
  · intro hp
    rcases hcurrent with h5 | h14 <;>
      rcases hp with hp0 | hp9 <;> omega

private theorem even_terminal_six_iff
    (p lp lx y : Nat)
    (hp18 : p≤18) (hlp : lp≤1) (hlx : lx≤1)
    (hlow : lx=(p+lp)/10)
    (hedge : y=(10+lx)%10+(p+1)%10) :
    (y=6 ↔ p=5 ∨ p=14) := by
  constructor
  · intro hy
    have hd : (10+lx)%10=lx := by omega
    have ht : 6=(p+lp)/10+(p+1)%10 := by
      rw [hd,hlow] at hedge
      omega
    have hf := terminal_fiber 6 1 p lp (by omega) hp18 hlp ht
    simpa [terminalBase] using hf.2
  · intro hp
    rcases hp with h5 | h14 <;> omega

/-- A single even step with its actual forward and reverse recurrences.
The reverse scan begins at the actual right inlet zero. -/
private theorem four_cell_response_iff
    (A B L H : Nat → Nat)
    (hA : ∀ i, A i≤18) (hL : ∀ i, L i≤1)
    (hlow : ∀ i, i≤3 → L (i+1)=(A i+L i)/10)
    (hhigh : ∀ i, i≤4 → H i=(A i+H (i+1))/10)
    (hhighEnd : H 5=0)
    (hedge : ∀ i, 1≤i → i≤4 →
      B i=(A i+L i)%10+(A (i-1)+H i)%10)
    (hlast : A 4=10) :
    ((B 1=6 ∧ B 2=10 ∧ B 3=10 ∧ B 4=6) ↔
      (A 0=1 ∨ A 0=10) ∧ (A 1=5 ∨ A 1=14) ∧
        (A 2=5 ∨ A 2=14) ∧ (A 3=5 ∨ A 3=14)) := by
  have lo0 : L 1=(A 0+L 0)/10 := hlow 0 (by omega)
  have lo1 : L 2=(A 1+L 1)/10 := hlow 1 (by omega)
  have lo2 : L 3=(A 2+L 2)/10 := hlow 2 (by omega)
  have lo3 : L 4=(A 3+L 3)/10 := hlow 3 (by omega)
  have hi1 : H 1=(A 1+H 2)/10 := hhigh 1 (by omega)
  have hi2 : H 2=(A 2+H 3)/10 := hhigh 2 (by omega)
  have hi3 : H 3=(A 3+H 4)/10 := hhigh 3 (by omega)
  have hi4 : H 4=(A 4+H 5)/10 := hhigh 4 (by omega)
  have h4 : H 4=1 := by rw [hlast,hhighEnd] at hi4; exact hi4
  have h3 : H 3≤1 := by have ha := hA 3; omega
  have h2 : H 2≤1 := by have ha := hA 2; omega
  have ev1 : B 1=(A 1+L 1)%10+(A 0+H 1)%10 :=
    hedge 1 (by omega) (by omega)
  have ev2 : B 2=(A 2+L 2)%10+(A 1+H 2)%10 :=
    hedge 2 (by omega) (by omega)
  have ev3 : B 3=(A 3+L 3)%10+(A 2+H 3)%10 :=
    hedge 3 (by omega) (by omega)
  have ev4 : B 4=(10+L 4)%10+(A 3+1)%10 := by
    simpa only [hlast,h4] using hedge 4 (by omega) (by omega)
  have endFiber : B 4=6 ↔ A 3=5 ∨ A 3=14 :=
    even_terminal_six_iff (A 3) (L 3) (L 4) (B 4)
      (hA 3) (hL 3) (hL 4) lo3 ev4
  have preceding (hc : A 3=5 ∨ A 3=14) :
      B 3=10 ↔ A 2=5 ∨ A 2=14 := by
    simpa only using even_pair_response_iff 5 (A 2) (A 3)
      (L 2) (L 3) (H 4) (H 3) (B 3)
      (by omega) (by omega) (hA 2) (hL 2) (hL 3)
      (by omega) hc lo2 hi3 ev3
  have preceding2 (hb : A 2=5 ∨ A 2=14) :
      B 2=10 ↔ A 1=5 ∨ A 1=14 := by
    simpa only using even_pair_response_iff 5 (A 1) (A 2)
      (L 1) (L 2) (H 3) (H 2) (B 2)
      (by omega) (by omega) (hA 1) (hL 1) (hL 2)
      h3 hb lo1 hi2 ev2
  have preceding3 (ha : A 1=5 ∨ A 1=14) :
      B 1=6 ↔ A 0=1 ∨ A 0=10 := by
    simpa only using even_pair_response_iff 1 (A 0) (A 1)
      (L 0) (L 1) (H 2) (H 1) (B 1)
      (by omega) (by omega) (hA 0) (hL 0) (hL 1)
      h2 ha lo0 hi1 ev1
  constructor
  · rintro ⟨hb1,hb2,hb3,hb4⟩
    have hc := endFiber.mp hb4
    have hb := (preceding hc).mp hb3
    have ha := (preceding2 hb).mp hb2
    exact ⟨(preceding3 ha).mp hb1,ha,hb,hc⟩
  · rintro ⟨hz,ha,hb,hc⟩
    exact ⟨(preceding3 ha).mpr hz,(preceding2 hb).mpr ha,
      (preceding hc).mpr hb,endFiber.mpr hc⟩

/-- Exact equivalence on the SAME complete positive 304*k return.
It neither assumes nor proves occurrence of either side. -/
theorem returning_phase_nine_suffix_iff_phase_eight_fiber
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 5≤(R 0).length) :
    (PhaseNineFourCellSuffix k R ↔ PhaseEightFiveCellFiber k R) := by
  have hw4 : 4≤(R 0).length := by omega
  have hd := (returning_phase_eight_suffix_alternatives k R hk h hw4).1
  let Q := fun u => fullRow k R u
  let j := 3+(R 0).length
  let A := fun i => cell (Q 8) (j+i)
  let B := fun i => cell (Q 9) (j+i)
  let L := fun i => lowAt (Q 8) (rightFrameAt 8).lowIn (j+i)
  let H := fun i => highAt (Q 8) (rightFrameAt 8).highIn (j+i)
  have hedge (u : Nat) : Accept (rightFrameAt u) (Q u) (Q (u+1)) :=
    existingSuffixBridgeEdge k R hk h u
  have hlen (u : Nat) : (Q u).length=j+5 := by
    have hb := (existingSuffixBridgePorts u).1
    have hr := existingSuffixBridgeWidth k R hk h u
    simp only [Q,fullRow,List.length_append,hb,hr,j] <;> omega
  have hcap (u i : Nat) (hi : i≤4) :
      cell (Q u) (j+i)=capCell k R u (5-i) := by
    have hb : (word u).length=8 := (existingSuffixBridgePorts u).1
    have hj : j+i=(word u).length+((R 0).length-(5-i)) := by
      dsimp [j]
      omega
    change (word u++periodicRow (304*k) R u).getD (j+i) 0=
      (periodicRow (304*k) R u).getD ((R 0).length-(5-i)) 0
    rw [hj]
    exact existingSuffixBridgeAppendGet (word u) (periodicRow (304*k) R u)
      ((R 0).length-(5-i))
  have hA (i : Nat) : A i≤18 :=
    existingSuffixBridgeCellBound (Q 8) (hedge 8).1 (j+i)
  have hL (i : Nat) : L i≤1 :=
    existingSuffixBridgeLowBound (Q 8) (hedge 8).1
      (rightFrameAt 8).lowIn (j+i) (low_in_le 8)
  have hlow (i : Nat) (hi : i≤3) :
      L (i+1)=(A i+L i)/10 := by
    have hs := existingSuffixBridgeLowSucc (Q 8)
      (rightFrameAt 8).lowIn (j+i) (by rw [hlen]; omega)
    simpa only [A,L,Nat.add_assoc] using hs
  have hhigh (i : Nat) (hi : i≤4) :
      H i=(A i+H (i+1))/10 := by
    have hs := existingSuffixBridgeHighSucc (Q 8)
      (rightFrameAt 8).highIn (j+i) (by rw [hlen]; omega)
    simpa only [A,H,Nat.add_assoc] using hs
  have hhighEnd : H 5=0 := by
    change exitCarry ((Q 8).drop (j+5)).reverse (rightFrameAt 8).highIn=0
    rw [←hlen 8,List.drop_length] <;> rfl
  have edge (i : Nat) (hi : 1≤i) (hi4 : i≤4) :
      B i=(A i+L i)%10+(A (i-1)+H i)%10 := by
    have hc : (rightFrameAt 8).targetLeft.length=0 := rfl
    have hp : 8%2=0 := by decide
    have hj : j+i-1=j+(i-1) := by omega
    have hs := right_cap_interior_step 8 (j+i) (Q 8) (Q 9)
      (hedge 8) (by dsimp [j]; omega) (by rw [hlen]; omega)
      (by rw [hc]; omega) (by rw [hc,Nat.sub_zero,hlen]; omega)
    simpa only [A,B,L,H,cell,hc,Nat.sub_zero,hp,ite_true,hj] using hs
  have a0 : A 0=capCell k R 8 5 := hcap 8 0 (by omega)
  have a1 : A 1=capCell k R 8 4 := hcap 8 1 (by omega)
  have a2 : A 2=capCell k R 8 3 := hcap 8 2 (by omega)
  have a3 : A 3=capCell k R 8 2 := hcap 8 3 (by omega)
  have a4 : A 4=capCell k R 8 1 := hcap 8 4 (by omega)
  have b1 : B 1=capCell k R 9 4 := hcap 9 1 (by omega)
  have b2 : B 2=capCell k R 9 3 := hcap 9 2 (by omega)
  have b3 : B 3=capCell k R 9 2 := hcap 9 3 (by omega)
  have b4 : B 4=capCell k R 9 1 := hcap 9 4 (by omega)
  have hlast : A 4=10 := a4.trans hd
  have hs := four_cell_response_iff A B L H hA hL hlow hhigh
    hhighEnd edge hlast
  rw [a0,a1,a2,a3,b1,b2,b3,b4] at hs
  change ((capCell k R 9 4=6 ∧ capCell k R 9 3=10 ∧
    capCell k R 9 2=10 ∧ capCell k R 9 1=6) ↔
    capCell k R 8 1=10 ∧
      (capCell k R 8 5=1 ∨ capCell k R 8 5=10) ∧
      (capCell k R 8 4=5 ∨ capCell k R 8 4=14) ∧
      (capCell k R 8 3=5 ∨ capCell k R 8 3=14) ∧
      (capCell k R 8 2=5 ∨ capCell k R 8 2=14))
  constructor
  · intro ht
    exact ⟨hd,hs.mp ht⟩
  · rintro ⟨_,hf⟩
    exact hs.mpr hf

/-- The accepted equal-pair and predecessor restrictions are sufficient
for the exact Phase9 antecedent. Equality itself remains a premise. -/
theorem returning_phase_eight_equal_pair_supplies_phase_nine_suffix
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 5≤(R 0).length)
    (hpair : capCell k R 8 4=capCell k R 8 3) :
    PhaseNineFourCellSuffix k R := by
  have hw4 : 4≤(R 0).length := by omega
  obtain ⟨hd,ha,hba,hc⟩ :=
    returning_phase_eight_equal_pair_alternatives k R hk h hw4 hpair
  have hz := returning_phase_eight_equal_pair_predecessor k R hk h hw hpair
  have hb : capCell k R 8 3=5 ∨ capCell k R 8 3=14 := by
    simpa only [hba] using ha
  exact (returning_phase_nine_suffix_iff_phase_eight_fiber k R hk h hw).mpr
    ⟨hd,hz,ha,hb,hc⟩

#print axioms returning_phase_nine_suffix_iff_phase_eight_fiber
#print axioms returning_phase_eight_equal_pair_supplies_phase_nine_suffix

end NeutralNineCap.EightBulkPhaseEightNineSuffixBridge
