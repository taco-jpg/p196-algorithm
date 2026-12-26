import P196.NeutralNineCap.EightBulkLocalColumns
import P196.NeutralNineCap.EightBulkEvenTerminalBoundary
import P196.NeutralNineCap.EightBulkWidthTwoScalarObstruction

/-! Six actual terminal edges restrict a second inward shift of the
phase-one reference pair. If the fourth-last and third-last cap cells
equal one six-clock value, the final four coefficients must be either
[10,10,6,5] or [14,14,16,0].

This is a necessary boundary condition, not a returning-cap construction
or an exclusion of these two suffixes. Every carry is from the SAME
complete positive 304*k return. Only its actual zero-crop edges 1..6
are used. No claim propagates across the phase-seven crop or to an
arbitrary interior window. The older small-width exclusion is not rebuilt.
SOURCE ONLY: this new module has not been compiled.
-/
namespace NeutralNineCap.EightBulkSecondShiftPairRestriction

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

macro "existingSecondShiftPorts" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkRotation
    `NeutralNineCap.EightBulkRotation.port_facts))
macro "existingSecondShiftWidth" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPrefixReturn
    `NeutralNineCap.EightBulkPrefixReturn.periodic_width))
macro "existingSecondShiftCellBound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.cell_bound))
macro "existingSecondShiftLowBound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.low_bound))
macro "existingSecondShiftLowSucc" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.low_succ))
macro "existingSecondShiftHighSucc" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.high_succ))
macro "existingSecondShiftAppendGet" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.append_get_right))
macro "existingSecondShiftZipTerminal" : term =>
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
    have hg := existingSecondShiftAppendGet P.reverse [a] 0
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
  have hz := existingSecondShiftZipTerminal (digits Q F.lowIn)
    (digits Q.reverse F.highIn).reverse (b+exitCarry Q F.lowIn) b [] [] hdigits
  change ((window Q F.lowIn F.highIn [b+exitCarry Q F.lowIn] [] [b]).drop
    (digits Q F.lowIn).length).headD 0=(b+exitCarry Q F.lowIn)+b at hz
  simp only [digits_length] at hz
  rw [hout,hlen,List.drop_left] at hz
  change b+b=(b+exitCarry Q F.lowIn)+b at hz
  omega

private theorem reference_cases (rotation : Nat) :
    sixValue rotation 1=2 ∨ sixValue rotation 1=4 ∨
    sixValue rotation 1=8 ∨ sixValue rotation 1=10 ∨
    sixValue rotation 1=14 ∨ sixValue rotation 1=16 := by
  have hb : (1+rotation)%6<6 := Nat.mod_lt _ (by omega)
  have hc : (1+rotation)%6=0 ∨ (1+rotation)%6=1 ∨
      (1+rotation)%6=2 ∨ (1+rotation)%6=3 ∨
      (1+rotation)%6=4 ∨ (1+rotation)%6=5 := by omega
  rcases hc with hc | hc | hc | hc | hc | hc <;>
    simp [sixValue,sixCycle,hc]

/-- Six actual terminal edges constrain the pair one further position
inward. The forward inlet into A 1 0 is supplied by the immediately
preceding equal reference cell in the physical application below. -/
private theorem six_edge_second_shift_restriction
    (A L H : Nat → Nat → Nat) (v : Nat)
    (hv : v=2 ∨ v=4 ∨ v=8 ∨ v=10 ∨ v=14 ∨ v=16)
    (ha : A 1 0=v) (hinlet : L 1 0=v/10)
    (hA : ∀ u i, A u i≤18)
    (hL : ∀ u i, L u i≤1)
    (hlow : ∀ u i, i≤2 → L u (i+1)=(A u i+L u i)/10)
    (hhigh : ∀ u i, i≤2 → H u i=(A u i+H u (i+1))/10)
    (hh1 : H 1 3=0) (hh2 : H 2 3=1)
    (hh3 : H 3 3=0) (hh4 : H 4 3=0) (hh5 : H 5 3=0)
    (hodd : ∀ u, u=1 ∨ u=3 ∨ u=5 → ∀ i, i≤2 →
      A (u+1) i=(A u i+L u i)%10+(A u i+H u (i+1))%10)
    (heven : ∀ u, u=2 ∨ u=4 → ∀ i, 1≤i → i≤2 →
      A (u+1) i=(A u i+L u i)%10+(A u (i-1)+H u i)%10)
    (he1 : L 1 3=0) (he3 : L 3 3=0) (he5 : L 5 3=0)
    (ht2 : 2=L 2 3+(A 2 2+1)%10)
    (ht4 : 1=L 4 3+A 4 2%10)
    (ht6 : 5=L 6 3+(A 6 2+1)%10) :
    (v=10 ∧ A 1 1=6 ∧ A 1 2=5) ∨
      (v=14 ∧ A 1 1=16 ∧ A 1 2=0) := by
  have lo12 : L 1 3=(A 1 2+L 1 2)/10 := hlow 1 2 (by omega)
  have lo22 : L 2 3=(A 2 2+L 2 2)/10 := hlow 2 2 (by omega)
  have lo32 : L 3 3=(A 3 2+L 3 2)/10 := hlow 3 2 (by omega)
  have lo42 : L 4 3=(A 4 2+L 4 2)/10 := hlow 4 2 (by omega)
  have lo52 : L 5 3=(A 5 2+L 5 2)/10 := hlow 5 2 (by omega)
  have lo62 : L 6 3=(A 6 2+L 6 2)/10 := hlow 6 2 (by omega)
  have f2 := (terminal_fiber 2 1 (A 2 2) (L 2 2)
    (by omega) (hA 2 2) (hL 2 2) (by omega)).2
  have f4 := (terminal_fiber 1 0 (A 4 2) (L 4 2)
    (by omega) (hA 4 2) (hL 4 2)
    (by simpa only [Nat.add_zero,lo42] using ht4)).2
  have f6 := (terminal_fiber 5 1 (A 6 2) (L 6 2)
    (by omega) (hA 6 2) (hL 6 2) (by omega)).2
  change A 2 2=1 ∨ A 2 2=10 at f2
  change A 4 2=1 ∨ A 4 2=10 at f4
  change A 6 2=4 ∨ A 6 2=13 at f6
  have od12 : A 2 2=(A 1 2+L 1 2)%10+(A 1 2+H 1 3)%10 :=
    hodd 1 (Or.inl rfl) 2 (by omega)
  have od32 : A 4 2=(A 3 2+L 3 2)%10+(A 3 2+H 3 3)%10 :=
    hodd 3 (Or.inr (Or.inl rfl)) 2 (by omega)
  have od52 : A 6 2=(A 5 2+L 5 2)%10+(A 5 2+H 5 3)%10 :=
    hodd 5 (Or.inr (Or.inr rfl)) 2 (by omega)
  rw [hh1,Nat.add_zero] at od12
  rw [hh3,Nat.add_zero] at od32
  rw [hh5,Nat.add_zero] at od52
  have bit12 := hL 1 2
  have bit32 := hL 3 2
  have bit52 := hL 5 2
  have small1 : A 1 2+L 1 2<10 := by omega
  have small3 : A 3 2+L 3 2<10 := by omega
  have small5 : A 5 2+L 5 2<10 := by omega
  have pair1 :
      (A 1 2=0 ∧ L 1 2=1 ∧ A 2 2=1) ∨
      (A 1 2=5 ∧ L 1 2=0 ∧ A 2 2=10) := by omega
  have pair3 :
      (A 3 2=0 ∧ L 3 2=1 ∧ A 4 2=1) ∨
      (A 3 2=5 ∧ L 3 2=0 ∧ A 4 2=10) := by omega
  have last5 : A 5 2=2 ∨ A 5 2=6 := by omega
  have lo11 : L 1 2=(A 1 1+L 1 1)/10 := hlow 1 1 (by omega)
  have lo21 : L 2 2=(A 2 1+L 2 1)/10 := hlow 2 1 (by omega)
  have hi12 : H 1 2=(A 1 2+H 1 3)/10 := hhigh 1 2 (by omega)
  have hi22 : H 2 2=(A 2 2+H 2 3)/10 := hhigh 2 2 (by omega)
  rw [hh1,Nat.add_zero] at hi12
  rw [hh2] at hi22
  have od11 : A 2 1=(A 1 1+L 1 1)%10+(A 1 1+H 1 2)%10 :=
    hodd 1 (Or.inl rfl) 1 (by omega)
  have ev22 : A 3 2=(A 2 2+L 2 2)%10+(A 2 1+H 2 2)%10 :=
    heven 2 (Or.inl rfl) 2 (by omega) (by omega)
  have bound11 := hA 1 1
  have bound21 := hA 2 1
  have bit11 := hL 1 1
  have bit21 := hL 2 1
  have bit22 := hL 2 2
  have penult1 :
      (A 1 1=12 ∧ A 1 2=0 ∧ L 1 1=0 ∧ A 2 1=4 ∧ A 3 2=5) ∨
      (A 1 1=16 ∧ A 1 2=0 ∧ L 1 1=1 ∧ A 2 1=13 ∧ A 3 2=5) ∨
      (A 1 1=2 ∧ A 1 2=5 ∧ L 1 1=0 ∧ A 2 1=4 ∧ A 3 2=5) ∨
      (A 1 1=4 ∧ A 1 2=5 ∧ L 1 1=1 ∧ A 2 1=9 ∧ A 3 2=0) ∨
      (A 1 1=6 ∧ A 1 2=5 ∧ L 1 1=1 ∧ A 2 1=13 ∧ A 3 2=5) := by
    rcases pair1 with hp | hp <;> rcases pair3 with hq | hq <;> omega
  have lo31 : L 3 2=(A 3 1+L 3 1)/10 := hlow 3 1 (by omega)
  have lo41 : L 4 2=(A 4 1+L 4 1)/10 := hlow 4 1 (by omega)
  have hi32 : H 3 2=(A 3 2+H 3 3)/10 := hhigh 3 2 (by omega)
  have hi42 : H 4 2=(A 4 2+H 4 3)/10 := hhigh 4 2 (by omega)
  rw [hh3,Nat.add_zero] at hi32
  rw [hh4,Nat.add_zero] at hi42
  have od31 : A 4 1=(A 3 1+L 3 1)%10+(A 3 1+H 3 2)%10 :=
    hodd 3 (Or.inr (Or.inl rfl)) 1 (by omega)
  have ev42 : A 5 2=(A 4 2+L 4 2)%10+(A 4 1+H 4 2)%10 :=
    heven 4 (Or.inr rfl) 2 (by omega) (by omega)
  have bound31 := hA 3 1
  have bound41 := hA 4 1
  have bit31 := hL 3 1
  have bit41 := hL 4 1
  have bit42 := hL 4 2
  have penult3 :
      (A 3 2=0 ∧ (A 3 1=10 ∨ A 3 1=12 ∨ A 3 1=15 ∨ A 3 1=17)) ∨
      (A 3 2=5 ∧ (A 3 1=0 ∨ A 3 1=2 ∨ A 3 1=5 ∨ A 3 1=7)) := by
    rcases pair3 with hp | hp <;> omega
  have lo10 : L 1 1=(A 1 0+L 1 0)/10 := hlow 1 0 (by omega)
  have lo20 : L 2 1=(A 2 0+L 2 0)/10 := hlow 2 0 (by omega)
  have hi11 : H 1 1=(A 1 1+H 1 2)/10 := hhigh 1 1 (by omega)
  have hi21 : H 2 1=(A 2 1+H 2 2)/10 := hhigh 2 1 (by omega)
  have od10 : A 2 0=(A 1 0+L 1 0)%10+(A 1 0+H 1 1)%10 :=
    hodd 1 (Or.inl rfl) 0 (by omega)
  have ev21 : A 3 1=(A 2 1+L 2 1)%10+(A 2 0+H 2 1)%10 :=
    heven 2 (Or.inl rfl) 1 (by omega) (by omega)
  have bound20 := hA 2 0
  have bit10 := hL 1 0
  have bit20 := hL 2 0
  rcases hv with hv | hv | hv | hv | hv | hv <;>
    rcases penult1 with hp | hp | hp | hp | hp <;>
    rcases penult3 with hq | hq <;> omega

/-- One further inward reference pair has only two possible actual
four-cell suffixes. Width four places all four indices inside the cap.
The SAME full return hypothesis supplies every edge and every carry.
Neither exceptional suffix is asserted to extend to a complete return. -/
theorem returning_phase_one_second_shift_pair_restriction
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 4≤(R 0).length) (rotation : Nat)
    (hleft : cell (fullRow k R 1) ((fullRow k R 1).length-4)=sixValue rotation 1)
    (hright : cell (fullRow k R 1) ((fullRow k R 1).length-3)=sixValue rotation 1) :
    (cell (fullRow k R 1) ((fullRow k R 1).length-4)=10 ∧
      cell (fullRow k R 1) ((fullRow k R 1).length-3)=10 ∧
      cell (fullRow k R 1) ((fullRow k R 1).length-2)=6 ∧
      cell (fullRow k R 1) ((fullRow k R 1).length-1)=5) ∨
    (cell (fullRow k R 1) ((fullRow k R 1).length-4)=14 ∧
      cell (fullRow k R 1) ((fullRow k R 1).length-3)=14 ∧
      cell (fullRow k R 1) ((fullRow k R 1).length-2)=16 ∧
      cell (fullRow k R 1) ((fullRow k R 1).length-1)=0) := by
  let Q := fun u => fullRow k R u
  let j := 5+(R 0).length
  let A := fun u i => cell (Q u) (j+i)
  let L := fun u i => lowAt (Q u) (rightFrameAt u).lowIn (j+i)
  let H := fun u i => highAt (Q u) (rightFrameAt u).highIn (j+i)
  have hedge (u : Nat) : Accept (rightFrameAt u) (Q u) (Q (u+1)) :=
    existingLocalColumnEdge k R hk h u
  have hlen (u : Nat) : (Q u).length=j+3 := by
    have hb := (existingSecondShiftPorts u).1
    have hr := existingSecondShiftWidth k R hk h u
    simp only [Q,fullRow,List.length_append,hb,hr,j] <;> omega
  have hcrop (u : Nat) (hu : 1≤u ∧ u≤6) :
      (rightFrameAt u).targetLeft.length=0 := by
    have hc : u=1 ∨ u=2 ∨ u=3 ∨ u=4 ∨ u=5 ∨ u=6 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hA (u i : Nat) : A u i≤18 :=
    existingSecondShiftCellBound (Q u) (hedge u).1 (j+i)
  have hL (u i : Nat) : L u i≤1 :=
    existingSecondShiftLowBound (Q u) (hedge u).1 (rightFrameAt u).lowIn
      (j+i) (low_in_le u)
  have hlow (u i : Nat) (hi : i≤2) :
      L u (i+1)=(A u i+L u i)/10 := by
    have hh := existingSecondShiftLowSucc (Q u) (rightFrameAt u).lowIn (j+i)
      (by rw [hlen]; omega)
    simpa only [A,L,Nat.add_assoc] using hh
  have hhigh (u i : Nat) (hi : i≤2) :
      H u i=(A u i+H u (i+1))/10 := by
    have hh := existingSecondShiftHighSucc (Q u) (rightFrameAt u).highIn (j+i)
      (by rw [hlen]; omega)
    simpa only [A,H,Nat.add_assoc] using hh
  have hhighEnd (u : Nat) : H u 3=(rightFrameAt u).highIn := by
    change exitCarry ((Q u).drop (j+3)).reverse (rightFrameAt u).highIn=_
    rw [←hlen u,List.drop_length]
    rfl
  have hlowEnd (u : Nat) : L u 3=exitCarry (Q u) (rightFrameAt u).lowIn := by
    change exitCarry ((Q u).take (j+3)) (rightFrameAt u).lowIn=_
    rw [←hlen u,List.take_length]
  have hodd (u : Nat) (hu : u=1 ∨ u=3 ∨ u=5)
      (i : Nat) (hi : i≤2) :
      A (u+1) i=(A u i+L u i)%10+(A u i+H u (i+1))%10 := by
    have hb : 1≤u ∧ u≤6 := by rcases hu with rfl | rfl | rfl <;> omega
    have hp : ¬u%2=0 := by rcases hu with rfl | rfl | rfl <;> omega
    have hs := right_cap_interior_step u (j+i) (Q u) (Q (u+1))
      (hedge u) (by dsimp [j]; omega) (by rw [hlen]; omega)
      (by rw [hcrop u hb]; omega) (by rw [hcrop u hb,Nat.sub_zero,hlen]; omega)
    simpa only [A,L,H,cell,hcrop u hb,Nat.sub_zero,hp,ite_false,Nat.add_assoc] using hs
  have heven (u : Nat) (hu : u=2 ∨ u=4)
      (i : Nat) (hi : 1≤i) (hi2 : i≤2) :
      A (u+1) i=(A u i+L u i)%10+(A u (i-1)+H u i)%10 := by
    have hb : 1≤u ∧ u≤6 := by rcases hu with rfl | rfl <;> omega
    have hp : u%2=0 := by rcases hu with rfl | rfl <;> omega
    have hj : j+i-1=j+(i-1) := by omega
    have hs := right_cap_interior_step u (j+i) (Q u) (Q (u+1))
      (hedge u) (by dsimp [j]; omega) (by rw [hlen]; omega)
      (by rw [hcrop u hb]; omega) (by rw [hcrop u hb,Nat.sub_zero,hlen]; omega)
    simpa only [A,L,H,cell,hcrop u hb,Nat.sub_zero,hp,ite_true,hj] using hs
  have oddExit (u : Nat) (hu : u=1 ∨ u=3 ∨ u=5) : L u 3=0 := by
    rw [hlowEnd]
    rcases hu with rfl | rfl | rfl
    · exact odd_terminal_exit_zero (rightFrameAt 1) (Q 1) (Q 2) 5
        (low_in_le 1) (hedge 1) (by rw [hlen,hlen])
        ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact odd_terminal_exit_zero (rightFrameAt 3) (Q 3) (Q 4) 2
        (low_in_le 3) (hedge 3) (by rw [hlen,hlen])
        ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact odd_terminal_exit_zero (rightFrameAt 5) (Q 5) (Q 6) 5
        (low_in_le 5) (hedge 5) (by rw [hlen,hlen])
        ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have hlast (u : Nat) : (Q u).reverse.headD 0=A u 2 :=
    reverse_head_at_last (Q u) (j+2) (by rw [hlen]; omega)
  have term2 : 2=L 2 3+(A 2 2+1)%10 := by
    have ht := even_edge_last_output 2 (periodicRow (304*k) R 2) (Q 3)
      (by rw [existingSecondShiftWidth k R hk h 2]; omega) (hedge 2)
      (by rfl) (by rfl) (by change (Q 2).length=(Q 3).length; rw [hlen,hlen])
    change 2=0+exitCarry (Q 2) (rightFrameAt 2).lowIn+
      ((Q 2).reverse.headD 0+1)%10 at ht
    simpa only [Nat.zero_add,←hlowEnd 2,hlast 2] using ht
  have term4 : 1=L 4 3+A 4 2%10 := by
    have ht := even_edge_last_output 4 (periodicRow (304*k) R 4) (Q 5)
      (by rw [existingSecondShiftWidth k R hk h 4]; omega) (hedge 4)
      (by rfl) (by rfl) (by change (Q 4).length=(Q 5).length; rw [hlen,hlen])
    change 5=4+exitCarry (Q 4) (rightFrameAt 4).lowIn+
      ((Q 4).reverse.headD 0+0)%10 at ht
    simp only [Nat.add_zero,←hlowEnd 4,hlast 4] at ht
    omega
  have term6 : 5=L 6 3+(A 6 2+1)%10 := by
    have ht := even_edge_last_output 6 (periodicRow (304*k) R 6) (Q 7)
      (by rw [existingSecondShiftWidth k R hk h 6]; omega) (hedge 6)
      (by rfl) (by rfl) (by change (Q 6).length=(Q 7).length; rw [hlen,hlen])
    change 5=0+exitCarry (Q 6) (rightFrameAt 6).lowIn+
      ((Q 6).reverse.headD 0+1)%10 at ht
    simpa only [Nat.zero_add,←hlowEnd 6,hlast 6] using ht
  have hindexLeft : (Q 1).length-4=j-1 := by rw [hlen]; omega
  have hindex0 : (Q 1).length-3=j := by rw [hlen]; omega
  have hindex1 : (Q 1).length-2=j+1 := by rw [hlen]; omega
  have hindex2 : (Q 1).length-1=j+2 := by rw [hlen]; omega
  have hleft' : cell (Q 1) (j-1)=sixValue rotation 1 := by
    have hh : cell (Q 1) ((Q 1).length-4)=sixValue rotation 1 := hleft
    rw [hindexLeft] at hh
    exact hh
  have ha : A 1 0=sixValue rotation 1 := by
    change cell (Q 1) j=sixValue rotation 1
    have hh : cell (Q 1) ((Q 1).length-3)=sixValue rotation 1 := hright
    rw [hindex0] at hh
    exact hh
  have hpred : j-1+1=j := by dsimp [j]; omega
  have hcarry : L 1 0=
      (sixValue rotation 1+lowAt (Q 1) (rightFrameAt 1).lowIn (j-1))/10 := by
    have hh := existingSecondShiftLowSucc (Q 1) (rightFrameAt 1).lowIn (j-1)
      (by rw [hlen]; dsimp [j]; omega)
    rw [hpred,hleft'] at hh
    simpa only [L,Nat.add_zero] using hh
  have hbit := existingSecondShiftLowBound (Q 1) (hedge 1).1
    (rightFrameAt 1).lowIn (j-1) (low_in_le 1)
  have hinlet : L 1 0=sixValue rotation 1/10 := by
    rcases reference_cases rotation with hv | hv | hv | hv | hv | hv <;> omega
  have result := six_edge_second_shift_restriction A L H (sixValue rotation 1)
    (reference_cases rotation) ha hinlet hA hL hlow hhigh
    (by rw [hhighEnd] <;> rfl) (by rw [hhighEnd] <;> rfl)
    (by rw [hhighEnd] <;> rfl) (by rw [hhighEnd] <;> rfl)
    (by rw [hhighEnd] <;> rfl) hodd heven
    (oddExit 1 (Or.inl rfl)) (oddExit 3 (Or.inr (Or.inl rfl)))
    (oddExit 5 (Or.inr (Or.inr rfl))) term2 term4 term6
  change
    (cell (Q 1) ((Q 1).length-4)=10 ∧
      cell (Q 1) ((Q 1).length-3)=10 ∧
      cell (Q 1) ((Q 1).length-2)=6 ∧
      cell (Q 1) ((Q 1).length-1)=5) ∨
    (cell (Q 1) ((Q 1).length-4)=14 ∧
      cell (Q 1) ((Q 1).length-3)=14 ∧
      cell (Q 1) ((Q 1).length-2)=16 ∧
      cell (Q 1) ((Q 1).length-1)=0)
  rw [hindexLeft,hindex0,hindex1,hindex2,hleft']
  have hright' : cell (Q 1) j=sixValue rotation 1 := by
    simpa only [A,Nat.add_zero] using ha
  rw [hright']
  rcases result with ⟨hv,hc,hd⟩ | ⟨hv,hc,hd⟩
  · exact Or.inl ⟨hv,hv,hc,hd⟩
  · exact Or.inr ⟨hv,hv,hc,hd⟩

#print axioms returning_phase_one_second_shift_pair_restriction
end NeutralNineCap.EightBulkSecondShiftPairRestriction
