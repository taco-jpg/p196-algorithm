import P196.NeutralNineCap.EightBulkLocalColumns
import P196.NeutralNineCap.EightBulkEvenTerminalBoundary
import P196.NeutralNineCap.EightBulkWidthTwoScalarObstruction

/-! Six true terminal edges obstruct the first inward shift of the
canonical outer uniform buffer. The two phase-one coefficients immediately
before the last coefficient cannot both be one six-clock reference value.

Every carry in the public theorem is supplied by the SAME complete
ReturningRightCaps (304*k) sequence. The argument uses actual edges 1..6,
the original zero crops at those phases, and the complete row lengths.
It does not exclude a physical return or an observation farther inward.
No graph, Fields, fixed charge, small-width exclusion, or OuterUniform
source is imported. SOURCE ONLY: this new module has not been compiled.
-/
namespace NeutralNineCap.EightBulkShiftedOuterPairObstruction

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

macro "existingShiftedPorts" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkRotation
    `NeutralNineCap.EightBulkRotation.port_facts))
macro "existingShiftedWidth" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPrefixReturn
    `NeutralNineCap.EightBulkPrefixReturn.periodic_width))
macro "existingShiftedCellBound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.cell_bound))
macro "existingShiftedLowBound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.low_bound))
macro "existingShiftedLowSucc" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.low_succ))
macro "existingShiftedHighSucc" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.high_succ))
macro "existingShiftedAppendGet" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.append_get_right))
macro "existingShiftedZipTerminal" : term =>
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
    have hg := existingShiftedAppendGet P.reverse [a] 0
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
  have hz := existingShiftedZipTerminal (digits Q F.lowIn)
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

/-- A zero actual forward exit removes both decimal wraps at the odd
last coefficient. This helper has only the two equations it consumes. -/
private theorem odd_zero_exit_linear (d l z : Nat)
    (hexit : (d+l)/10=0)
    (hodd : z=(d+l)%10+d%10) :
    z=2*d+l := by
  have hsmall : d+l<10 := by omega
  have hd : d<10 := by omega
  rw [Nat.mod_eq_of_lt hsmall,Nat.mod_eq_of_lt hd] at hodd
  omega

private theorem linear_one_ten_fiber (d l z : Nat)
    (hl : l≤1) (hz : z=2*d+l) (hf : z=1 ∨ z=10) :
    (d=0 ∧ l=1 ∧ z=1) ∨ (d=5 ∧ l=0 ∧ z=10) := by
  omega

private theorem linear_four_thirteen_fiber (d l z : Nat)
    (hl : l≤1) (hz : z=2*d+l) (hf : z=4 ∨ z=13) :
    d=2 ∨ d=6 := by
  omega

private theorem binary_cases (x : Nat) (hx : x≤1) :
    x=0 ∨ x=1 := by
  omega

/-- A bounded symbolic trace of the first two actual edges. The only
case splits are the six supplied reference values, the two actual
binary inlets, and the already-derived odd terminal fiber.
All intermediate variables are substituted before the final arithmetic
tactic; no unrelated later-edge quotient or remainder enters it. -/
private theorem reference_first_two_edges
    (v e f d z l1 l2 r2 r1 a b r22 r21 m1 m2 s t : Nat)
    (hv : v=2 ∨ v=4 ∨ v=8 ∨ v=10 ∨ v=14 ∨ v=16)
    (he : e≤1) (hf : f≤1)
    (hl1 : l1=(v+e)/10)
    (hl2 : l2=(v+l1)/10)
    (hpair : (d=0 ∧ l2=1 ∧ z=1) ∨
      (d=5 ∧ l2=0 ∧ z=10))
    (hr2 : r2=d/10)
    (hr1 : r1=(v+r2)/10)
    (ha : a=(v+e)%10+(v+r1)%10)
    (hb : b=(v+l1)%10+(v+r2)%10)
    (hr22 : r22=(z+1)/10)
    (hr21 : r21=(b+r22)/10)
    (hm1 : m1=(a+f)/10)
    (hm2 : m2=(b+m1)/10)
    (hs : s=(b+m1)%10+(a+r21)%10)
    (ht : t=(z+m2)%10+(b+r22)%10)
    (htail : t=0 ∨ t=5) :
    t=5 ∧ 8≤s ∧ s≤9 := by
  have hec := binary_cases e he
  have hfc := binary_cases f hf
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hec with rfl | rfl <;>
    rcases hfc with rfl | rfl <;>
    rcases hpair with ⟨rfl,hcarry,rfl⟩ | ⟨rfl,hcarry,rfl⟩
  all_goals
    subst l1 <;> subst l2 <;> subst r2 <;> subst r1 <;>
      subst a <;> subst b <;> subst r22 <;> subst r21 <;>
      subst m1 <;> subst m2 <;> subst s <;> subst t <;> omega

private theorem five_fiber_carry (d l z : Nat)
    (hd : d=5)
    (hp : (d=0 ∧ l=1 ∧ z=1) ∨ (d=5 ∧ l=0 ∧ z=10)) :
    l=0 ∧ z=10 := by
  omega

private theorem middle_growth (b l r z : Nat)
    (hb : 8≤b ∧ b≤9) (hl : l≤1)
    (hexit : (b+l)/10=0) (hr : r=0)
    (hz : z=(b+l)%10+(b+r)%10) :
    16≤z ∧ z≤18 := by
  have hs : b+l<10 := by omega
  have hbsmall : b<10 := by omega
  rw [hr,Nat.add_zero,Nat.mod_eq_of_lt hs,
    Nat.mod_eq_of_lt hbsmall] at hz
  omega

private theorem last_growth (b d l q r z : Nat)
    (hb : 16≤b ∧ b≤18) (hd : d=10) (hl : l≤1)
    (hq : q=(b+l)/10) (hr : r=d/10)
    (hz : z=(d+q)%10+(b+r)%10) :
    8≤z ∧ z≤10 := by
  have hq1 : q=1 := by omega
  have hr1 : r=1 := by
    simpa only [hd] using hr
  rw [hd,hq1,hr1] at hz
  omega

private theorem incompatible_last_bounds (d : Nat)
    (hd : d=2 ∨ d=6) (hlo : 8≤d) : False := by
  omega

/-- This scalar composition receives a single coherent three-column
array. In its only public use below, A,L,H are the actual coefficient,
forward-prefix-carry and reversed-suffix-carry arrays of the same return.
The accepted terminal_fiber theorem is reused at all three even edges. -/
private theorem six_edge_suffix_impossible
    (A L H : Nat → Nat → Nat) (v : Nat)
    (hv : v=2 ∨ v=4 ∨ v=8 ∨ v=10 ∨ v=14 ∨ v=16)
    (ha : A 1 0=v) (hb : A 1 1=v)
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
    (ht6 : 5=L 6 3+(A 6 2+1)%10) : False := by
  have lo12 : L 1 3=(A 1 2+L 1 2)/10 :=
    hlow 1 2 (by decide)
  have lo22 : L 2 3=(A 2 2+L 2 2)/10 :=
    hlow 2 2 (by decide)
  have lo32 : L 3 3=(A 3 2+L 3 2)/10 :=
    hlow 3 2 (by decide)
  have lo42 : L 4 3=(A 4 2+L 4 2)/10 :=
    hlow 4 2 (by decide)
  have lo52 : L 5 3=(A 5 2+L 5 2)/10 :=
    hlow 5 2 (by decide)
  have lo62 : L 6 3=(A 6 2+L 6 2)/10 :=
    hlow 6 2 (by decide)
  have f2 := (terminal_fiber 2 1 (A 2 2) (L 2 2)
    (by decide) (hA 2 2) (hL 2 2) (by simpa only [lo22] using ht2)).2
  have f4 := (terminal_fiber 1 0 (A 4 2) (L 4 2)
    (by decide) (hA 4 2) (hL 4 2) (by simpa only [Nat.add_zero,lo42] using ht4)).2
  have f6 := (terminal_fiber 5 1 (A 6 2) (L 6 2)
    (by decide) (hA 6 2) (hL 6 2) (by simpa only [lo62] using ht6)).2
  change A 2 2=1 ∨ A 2 2=10 at f2
  change A 4 2=1 ∨ A 4 2=10 at f4
  change A 6 2=4 ∨ A 6 2=13 at f6
  have od12 : A 2 2=(A 1 2+L 1 2)%10+
      (A 1 2+H 1 3)%10 :=
    hodd 1 (Or.inl rfl) 2 (by decide)
  have od32 : A 4 2=(A 3 2+L 3 2)%10+
      (A 3 2+H 3 3)%10 :=
    hodd 3 (Or.inr (Or.inl rfl)) 2 (by decide)
  have od52 : A 6 2=(A 5 2+L 5 2)%10+
      (A 5 2+H 5 3)%10 :=
    hodd 5 (Or.inr (Or.inr rfl)) 2 (by decide)
  rw [hh1,Nat.add_zero] at od12
  rw [hh3,Nat.add_zero] at od32
  rw [hh5,Nat.add_zero] at od52
  have lin1 := odd_zero_exit_linear (A 1 2) (L 1 2) (A 2 2)
    (by simpa only [he1] using lo12.symm) od12
  have lin3 := odd_zero_exit_linear (A 3 2) (L 3 2) (A 4 2)
    (by simpa only [he3] using lo32.symm) od32
  have lin5 := odd_zero_exit_linear (A 5 2) (L 5 2) (A 6 2)
    (by simpa only [he5] using lo52.symm) od52
  have pair1 := linear_one_ten_fiber (A 1 2) (L 1 2) (A 2 2)
    (hL 1 2) lin1 f2
  have pair3 := linear_one_ten_fiber (A 3 2) (L 3 2) (A 4 2)
    (hL 3 2) lin3 f4
  have last5 := linear_four_thirteen_fiber (A 5 2) (L 5 2) (A 6 2)
    (hL 5 2) lin5 f6
  have lo10 : L 1 1=(A 1 0+L 1 0)/10 :=
    hlow 1 0 (by decide)
  have lo11 : L 1 2=(A 1 1+L 1 1)/10 :=
    hlow 1 1 (by decide)
  have lo20 : L 2 1=(A 2 0+L 2 0)/10 :=
    hlow 2 0 (by decide)
  have lo21 : L 2 2=(A 2 1+L 2 1)/10 :=
    hlow 2 1 (by decide)
  have hi12 : H 1 2=(A 1 2+H 1 3)/10 :=
    hhigh 1 2 (by decide)
  have hi11 : H 1 1=(A 1 1+H 1 2)/10 :=
    hhigh 1 1 (by decide)
  have hi22 : H 2 2=(A 2 2+H 2 3)/10 :=
    hhigh 2 2 (by decide)
  have hi21 : H 2 1=(A 2 1+H 2 2)/10 :=
    hhigh 2 1 (by decide)
  rw [hh1,Nat.add_zero] at hi12
  rw [hh2] at hi22
  have od10 : A 2 0=(A 1 0+L 1 0)%10+
      (A 1 0+H 1 1)%10 :=
    hodd 1 (Or.inl rfl) 0 (by decide)
  have od11 : A 2 1=(A 1 1+L 1 1)%10+
      (A 1 1+H 1 2)%10 :=
    hodd 1 (Or.inl rfl) 1 (by decide)
  have ev21 : A 3 1=(A 2 1+L 2 1)%10+
      (A 2 0+H 2 1)%10 :=
    heven 2 (Or.inl rfl) 1 (by decide) (by decide)
  have ev22 : A 3 2=(A 2 2+L 2 2)%10+
      (A 2 1+H 2 2)%10 :=
    heven 2 (Or.inl rfl) 2 (by decide) (by decide)
  have last3_cases : A 3 2=0 ∨ A 3 2=5 :=
    pair3.elim (fun hp => Or.inl hp.1) (fun hp => Or.inr hp.1)
  have last3 : A 3 2=5 ∧ 8≤A 3 1 ∧ A 3 1≤9 :=
    reference_first_two_edges v (L 1 0) (L 2 0) (A 1 2) (A 2 2)
      (L 1 1) (L 1 2) (H 1 2) (H 1 1) (A 2 0) (A 2 1)
      (H 2 2) (H 2 1) (L 2 1) (L 2 2) (A 3 1) (A 3 2)
      hv (hL 1 0) (hL 2 0)
      (by simpa only [ha] using lo10)
      (by simpa only [hb] using lo11) pair1 hi12
      (by simpa only [hb] using hi11)
      (by simpa only [ha] using od10)
      (by simpa only [hb] using od11)
      hi22 hi21 lo20 lo21 ev21 ev22 last3_cases
  have carry3 : L 3 2=0 ∧ A 4 2=10 :=
    five_fiber_carry (A 3 2) (L 3 2) (A 4 2) last3.1 pair3
  have lo31 : L 3 2=(A 3 1+L 3 1)/10 :=
    hlow 3 1 (by decide)
  have hi32 : H 3 2=(A 3 2+H 3 3)/10 :=
    hhigh 3 2 (by decide)
  rw [hh3,Nat.add_zero] at hi32
  have hi32zero : H 3 2=0 := by
    simpa only [last3.1] using hi32
  have od31 : A 4 1=(A 3 1+L 3 1)%10+
      (A 3 1+H 3 2)%10 :=
    hodd 3 (Or.inr (Or.inl rfl)) 1 (by decide)
  have next31 : 16≤A 4 1 ∧ A 4 1≤18 :=
    middle_growth (A 3 1) (L 3 1) (H 3 2) (A 4 1)
      last3.2 (hL 3 1)
      (by simpa only [carry3.1] using lo31.symm) hi32zero od31
  have lo41 : L 4 2=(A 4 1+L 4 1)/10 :=
    hlow 4 1 (by decide)
  have hi42 : H 4 2=(A 4 2+H 4 3)/10 :=
    hhigh 4 2 (by decide)
  rw [hh4,Nat.add_zero] at hi42
  have ev42 : A 5 2=(A 4 2+L 4 2)%10+
      (A 4 1+H 4 2)%10 :=
    heven 4 (Or.inr rfl) 2 (by decide) (by decide)
  have near5 : 8≤A 5 2 ∧ A 5 2≤10 :=
    last_growth (A 4 1) (A 4 2) (L 4 1) (L 4 2) (H 4 2) (A 5 2)
      next31 carry3.2 (hL 4 1) lo41 hi42 ev42
  exact incompatible_last_bounds (A 5 2) last5 near5.1

/-- On one SAME complete positive 304*k return, the two phase-one cap
cells immediately before the last cap cell cannot both be a six-clock
reference value, for any rotation. Width at least three only places
these displayed indices inside the cap. It is not a fixed-width theorem.

The original odd terminals 1,3,5 and even terminals 2,4,6 are used with
their actual complete rows, actual prefix/suffix scans and zero crops.
Farther inward windows and existence of a physical return stay open. -/
theorem returning_phase_one_shifted_pair_obstruction
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 3≤(R 0).length) (rotation : Nat) :
    ¬(cell (fullRow k R 1) ((fullRow k R 1).length-3)=sixValue rotation 1 ∧
      cell (fullRow k R 1) ((fullRow k R 1).length-2)=sixValue rotation 1) := by
  let Q := fun u => fullRow k R u
  let j := 5+(R 0).length
  let A := fun u i => cell (Q u) (j+i)
  let L := fun u i => lowAt (Q u) (rightFrameAt u).lowIn (j+i)
  let H := fun u i => highAt (Q u) (rightFrameAt u).highIn (j+i)
  have hedge (u : Nat) : Accept (rightFrameAt u) (Q u) (Q (u+1)) :=
    existingLocalColumnEdge k R hk h u
  have hlen (u : Nat) : (Q u).length=j+3 := by
    have hb := (existingShiftedPorts u).1
    have hr := existingShiftedWidth k R hk h u
    simp only [Q,fullRow,List.length_append,hb,hr,j] <;> omega
  have hcrop (u : Nat) (hu : 1≤u ∧ u≤6) :
      (rightFrameAt u).targetLeft.length=0 := by
    have hc : u=1 ∨ u=2 ∨ u=3 ∨ u=4 ∨ u=5 ∨ u=6 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hA (u i : Nat) : A u i≤18 :=
    existingShiftedCellBound (Q u) (hedge u).1 (j+i)
  have hL (u i : Nat) : L u i≤1 :=
    existingShiftedLowBound (Q u) (hedge u).1 (rightFrameAt u).lowIn
      (j+i) (low_in_le u)
  have hlow (u i : Nat) (hi : i≤2) :
      L u (i+1)=(A u i+L u i)/10 := by
    have hh := existingShiftedLowSucc (Q u) (rightFrameAt u).lowIn (j+i)
      (by rw [hlen]; omega)
    simpa only [A,L,Nat.add_assoc] using hh
  have hhigh (u i : Nat) (hi : i≤2) :
      H u i=(A u i+H u (i+1))/10 := by
    have hh := existingShiftedHighSucc (Q u) (rightFrameAt u).highIn (j+i)
      (by rw [hlen]; omega)
    simpa only [A,H,Nat.add_assoc] using hh
  have hhighEnd (u : Nat) : H u 3=(rightFrameAt u).highIn := by
    change exitCarry ((Q u).drop (j+3)).reverse (rightFrameAt u).highIn=_
    rw [←hlen u,List.drop_length] <;> rfl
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
    reverse_head_at_last (Q u) (j+2) (by rw [hlen])
  have term2 : 2=L 2 3+(A 2 2+1)%10 := by
    have ht := even_edge_last_output 2 (periodicRow (304*k) R 2) (Q 3)
      (by rw [existingShiftedWidth k R hk h 2]; omega) (hedge 2)
      (by rfl) (by rfl) (by change (Q 2).length=(Q 3).length; rw [hlen,hlen])
    change 2=0+exitCarry (Q 2) (rightFrameAt 2).lowIn+
      ((Q 2).reverse.headD 0+1)%10 at ht
    simpa only [Nat.zero_add,←hlowEnd 2,hlast 2] using ht
  have term4 : 1=L 4 3+A 4 2%10 := by
    have ht := even_edge_last_output 4 (periodicRow (304*k) R 4) (Q 5)
      (by rw [existingShiftedWidth k R hk h 4]; omega) (hedge 4)
      (by rfl) (by rfl) (by change (Q 4).length=(Q 5).length; rw [hlen,hlen])
    change 5=4+exitCarry (Q 4) (rightFrameAt 4).lowIn+
      ((Q 4).reverse.headD 0+0)%10 at ht
    simp only [Nat.add_zero,←hlowEnd 4,hlast 4] at ht
    omega
  have term6 : 5=L 6 3+(A 6 2+1)%10 := by
    have ht := even_edge_last_output 6 (periodicRow (304*k) R 6) (Q 7)
      (by rw [existingShiftedWidth k R hk h 6]; omega) (hedge 6)
      (by rfl) (by rfl) (by change (Q 6).length=(Q 7).length; rw [hlen,hlen])
    change 5=0+exitCarry (Q 6) (rightFrameAt 6).lowIn+
      ((Q 6).reverse.headD 0+1)%10 at ht
    simpa only [Nat.zero_add,←hlowEnd 6,hlast 6] using ht
  intro huniform
  have hindex0 : (Q 1).length-3=j := by rw [hlen]; omega
  have hindex1 : (Q 1).length-2=j+1 := by rw [hlen]; omega
  have ha : A 1 0=sixValue rotation 1 := by
    change cell (Q 1) j=sixValue rotation 1
    have hh : cell (Q 1) ((Q 1).length-3)=sixValue rotation 1 := huniform.1
    rw [hindex0] at hh
    exact hh
  have hb : A 1 1=sixValue rotation 1 := by
    change cell (Q 1) (j+1)=sixValue rotation 1
    have hh : cell (Q 1) ((Q 1).length-2)=sixValue rotation 1 := huniform.2
    rw [hindex1] at hh
    exact hh
  exact six_edge_suffix_impossible A L H (sixValue rotation 1)
    (reference_cases rotation) ha hb hA hL hlow hhigh
    (by rw [hhighEnd] <;> rfl) (by rw [hhighEnd] <;> rfl)
    (by rw [hhighEnd] <;> rfl) (by rw [hhighEnd] <;> rfl)
    (by rw [hhighEnd] <;> rfl) hodd heven
    (oddExit 1 (Or.inl rfl)) (oddExit 3 (Or.inr (Or.inl rfl)))
    (oddExit 5 (Or.inr (Or.inr rfl))) term2 term4 term6

#print axioms returning_phase_one_shifted_pair_obstruction
end NeutralNineCap.EightBulkShiftedOuterPairObstruction
