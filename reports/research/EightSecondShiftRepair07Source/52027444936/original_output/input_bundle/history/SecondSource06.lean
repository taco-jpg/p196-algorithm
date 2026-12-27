import P196.NeutralNineCap.EightBulkLocalColumns
import P196.NeutralNineCap.EightBulkEvenTerminalBoundary
import P196.NeutralNineCap.EightBulkWidthTwoScalarObstruction

/-! Actual-column restrictions for the SAME complete positive 304*k return.

The first endpoint uses actual zero-crop edges 1..6: equal phase-one
reference cells at the fourth-last and third-last positions force one
of the necessary suffixes [10,10,6,5] or [14,14,16,0]. Neither suffix
is asserted to occur or to be excluded by that endpoint.

The second endpoint excludes four equal reference cells at phase-one
positions length-6 through length-3. It follows the actual seventh-edge
crop, its complete terminal output, and the subsequent actual edges
through phase11. This is a fixed-position obstruction; it does not
assert propagation to arbitrary interior windows or rebuild the older
small-width exclusion.

SOURCE ONLY: this module and both endpoints have not been compiled.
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

/-- A zero odd exit makes the last coefficient arithmetic linear. -/
private theorem odd_terminal_pair
    (b l d : Nat) (hl : l≤1) (hexit : (b+l)/10=0)
    (hodd : d=(b+l)%10+b%10) (hd : d=1 ∨ d=10) :
    (b=0 ∧ l=1 ∧ d=1) ∨ (b=5 ∧ l=0 ∧ d=10) := by
  have hsum : b+l<10 := by omega
  have hb : b<10 := by omega
  have hlinear : d=b+l+b := by
    simpa only [Nat.mod_eq_of_lt hsum,Nat.mod_eq_of_lt hb] using hodd
  rcases hd with hd | hd <;> omega

private theorem odd_terminal_four_thirteen
    (b l d : Nat) (hl : l≤1) (hexit : (b+l)/10=0)
    (hodd : d=(b+l)%10+b%10) (hd : d=4 ∨ d=13) :
    b=2 ∨ b=6 := by
  have hsum : b+l<10 := by omega
  have hb : b<10 := by omega
  have hlinear : d=b+l+b := by
    simpa only [Nat.mod_eq_of_lt hsum,Nat.mod_eq_of_lt hb] using hodd
  rcases hd with hd | hd <;> omega

/-- The zero-last branch is reduced to one accepted terminal fiber
before solving for the preceding odd-row coefficient. -/
private theorem first_penult_zero_case
    (x s y t z : Nat) (hx : x≤18) (hs : s≤1)
    (hy : y≤18) (ht : t≤1)
    (hl : 1=(x+s)/10) (ho : y=(x+s)%10+x%10)
    (he : z=(1+(y+t)/10)%10+y%10) (hz : z=0 ∨ z=5) :
    (x=12 ∧ s=0 ∧ y=4 ∧ z=5) ∨
    (x=16 ∧ s=1 ∧ y=13 ∧ z=5) := by
  have hq : (y+t)/10≤1 := by omega
  have hm : 1+(y+t)/10<10 := by omega
  rw [Nat.mod_eq_of_lt hm] at he
  have hz5 : z=5 := by omega
  have hterm : 4=(y+t)/10+(y+0)%10 := by omega
  have hf := (terminal_fiber 4 0 y t (by decide) hy ht hterm).2
  change y=4 ∨ y=13 at hf
  have hx9 : 9≤x := by omega
  by_cases heq : x=9
  · subst x
    rcases hf with hf | hf <;> omega
  · have hx10 : 10≤x := by omega
    have hlinear : y+20=x+x+s := by omega
    rcases hf with hf | hf
    · left
      omega
    · right
      omega

/-- The five-last branch has only the three displayed correlated
coefficient/inlet possibilities. -/
private theorem first_penult_five_case
    (x s y t z : Nat) (hx : x≤18) (hs : s≤1)
    (hy : y≤18) (ht : t≤1)
    (hl : 0=(x+s)/10) (ho : y=(x+s)%10+x%10)
    (he : z=(10+(y+t)/10)%10+(y+1)%10) (hz : z=0 ∨ z=5) :
    (x=2 ∧ s=0 ∧ y=4 ∧ z=5) ∨
    (x=4 ∧ s=1 ∧ y=9 ∧ z=0) ∨
    (x=6 ∧ s=1 ∧ y=13 ∧ z=5) := by
  have hsum : x+s<10 := by omega
  have hxsmall : x<10 := by omega
  have hlinear : y=x+s+x := by
    simpa only [Nat.mod_eq_of_lt hsum,Nat.mod_eq_of_lt hxsmall] using ho
  have hq : (y+t)/10≤1 := by omega
  have hm : (10+(y+t)/10)%10=(y+t)/10 := by omega
  rw [hm] at he
  rcases hz with hz | hz
  · have hterm : 0=(y+t)/10+(y+1)%10 := by omega
    have hf := (terminal_fiber 0 1 y t (by decide) hy ht hterm).2
    change y=0 ∨ y=9 at hf
    right
    left
    rcases hf with hf | hf <;> omega
  · have hterm : 5=(y+t)/10+(y+1)%10 := by omega
    have hf := (terminal_fiber 5 1 y t (by decide) hy ht hterm).2
    change y=4 ∨ y=13 at hf
    rcases hf with hf | hf
    · left
      omega
    · right
      right
      omega

/-- Later terminal values use the same accepted scalar fiber, with
only the phase-three penultimate coefficient retained. -/
private theorem late_penult_zero_case
    (x s y t z : Nat) (hx : x≤18) (hs : s≤1)
    (hy : y≤18) (ht : t≤1)
    (hl : 1=(x+s)/10) (ho : y=(x+s)%10+x%10)
    (he : z=(1+(y+t)/10)%10+y%10) (hz : z=2 ∨ z=6) :
    x=10 ∨ x=12 ∨ x=15 ∨ x=17 := by
  have hq : (y+t)/10≤1 := by omega
  have hm : 1+(y+t)/10<10 := by omega
  rw [Nat.mod_eq_of_lt hm] at he
  have hf : y=1 ∨ y=5 ∨ y=10 ∨ y=14 := by
    rcases hz with hz | hz
    · have hterm : 1=(y+t)/10+(y+0)%10 := by omega
      have hf := (terminal_fiber 1 0 y t (by decide) hy ht hterm).2
      change y=1 ∨ y=10 at hf
      rcases hf with hf | hf <;> omega
    · have hterm : 5=(y+t)/10+(y+0)%10 := by omega
      have hf := (terminal_fiber 5 0 y t (by decide) hy ht hterm).2
      change y=5 ∨ y=14 at hf
      rcases hf with hf | hf <;> omega
  have hx9 : 9≤x := by omega
  by_cases heq : x=9
  · subst x
    rcases hf with hf | hf | hf | hf <;> omega
  · have hx10 : 10≤x := by omega
    have hlinear : y+20=x+x+s := by omega
    rcases hf with hf | hf | hf | hf <;> omega

private theorem late_penult_five_case
    (x s y t z : Nat) (hx : x≤18) (hs : s≤1)
    (hy : y≤18) (ht : t≤1)
    (hl : 0=(x+s)/10) (ho : y=(x+s)%10+x%10)
    (he : z=(10+(y+t)/10)%10+(y+1)%10) (hz : z=2 ∨ z=6) :
    x=0 ∨ x=2 ∨ x=5 ∨ x=7 := by
  have hsum : x+s<10 := by omega
  have hxsmall : x<10 := by omega
  have hlinear : y=x+s+x := by
    simpa only [Nat.mod_eq_of_lt hsum,Nat.mod_eq_of_lt hxsmall] using ho
  have hq : (y+t)/10≤1 := by omega
  have hm : (10+(y+t)/10)%10=(y+t)/10 := by omega
  rw [hm] at he
  have hf : y=1 ∨ y=5 ∨ y=10 ∨ y=14 := by
    rcases hz with hz | hz
    · have hterm : 2=(y+t)/10+(y+1)%10 := by omega
      have hf := (terminal_fiber 2 1 y t (by decide) hy ht hterm).2
      change y=1 ∨ y=10 at hf
      rcases hf with hf | hf <;> omega
    · have hterm : 6=(y+t)/10+(y+1)%10 := by omega
      have hf := (terminal_fiber 6 1 y t (by decide) hy ht hterm).2
      change y=5 ∨ y=14 at hf
      rcases hf with hf | hf <;> omega
  rcases hf with hf | hf | hf | hf <;> omega

/-- The final filter is finite substitution after the two separate
terminal projections. It has no arithmetic search over array facts. -/
private theorem reference_column_filter
    (v x b s y c d u e z : Nat)
    (hv : v=2 ∨ v=4 ∨ v=8 ∨ v=10 ∨ v=14 ∨ v=16)
    (he : e≤1) (hs : s=(v+v/10)/10)
    (hu : u=(v+v/10)%10+(v+x/10)%10)
    (hz : z=(y+(u+e)/10)%10+(u+(y+(d+1)/10)/10)%10)
    (hfirst :
      (x=12 ∧ b=0 ∧ s=0 ∧ y=4 ∧ c=5 ∧ d=1) ∨
      (x=16 ∧ b=0 ∧ s=1 ∧ y=13 ∧ c=5 ∧ d=1) ∨
      (x=2 ∧ b=5 ∧ s=0 ∧ y=4 ∧ c=5 ∧ d=10) ∨
      (x=4 ∧ b=5 ∧ s=1 ∧ y=9 ∧ c=0 ∧ d=10) ∨
      (x=6 ∧ b=5 ∧ s=1 ∧ y=13 ∧ c=5 ∧ d=10))
    (hlate :
      (c=0 ∧ (z=10 ∨ z=12 ∨ z=15 ∨ z=17)) ∨
      (c=5 ∧ (z=0 ∨ z=2 ∨ z=5 ∨ z=7))) :
    (v=10 ∧ x=6 ∧ b=5) ∨ (v=14 ∧ x=16 ∧ b=0) := by
  have hecases : e=0 ∨ e=1 := by omega
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hfirst with
      ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ <;>
    rcases hecases with rfl | rfl <;>
    simp_all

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
  have lo12 : L 1 3=(A 1 2+L 1 2)/10 := hlow 1 2 (by decide)
  have lo22 : L 2 3=(A 2 2+L 2 2)/10 := hlow 2 2 (by decide)
  have lo32 : L 3 3=(A 3 2+L 3 2)/10 := hlow 3 2 (by decide)
  have lo42 : L 4 3=(A 4 2+L 4 2)/10 := hlow 4 2 (by decide)
  have lo52 : L 5 3=(A 5 2+L 5 2)/10 := hlow 5 2 (by decide)
  have lo62 : L 6 3=(A 6 2+L 6 2)/10 := hlow 6 2 (by decide)
  have f2 := (terminal_fiber 2 1 (A 2 2) (L 2 2)
    (by decide) (hA 2 2) (hL 2 2) (by simpa only [lo22] using ht2)).2
  have f4 := (terminal_fiber 1 0 (A 4 2) (L 4 2)
    (by decide) (hA 4 2) (hL 4 2)
    (by simpa only [Nat.add_zero,lo42] using ht4)).2
  have f6 := (terminal_fiber 5 1 (A 6 2) (L 6 2)
    (by decide) (hA 6 2) (hL 6 2) (by simpa only [lo62] using ht6)).2
  change A 2 2=1 ∨ A 2 2=10 at f2
  change A 4 2=1 ∨ A 4 2=10 at f4
  change A 6 2=4 ∨ A 6 2=13 at f6
  have od12 : A 2 2=(A 1 2+L 1 2)%10+A 1 2%10 := by
    simpa only [hh1,Nat.add_zero] using
      hodd 1 (Or.inl rfl) 2 (by decide)
  have od32 : A 4 2=(A 3 2+L 3 2)%10+A 3 2%10 := by
    simpa only [hh3,Nat.add_zero] using
      hodd 3 (Or.inr (Or.inl rfl)) 2 (by decide)
  have od52 : A 6 2=(A 5 2+L 5 2)%10+A 5 2%10 := by
    simpa only [hh5,Nat.add_zero] using
      hodd 5 (Or.inr (Or.inr rfl)) 2 (by decide)
  have pair1 := odd_terminal_pair (A 1 2) (L 1 2) (A 2 2)
    (hL 1 2) (lo12.symm.trans he1) od12 f2
  have pair3 := odd_terminal_pair (A 3 2) (L 3 2) (A 4 2)
    (hL 3 2) (lo32.symm.trans he3) od32 f4
  have last5 := odd_terminal_four_thirteen (A 5 2) (L 5 2) (A 6 2)
    (hL 5 2) (lo52.symm.trans he5) od52 f6
  have last3 : A 3 2=0 ∨ A 3 2=5 := by
    rcases pair3 with hp | hp
    · exact Or.inl hp.1
    · exact Or.inr hp.1
  have lo11 : L 1 2=(A 1 1+L 1 1)/10 := hlow 1 1 (by decide)
  have lo21 : L 2 2=(A 2 1+L 2 1)/10 := hlow 2 1 (by decide)
  have hi12 : H 1 2=A 1 2/10 := by
    simpa only [hh1,Nat.add_zero] using hhigh 1 2 (by decide)
  have hi22 : H 2 2=(A 2 2+1)/10 := by
    simpa only [hh2] using hhigh 2 2 (by decide)
  have hi12zero : H 1 2=0 := by
    rcases pair1 with hp | hp <;> simpa [hp.1] using hi12
  have od11 : A 2 1=(A 1 1+L 1 1)%10+A 1 1%10 := by
    simpa only [hi12zero,Nat.add_zero] using
      hodd 1 (Or.inl rfl) 1 (by decide)
  have ev22 : A 3 2=(A 2 2+L 2 2)%10+(A 2 1+H 2 2)%10 :=
    heven 2 (Or.inl rfl) 2 (by decide) (by decide)
  have penult1 :
      (A 1 1=12 ∧ A 1 2=0 ∧ L 1 1=0 ∧ A 2 1=4 ∧ A 3 2=5 ∧ A 2 2=1) ∨
      (A 1 1=16 ∧ A 1 2=0 ∧ L 1 1=1 ∧ A 2 1=13 ∧ A 3 2=5 ∧ A 2 2=1) ∨
      (A 1 1=2 ∧ A 1 2=5 ∧ L 1 1=0 ∧ A 2 1=4 ∧ A 3 2=5 ∧ A 2 2=10) ∨
      (A 1 1=4 ∧ A 1 2=5 ∧ L 1 1=1 ∧ A 2 1=9 ∧ A 3 2=0 ∧ A 2 2=10) ∨
      (A 1 1=6 ∧ A 1 2=5 ∧ L 1 1=1 ∧ A 2 1=13 ∧ A 3 2=5 ∧ A 2 2=10) := by
    rcases pair1 with ⟨hb,hl,hd⟩ | ⟨hb,hl,hd⟩
    · have hcarry : 1=(A 1 1+L 1 1)/10 := by
        simpa only [hl] using lo11
      have hevenLast :
          A 3 2=(1+(A 2 1+L 2 1)/10)%10+A 2 1%10 := by
        simpa [lo21,hi22,hd] using ev22
      have hp := first_penult_zero_case
        (A 1 1) (L 1 1) (A 2 1) (L 2 1) (A 3 2)
        (hA 1 1) (hL 1 1) (hA 2 1) (hL 2 1)
        hcarry od11 hevenLast last3
      rcases hp with ⟨hx,hs,hy,hz⟩ | ⟨hx,hs,hy,hz⟩
      · exact Or.inl ⟨hx,hb,hs,hy,hz,hd⟩
      · exact Or.inr (Or.inl ⟨hx,hb,hs,hy,hz,hd⟩)
    · have hcarry : 0=(A 1 1+L 1 1)/10 := by
        simpa only [hl] using lo11
      have hevenLast :
          A 3 2=(10+(A 2 1+L 2 1)/10)%10+(A 2 1+1)%10 := by
        simpa [lo21,hi22,hd] using ev22
      have hp := first_penult_five_case
        (A 1 1) (L 1 1) (A 2 1) (L 2 1) (A 3 2)
        (hA 1 1) (hL 1 1) (hA 2 1) (hL 2 1)
        hcarry od11 hevenLast last3
      rcases hp with ⟨hx,hs,hy,hz⟩ | ⟨hx,hs,hy,hz⟩ | ⟨hx,hs,hy,hz⟩
      · exact Or.inr (Or.inr (Or.inl ⟨hx,hb,hs,hy,hz,hd⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hx,hb,hs,hy,hz,hd⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hx,hb,hs,hy,hz,hd⟩)))
  have lo31 : L 3 2=(A 3 1+L 3 1)/10 := hlow 3 1 (by decide)
  have lo41 : L 4 2=(A 4 1+L 4 1)/10 := hlow 4 1 (by decide)
  have hi32 : H 3 2=A 3 2/10 := by
    simpa only [hh3,Nat.add_zero] using hhigh 3 2 (by decide)
  have hi42 : H 4 2=A 4 2/10 := by
    simpa only [hh4,Nat.add_zero] using hhigh 4 2 (by decide)
  have hi32zero : H 3 2=0 := by
    rcases pair3 with hp | hp <;> simpa [hp.1] using hi32
  have od31 : A 4 1=(A 3 1+L 3 1)%10+A 3 1%10 := by
    simpa only [hi32zero,Nat.add_zero] using
      hodd 3 (Or.inr (Or.inl rfl)) 1 (by decide)
  have ev42 : A 5 2=(A 4 2+L 4 2)%10+(A 4 1+H 4 2)%10 :=
    heven 4 (Or.inr rfl) 2 (by decide) (by decide)
  have penult3 :
      (A 3 2=0 ∧ (A 3 1=10 ∨ A 3 1=12 ∨ A 3 1=15 ∨ A 3 1=17)) ∨
      (A 3 2=5 ∧ (A 3 1=0 ∨ A 3 1=2 ∨ A 3 1=5 ∨ A 3 1=7)) := by
    rcases pair3 with ⟨hb,hl,hd⟩ | ⟨hb,hl,hd⟩
    · have hcarry : 1=(A 3 1+L 3 1)/10 := by
        simpa only [hl] using lo31
      have hevenLast :
          A 5 2=(1+(A 4 1+L 4 1)/10)%10+A 4 1%10 := by
        simpa [lo41,hi42,hd] using ev42
      exact Or.inl ⟨hb,late_penult_zero_case
        (A 3 1) (L 3 1) (A 4 1) (L 4 1) (A 5 2)
        (hA 3 1) (hL 3 1) (hA 4 1) (hL 4 1)
        hcarry od31 hevenLast last5⟩
    · have hcarry : 0=(A 3 1+L 3 1)/10 := by
        simpa only [hl] using lo31
      have hevenLast :
          A 5 2=(10+(A 4 1+L 4 1)/10)%10+(A 4 1+1)%10 := by
        simpa [lo41,hi42,hd] using ev42
      exact Or.inr ⟨hb,late_penult_five_case
        (A 3 1) (L 3 1) (A 4 1) (L 4 1) (A 5 2)
        (hA 3 1) (hL 3 1) (hA 4 1) (hL 4 1)
        hcarry od31 hevenLast last5⟩
  have lo10 : L 1 1=(A 1 0+L 1 0)/10 := hlow 1 0 (by decide)
  have lo20 : L 2 1=(A 2 0+L 2 0)/10 := hlow 2 0 (by decide)
  have hi11 : H 1 1=A 1 1/10 := by
    simpa only [hi12zero,Nat.add_zero] using hhigh 1 1 (by decide)
  have hi21 : H 2 1=(A 2 1+H 2 2)/10 := hhigh 2 1 (by decide)
  have od10 : A 2 0=(A 1 0+L 1 0)%10+(A 1 0+H 1 1)%10 :=
    hodd 1 (Or.inl rfl) 0 (by decide)
  have ev21 : A 3 1=(A 2 1+L 2 1)%10+(A 2 0+H 2 1)%10 :=
    heven 2 (Or.inl rfl) 1 (by decide) (by decide)
  have hcarry : L 1 1=(v+v/10)/10 := by
    simpa only [ha,hinlet] using lo10
  have hnext : A 2 0=(v+v/10)%10+(v+A 1 1/10)%10 := by
    simpa only [ha,hinlet,hi11] using od10
  have hthird : A 3 1=
      (A 2 1+(A 2 0+L 2 0)/10)%10+
      (A 2 0+(A 2 1+(A 2 2+1)/10)/10)%10 := by
    simpa only [lo20,hi21,hi22] using ev21
  exact reference_column_filter v (A 1 1) (A 1 2) (L 1 1)
    (A 2 1) (A 3 2) (A 2 2) (A 2 0) (L 2 0) (A 3 1)
    hv (hL 2 0) hcarry hnext hthird penult1 penult3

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
    reverse_head_at_last (Q u) (j+2) (by rw [hlen] <;> omega)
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

macro "existingSecondShiftZipGet" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.zip_get))
macro "existingSecondShiftMiddleGet" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.middle_get))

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
  have hz := existingSecondShiftZipGet (digits Q li++[a])
    ((digits Q.reverse hi).reverse++[b]) Q.length ha hb
  have hl : (digits Q li++[a]).getD Q.length 0=a := by
    have hh := existingSecondShiftAppendGet (digits Q li) [a] 0
    simpa only [digits_length,Nat.add_zero] using hh
  have hr : ((digits Q.reverse hi).reverse++[b]).getD Q.length 0=b := by
    have hh := existingSecondShiftAppendGet (digits Q.reverse hi).reverse [b] 0
    simpa only [digits_length,List.length_reverse,Nat.add_zero] using hh
  change (List.zipWith Nat.add (digits Q li++[a])
    ((digits Q.reverse hi).reverse++[b])).getD Q.length 0=a+b
  rw [hz,hl,hr]

/-- The two exceptional suffixes cannot support the indicated longer
reference block. The seventh step is sheared by its actual crop; its
last target value is supplied separately by the complete window. -/
/-! The eleven-edge argument below is split into Nat-only row lemmas.
Each arithmetic case uses only one row's explicit equations and bounds.
The original physical adapter, public endpoints, and resource options are
unchanged. This source-only refactoring makes no measured memory claim. -/

private theorem repair05_ten_seed_row_two
    (a_1_1 a_1_2 a_1_3 a_1_4 a_1_5 a_2_1 a_2_2 : Nat)
    (a_2_3 a_2_4 a_2_5 l_1_1 l_1_2 l_1_3 l_1_4 : Nat)
    (l_1_5 h_1_2 h_1_3 h_1_4 h_1_5 h_1_6 : Nat)
    (h_a11 : a_1_1=10)
    (h_a12 : a_1_2=10)
    (h_a13 : a_1_3=10)
    (h_a14 : a_1_4=6)
    (h_a15 : a_1_5=5)
    (h_bit1_1 : l_1_1≤1)
    (h_out1 : h_1_6=0)
    (h_lo1_1 : l_1_2=(a_1_1+l_1_1)/10)
    (h_lo1_2 : l_1_3=(a_1_2+l_1_2)/10)
    (h_lo1_3 : l_1_4=(a_1_3+l_1_3)/10)
    (h_lo1_4 : l_1_5=(a_1_4+l_1_4)/10)
    (h_hi1_5 : h_1_5=(a_1_5+h_1_6)/10)
    (h_hi1_4 : h_1_4=(a_1_4+h_1_5)/10)
    (h_hi1_3 : h_1_3=(a_1_3+h_1_4)/10)
    (h_hi1_2 : h_1_2=(a_1_2+h_1_3)/10)
    (h_od1_1 : a_2_1=(a_1_1+l_1_1)%10+ (a_1_1+h_1_2)%10)
    (h_od1_2 : a_2_2=(a_1_2+l_1_2)%10+ (a_1_2+h_1_3)%10)
    (h_od1_3 : a_2_3=(a_1_3+l_1_3)%10+ (a_1_3+h_1_4)%10)
    (h_od1_4 : a_2_4=(a_1_4+l_1_4)%10+ (a_1_4+h_1_5)%10)
    (h_od1_5 : a_2_5=(a_1_5+l_1_5)%10+ (a_1_5+h_1_6)%10)
    : (a_2_1=1 ∨ a_2_1=2) ∧ a_2_2=2 ∧ a_2_3=1 ∧ a_2_4=13 ∧ a_2_5=10 := by
  have cases0 : l_1_1 = 0 ∨ l_1_1 = 1 := by
    clear h_a11 h_a12 h_a13 h_a14 h_a15 h_out1 h_lo1_1 h_lo1_2 h_lo1_3 h_lo1_4 h_hi1_5 h_hi1_4 h_hi1_3 h_hi1_2 h_od1_1 h_od1_2 h_od1_3 h_od1_4 h_od1_5
    omega
  rcases cases0 with case0 | case0 <;>
    simp_all <;> omega

private theorem repair05_ten_seed_row_three
    (a_2_1 a_2_2 a_2_3 a_2_4 a_2_5 a_3_2 a_3_3 : Nat)
    (a_3_4 a_3_5 l_2_1 l_2_2 l_2_3 l_2_4 l_2_5 : Nat)
    (h_2_2 h_2_3 h_2_4 h_2_5 h_2_6 : Nat)
    (h_row2_1 : a_2_1=1 ∨ a_2_1=2)
    (h_row2_2 : a_2_2=2)
    (h_row2_3 : a_2_3=1)
    (h_row2_4 : a_2_4=13)
    (h_row2_5 : a_2_5=10)
    (h_bit2_1 : l_2_1≤1)
    (h_out2 : h_2_6=1)
    (h_lo2_1 : l_2_2=(a_2_1+l_2_1)/10)
    (h_lo2_2 : l_2_3=(a_2_2+l_2_2)/10)
    (h_lo2_3 : l_2_4=(a_2_3+l_2_3)/10)
    (h_lo2_4 : l_2_5=(a_2_4+l_2_4)/10)
    (h_hi2_5 : h_2_5=(a_2_5+h_2_6)/10)
    (h_hi2_4 : h_2_4=(a_2_4+h_2_5)/10)
    (h_hi2_3 : h_2_3=(a_2_3+h_2_4)/10)
    (h_hi2_2 : h_2_2=(a_2_2+h_2_3)/10)
    (h_ev2_2 : a_3_2=(a_2_2+l_2_2)%10+ (a_2_1+h_2_2)%10)
    (h_ev2_3 : a_3_3=(a_2_3+l_2_3)%10+ (a_2_2+h_2_3)%10)
    (h_ev2_4 : a_3_4=(a_2_4+l_2_4)%10+ (a_2_3+h_2_4)%10)
    (h_ev2_5 : a_3_5=(a_2_5+l_2_5)%10+ (a_2_4+h_2_5)%10)
    : (a_3_2=3 ∨ a_3_2=4) ∧ a_3_3=3 ∧ a_3_4=5 ∧ a_3_5=5 := by
  have cases0 : a_2_1 = 1 ∨ a_2_1 = 2 := by
    clear h_row2_2 h_row2_3 h_row2_4 h_row2_5 h_bit2_1 h_out2 h_lo2_1 h_lo2_2 h_lo2_3 h_lo2_4 h_hi2_5 h_hi2_4 h_hi2_3 h_hi2_2 h_ev2_2 h_ev2_3 h_ev2_4 h_ev2_5
    omega
  have cases1 : l_2_1 = 0 ∨ l_2_1 = 1 := by
    clear h_row2_1 h_row2_2 h_row2_3 h_row2_4 h_row2_5 h_out2 h_lo2_1 h_lo2_2 h_lo2_3 h_lo2_4 h_hi2_5 h_hi2_4 h_hi2_3 h_hi2_2 h_ev2_2 h_ev2_3 h_ev2_4 h_ev2_5 cases0
    omega
  rcases cases0 with case0 | case0 <;>
    rcases cases1 with case1 | case1 <;>
    simp_all <;> omega

private theorem repair05_ten_seed_row_four
    (a_3_2 a_3_3 a_3_4 a_3_5 a_4_2 a_4_3 a_4_4 : Nat)
    (a_4_5 l_3_2 l_3_3 l_3_4 l_3_5 h_3_3 h_3_4 : Nat)
    (h_3_5 h_3_6 : Nat)
    (h_row3_1 : a_3_2=3 ∨ a_3_2=4)
    (h_row3_2 : a_3_3=3)
    (h_row3_3 : a_3_4=5)
    (h_row3_4 : a_3_5=5)
    (h_bit3_2 : l_3_2≤1)
    (h_out3 : h_3_6=0)
    (h_lo3_2 : l_3_3=(a_3_2+l_3_2)/10)
    (h_lo3_3 : l_3_4=(a_3_3+l_3_3)/10)
    (h_lo3_4 : l_3_5=(a_3_4+l_3_4)/10)
    (h_hi3_5 : h_3_5=(a_3_5+h_3_6)/10)
    (h_hi3_4 : h_3_4=(a_3_4+h_3_5)/10)
    (h_hi3_3 : h_3_3=(a_3_3+h_3_4)/10)
    (h_od3_2 : a_4_2=(a_3_2+l_3_2)%10+ (a_3_2+h_3_3)%10)
    (h_od3_3 : a_4_3=(a_3_3+l_3_3)%10+ (a_3_3+h_3_4)%10)
    (h_od3_4 : a_4_4=(a_3_4+l_3_4)%10+ (a_3_4+h_3_5)%10)
    (h_od3_5 : a_4_5=(a_3_5+l_3_5)%10+ (a_3_5+h_3_6)%10)
    : 6≤a_4_2 ∧ a_4_2≤9 ∧ a_4_3=6 ∧ a_4_4=10 ∧ a_4_5=10 := by
  have cases0 : a_3_2 = 3 ∨ a_3_2 = 4 := by
    clear h_row3_2 h_row3_3 h_row3_4 h_bit3_2 h_out3 h_lo3_2 h_lo3_3 h_lo3_4 h_hi3_5 h_hi3_4 h_hi3_3 h_od3_2 h_od3_3 h_od3_4 h_od3_5
    omega
  have cases1 : l_3_2 = 0 ∨ l_3_2 = 1 := by
    clear h_row3_1 h_row3_2 h_row3_3 h_row3_4 h_out3 h_lo3_2 h_lo3_3 h_lo3_4 h_hi3_5 h_hi3_4 h_hi3_3 h_od3_2 h_od3_3 h_od3_4 h_od3_5 cases0
    omega
  rcases cases0 with case0 | case0 <;>
    rcases cases1 with case1 | case1 <;>
    simp_all <;> omega

private theorem repair05_ten_seed_row_five
    (a_4_2 a_4_3 a_4_4 a_4_5 a_5_3 a_5_4 a_5_5 : Nat)
    (l_4_2 l_4_3 l_4_4 l_4_5 h_4_3 h_4_4 h_4_5 : Nat)
    (h_4_6 : Nat)
    (h_row4_1 : 6≤a_4_2)
    (h_row4_2 : a_4_2≤9)
    (h_row4_3 : a_4_3=6)
    (h_row4_4 : a_4_4=10)
    (h_row4_5 : a_4_5=10)
    (h_bit4_2 : l_4_2≤1)
    (h_out4 : h_4_6=0)
    (h_lo4_2 : l_4_3=(a_4_2+l_4_2)/10)
    (h_lo4_3 : l_4_4=(a_4_3+l_4_3)/10)
    (h_lo4_4 : l_4_5=(a_4_4+l_4_4)/10)
    (h_hi4_5 : h_4_5=(a_4_5+h_4_6)/10)
    (h_hi4_4 : h_4_4=(a_4_4+h_4_5)/10)
    (h_hi4_3 : h_4_3=(a_4_3+h_4_4)/10)
    (h_ev4_3 : a_5_3=(a_4_3+l_4_3)%10+ (a_4_2+h_4_3)%10)
    (h_ev4_4 : a_5_4=(a_4_4+l_4_4)%10+ (a_4_3+h_4_4)%10)
    (h_ev4_5 : a_5_5=(a_4_5+l_4_5)%10+ (a_4_4+h_4_5)%10)
    : 12≤a_5_3 ∧ a_5_3≤16 ∧ a_5_4=7 ∧ a_5_5=2 := by
  have cases0 : a_4_2 = 6 ∨ a_4_2 = 7 ∨ a_4_2 = 8 ∨ a_4_2 = 9 := by
    clear h_row4_3 h_row4_4 h_row4_5 h_bit4_2 h_out4 h_lo4_2 h_lo4_3 h_lo4_4 h_hi4_5 h_hi4_4 h_hi4_3 h_ev4_3 h_ev4_4 h_ev4_5
    omega
  have cases1 : l_4_2 = 0 ∨ l_4_2 = 1 := by
    clear h_row4_1 h_row4_2 h_row4_3 h_row4_4 h_row4_5 h_out4 h_lo4_2 h_lo4_3 h_lo4_4 h_hi4_5 h_hi4_4 h_hi4_3 h_ev4_3 h_ev4_4 h_ev4_5 cases0
    omega
  rcases cases0 with case0 | case0 | case0 | case0 <;>
    rcases cases1 with case1 | case1 <;>
    simp_all <;> omega

private theorem repair05_ten_seed_row_six
    (a_5_3 a_5_4 a_5_5 a_6_4 a_6_5 l_5_3 l_5_4 : Nat)
    (l_5_5 h_5_4 h_5_5 h_5_6 : Nat)
    (h_row5_1 : 12≤a_5_3)
    (h_row5_2 : a_5_3≤16)
    (h_row5_3 : a_5_4=7)
    (h_row5_4 : a_5_5=2)
    (h_bit5_3 : l_5_3≤1)
    (h_out5 : h_5_6=0)
    (h_lo5_3 : l_5_4=(a_5_3+l_5_3)/10)
    (h_lo5_4 : l_5_5=(a_5_4+l_5_4)/10)
    (h_hi5_5 : h_5_5=(a_5_5+h_5_6)/10)
    (h_hi5_4 : h_5_4=(a_5_4+h_5_5)/10)
    (h_od5_4 : a_6_4=(a_5_4+l_5_4)%10+ (a_5_4+h_5_5)%10)
    (h_od5_5 : a_6_5=(a_5_5+l_5_5)%10+ (a_5_5+h_5_6)%10)
    : a_6_4=15 ∧ a_6_5=4 := by
  have cases0 : a_5_3 = 12 ∨ a_5_3 = 13 ∨ a_5_3 = 14 ∨ a_5_3 = 15 ∨ a_5_3 = 16 := by
    clear h_row5_3 h_row5_4 h_bit5_3 h_out5 h_lo5_3 h_lo5_4 h_hi5_5 h_hi5_4 h_od5_4 h_od5_5
    omega
  have cases1 : l_5_3 = 0 ∨ l_5_3 = 1 := by
    clear h_row5_1 h_row5_2 h_row5_3 h_row5_4 h_out5 h_lo5_3 h_lo5_4 h_hi5_5 h_hi5_4 h_od5_4 h_od5_5 cases0
    omega
  rcases cases0 with case0 | case0 | case0 | case0 | case0 <;>
    rcases cases1 with case1 | case1 <;>
    simp_all <;> omega

private theorem repair05_ten_seed_row_seven
    (a_6_4 a_6_5 a_7_5 l_6_4 l_6_5 h_6_5 h_6_6 : Nat)
    (h_row6_1 : a_6_4=15)
    (h_row6_2 : a_6_5=4)
    (h_bit6_4 : l_6_4≤1)
    (h_out6 : h_6_6=1)
    (h_lo6_4 : l_6_5=(a_6_4+l_6_4)/10)
    (h_hi6_5 : h_6_5=(a_6_5+h_6_6)/10)
    (h_ev6_5 : a_7_5=(a_6_5+l_6_5)%10+ (a_6_4+h_6_5)%10)
    : a_7_5=10 := by
  have cases0 : l_6_4 = 0 ∨ l_6_4 = 1 := by
    clear h_row6_1 h_row6_2 h_out6 h_lo6_4 h_hi6_5 h_ev6_5
    omega
  rcases cases0 with case0 | case0 <;>
    simp_all <;> omega

private theorem repair05_fourteen_seed_row_two
    (a_1_0 a_1_1 a_1_2 a_1_3 a_1_4 a_1_5 a_2_0 : Nat)
    (a_2_1 a_2_2 a_2_3 a_2_4 a_2_5 l_1_0 l_1_1 : Nat)
    (l_1_2 l_1_3 l_1_4 l_1_5 h_1_1 h_1_2 h_1_3 : Nat)
    (h_1_4 h_1_5 h_1_6 : Nat)
    (h_a10 : a_1_0=14)
    (h_a11 : a_1_1=14)
    (h_a12 : a_1_2=14)
    (h_a13 : a_1_3=14)
    (h_a14 : a_1_4=16)
    (h_a15 : a_1_5=0)
    (h_bit1_0 : l_1_0≤1)
    (h_out1 : h_1_6=0)
    (h_lo1_0 : l_1_1=(a_1_0+l_1_0)/10)
    (h_lo1_1 : l_1_2=(a_1_1+l_1_1)/10)
    (h_lo1_2 : l_1_3=(a_1_2+l_1_2)/10)
    (h_lo1_3 : l_1_4=(a_1_3+l_1_3)/10)
    (h_lo1_4 : l_1_5=(a_1_4+l_1_4)/10)
    (h_hi1_5 : h_1_5=(a_1_5+h_1_6)/10)
    (h_hi1_4 : h_1_4=(a_1_4+h_1_5)/10)
    (h_hi1_3 : h_1_3=(a_1_3+h_1_4)/10)
    (h_hi1_2 : h_1_2=(a_1_2+h_1_3)/10)
    (h_hi1_1 : h_1_1=(a_1_1+h_1_2)/10)
    (h_od1_0 : a_2_0=(a_1_0+l_1_0)%10+ (a_1_0+h_1_1)%10)
    (h_od1_1 : a_2_1=(a_1_1+l_1_1)%10+ (a_1_1+h_1_2)%10)
    (h_od1_2 : a_2_2=(a_1_2+l_1_2)%10+ (a_1_2+h_1_3)%10)
    (h_od1_3 : a_2_3=(a_1_3+l_1_3)%10+ (a_1_3+h_1_4)%10)
    (h_od1_4 : a_2_4=(a_1_4+l_1_4)%10+ (a_1_4+h_1_5)%10)
    (h_od1_5 : a_2_5=(a_1_5+l_1_5)%10+ (a_1_5+h_1_6)%10)
    : (a_2_0=9 ∨ a_2_0=10) ∧ a_2_1=10 ∧ a_2_2=10 ∧ a_2_3=10 ∧ a_2_4=13 ∧ a_2_5=1 := by
  have cases0 : l_1_0 = 0 ∨ l_1_0 = 1 := by
    clear h_a10 h_a11 h_a12 h_a13 h_a14 h_a15 h_out1 h_lo1_0 h_lo1_1 h_lo1_2 h_lo1_3 h_lo1_4 h_hi1_5 h_hi1_4 h_hi1_3 h_hi1_2 h_hi1_1 h_od1_0 h_od1_1 h_od1_2 h_od1_3 h_od1_4 h_od1_5
    omega
  rcases cases0 with case0 | case0 <;>
    simp_all <;> omega

private theorem repair05_fourteen_seed_row_three
    (a_2_0 a_2_1 a_2_2 a_2_3 a_2_4 a_2_5 a_3_1 : Nat)
    (a_3_2 a_3_3 a_3_4 a_3_5 l_2_0 l_2_1 l_2_2 : Nat)
    (l_2_3 l_2_4 l_2_5 h_2_1 h_2_2 h_2_3 h_2_4 : Nat)
    (h_2_5 h_2_6 : Nat)
    (h_row2_1 : a_2_0=9 ∨ a_2_0=10)
    (h_row2_2 : a_2_1=10)
    (h_row2_3 : a_2_2=10)
    (h_row2_4 : a_2_3=10)
    (h_row2_5 : a_2_4=13)
    (h_row2_6 : a_2_5=1)
    (h_bit2_0 : l_2_0≤1)
    (h_out2 : h_2_6=1)
    (h_lo2_0 : l_2_1=(a_2_0+l_2_0)/10)
    (h_lo2_1 : l_2_2=(a_2_1+l_2_1)/10)
    (h_lo2_2 : l_2_3=(a_2_2+l_2_2)/10)
    (h_lo2_3 : l_2_4=(a_2_3+l_2_3)/10)
    (h_lo2_4 : l_2_5=(a_2_4+l_2_4)/10)
    (h_hi2_5 : h_2_5=(a_2_5+h_2_6)/10)
    (h_hi2_4 : h_2_4=(a_2_4+h_2_5)/10)
    (h_hi2_3 : h_2_3=(a_2_3+h_2_4)/10)
    (h_hi2_2 : h_2_2=(a_2_2+h_2_3)/10)
    (h_hi2_1 : h_2_1=(a_2_1+h_2_2)/10)
    (h_ev2_1 : a_3_1=(a_2_1+l_2_1)%10+ (a_2_0+h_2_1)%10)
    (h_ev2_2 : a_3_2=(a_2_2+l_2_2)%10+ (a_2_1+h_2_2)%10)
    (h_ev2_3 : a_3_3=(a_2_3+l_2_3)%10+ (a_2_2+h_2_3)%10)
    (h_ev2_4 : a_3_4=(a_2_4+l_2_4)%10+ (a_2_3+h_2_4)%10)
    (h_ev2_5 : a_3_5=(a_2_5+l_2_5)%10+ (a_2_4+h_2_5)%10)
    : a_3_1≤2 ∧ a_3_2=2 ∧ a_3_3=2 ∧ a_3_4=5 ∧ a_3_5=5 := by
  have cases0 : a_2_0 = 9 ∨ a_2_0 = 10 := by
    clear h_row2_2 h_row2_3 h_row2_4 h_row2_5 h_row2_6 h_bit2_0 h_out2 h_lo2_0 h_lo2_1 h_lo2_2 h_lo2_3 h_lo2_4 h_hi2_5 h_hi2_4 h_hi2_3 h_hi2_2 h_hi2_1 h_ev2_1 h_ev2_2 h_ev2_3 h_ev2_4 h_ev2_5
    omega
  have cases1 : l_2_0 = 0 ∨ l_2_0 = 1 := by
    clear h_row2_1 h_row2_2 h_row2_3 h_row2_4 h_row2_5 h_row2_6 h_out2 h_lo2_0 h_lo2_1 h_lo2_2 h_lo2_3 h_lo2_4 h_hi2_5 h_hi2_4 h_hi2_3 h_hi2_2 h_hi2_1 h_ev2_1 h_ev2_2 h_ev2_3 h_ev2_4 h_ev2_5 cases0
    omega
  rcases cases0 with case0 | case0 <;>
    rcases cases1 with case1 | case1 <;>
    simp_all <;> omega

private theorem repair05_fourteen_seed_row_four
    (a_3_1 a_3_2 a_3_3 a_3_4 a_3_5 a_4_1 a_4_2 : Nat)
    (a_4_3 a_4_4 a_4_5 l_3_1 l_3_2 l_3_3 l_3_4 : Nat)
    (l_3_5 h_3_2 h_3_3 h_3_4 h_3_5 h_3_6 : Nat)
    (h_row3_1 : a_3_1≤2)
    (h_row3_2 : a_3_2=2)
    (h_row3_3 : a_3_3=2)
    (h_row3_4 : a_3_4=5)
    (h_row3_5 : a_3_5=5)
    (h_bit3_1 : l_3_1≤1)
    (h_out3 : h_3_6=0)
    (h_lo3_1 : l_3_2=(a_3_1+l_3_1)/10)
    (h_lo3_2 : l_3_3=(a_3_2+l_3_2)/10)
    (h_lo3_3 : l_3_4=(a_3_3+l_3_3)/10)
    (h_lo3_4 : l_3_5=(a_3_4+l_3_4)/10)
    (h_hi3_5 : h_3_5=(a_3_5+h_3_6)/10)
    (h_hi3_4 : h_3_4=(a_3_4+h_3_5)/10)
    (h_hi3_3 : h_3_3=(a_3_3+h_3_4)/10)
    (h_hi3_2 : h_3_2=(a_3_2+h_3_3)/10)
    (h_od3_1 : a_4_1=(a_3_1+l_3_1)%10+ (a_3_1+h_3_2)%10)
    (h_od3_2 : a_4_2=(a_3_2+l_3_2)%10+ (a_3_2+h_3_3)%10)
    (h_od3_3 : a_4_3=(a_3_3+l_3_3)%10+ (a_3_3+h_3_4)%10)
    (h_od3_4 : a_4_4=(a_3_4+l_3_4)%10+ (a_3_4+h_3_5)%10)
    (h_od3_5 : a_4_5=(a_3_5+l_3_5)%10+ (a_3_5+h_3_6)%10)
    : a_4_1≤5 ∧ a_4_2=4 ∧ a_4_3=4 ∧ a_4_4=10 ∧ a_4_5=10 := by
  have cases0 : a_3_1 = 0 ∨ a_3_1 = 1 ∨ a_3_1 = 2 := by
    clear h_row3_2 h_row3_3 h_row3_4 h_row3_5 h_bit3_1 h_out3 h_lo3_1 h_lo3_2 h_lo3_3 h_lo3_4 h_hi3_5 h_hi3_4 h_hi3_3 h_hi3_2 h_od3_1 h_od3_2 h_od3_3 h_od3_4 h_od3_5
    omega
  have cases1 : l_3_1 = 0 ∨ l_3_1 = 1 := by
    clear h_row3_1 h_row3_2 h_row3_3 h_row3_4 h_row3_5 h_out3 h_lo3_1 h_lo3_2 h_lo3_3 h_lo3_4 h_hi3_5 h_hi3_4 h_hi3_3 h_hi3_2 h_od3_1 h_od3_2 h_od3_3 h_od3_4 h_od3_5 cases0
    omega
  rcases cases0 with case0 | case0 | case0 <;>
    rcases cases1 with case1 | case1 <;>
    simp_all <;> omega

private theorem repair05_fourteen_seed_row_five
    (a_4_1 a_4_2 a_4_3 a_4_4 a_4_5 a_5_2 a_5_3 : Nat)
    (a_5_4 a_5_5 l_4_1 l_4_2 l_4_3 l_4_4 l_4_5 : Nat)
    (h_4_2 h_4_3 h_4_4 h_4_5 h_4_6 : Nat)
    (h_row4_1 : a_4_1≤5)
    (h_row4_2 : a_4_2=4)
    (h_row4_3 : a_4_3=4)
    (h_row4_4 : a_4_4=10)
    (h_row4_5 : a_4_5=10)
    (h_bit4_1 : l_4_1≤1)
    (h_out4 : h_4_6=0)
    (h_lo4_1 : l_4_2=(a_4_1+l_4_1)/10)
    (h_lo4_2 : l_4_3=(a_4_2+l_4_2)/10)
    (h_lo4_3 : l_4_4=(a_4_3+l_4_3)/10)
    (h_lo4_4 : l_4_5=(a_4_4+l_4_4)/10)
    (h_hi4_5 : h_4_5=(a_4_5+h_4_6)/10)
    (h_hi4_4 : h_4_4=(a_4_4+h_4_5)/10)
    (h_hi4_3 : h_4_3=(a_4_3+h_4_4)/10)
    (h_hi4_2 : h_4_2=(a_4_2+h_4_3)/10)
    (h_ev4_2 : a_5_2=(a_4_2+l_4_2)%10+ (a_4_1+h_4_2)%10)
    (h_ev4_3 : a_5_3=(a_4_3+l_4_3)%10+ (a_4_2+h_4_3)%10)
    (h_ev4_4 : a_5_4=(a_4_4+l_4_4)%10+ (a_4_3+h_4_4)%10)
    (h_ev4_5 : a_5_5=(a_4_5+l_4_5)%10+ (a_4_4+h_4_5)%10)
    : 4≤a_5_2 ∧ a_5_2≤9 ∧ a_5_3=8 ∧ a_5_4=5 ∧ a_5_5=2 := by
  have cases0 : a_4_1 = 0 ∨ a_4_1 = 1 ∨ a_4_1 = 2 ∨ a_4_1 = 3 ∨ a_4_1 = 4 ∨ a_4_1 = 5 := by
    clear h_row4_2 h_row4_3 h_row4_4 h_row4_5 h_bit4_1 h_out4 h_lo4_1 h_lo4_2 h_lo4_3 h_lo4_4 h_hi4_5 h_hi4_4 h_hi4_3 h_hi4_2 h_ev4_2 h_ev4_3 h_ev4_4 h_ev4_5
    omega
  have cases1 : l_4_1 = 0 ∨ l_4_1 = 1 := by
    clear h_row4_1 h_row4_2 h_row4_3 h_row4_4 h_row4_5 h_out4 h_lo4_1 h_lo4_2 h_lo4_3 h_lo4_4 h_hi4_5 h_hi4_4 h_hi4_3 h_hi4_2 h_ev4_2 h_ev4_3 h_ev4_4 h_ev4_5 cases0
    omega
  rcases cases0 with case0 | case0 | case0 | case0 | case0 | case0 <;>
    rcases cases1 with case1 | case1 <;>
    simp_all <;> omega

private theorem repair05_fourteen_seed_row_six
    (a_5_2 a_5_3 a_5_4 a_5_5 a_6_3 a_6_4 a_6_5 : Nat)
    (l_5_2 l_5_3 l_5_4 l_5_5 h_5_3 h_5_4 h_5_5 : Nat)
    (h_5_6 : Nat)
    (h_row5_1 : 4≤a_5_2)
    (h_row5_2 : a_5_2≤9)
    (h_row5_3 : a_5_3=8)
    (h_row5_4 : a_5_4=5)
    (h_row5_5 : a_5_5=2)
    (h_bit5_2 : l_5_2≤1)
    (h_out5 : h_5_6=0)
    (h_lo5_2 : l_5_3=(a_5_2+l_5_2)/10)
    (h_lo5_3 : l_5_4=(a_5_3+l_5_3)/10)
    (h_lo5_4 : l_5_5=(a_5_4+l_5_4)/10)
    (h_hi5_5 : h_5_5=(a_5_5+h_5_6)/10)
    (h_hi5_4 : h_5_4=(a_5_4+h_5_5)/10)
    (h_hi5_3 : h_5_3=(a_5_3+h_5_4)/10)
    (h_od5_3 : a_6_3=(a_5_3+l_5_3)%10+ (a_5_3+h_5_4)%10)
    (h_od5_4 : a_6_4=(a_5_4+l_5_4)%10+ (a_5_4+h_5_5)%10)
    (h_od5_5 : a_6_5=(a_5_5+l_5_5)%10+ (a_5_5+h_5_6)%10)
    : a_6_3=16+l_5_3 ∧ a_6_4=10 ∧ a_6_5=4 := by
  have cases0 : a_5_2 = 4 ∨ a_5_2 = 5 ∨ a_5_2 = 6 ∨ a_5_2 = 7 ∨ a_5_2 = 8 ∨ a_5_2 = 9 := by
    clear h_row5_3 h_row5_4 h_row5_5 h_bit5_2 h_out5 h_lo5_2 h_lo5_3 h_lo5_4 h_hi5_5 h_hi5_4 h_hi5_3 h_od5_3 h_od5_4 h_od5_5
    omega
  have cases1 : l_5_2 = 0 ∨ l_5_2 = 1 := by
    clear h_row5_1 h_row5_2 h_row5_3 h_row5_4 h_row5_5 h_out5 h_lo5_2 h_lo5_3 h_lo5_4 h_hi5_5 h_hi5_4 h_hi5_3 h_od5_3 h_od5_4 h_od5_5 cases0
    omega
  rcases cases0 with case0 | case0 | case0 | case0 | case0 | case0 <;>
    rcases cases1 with case1 | case1 <;>
    simp_all <;> omega

private theorem repair05_fourteen_seed_row_seven
    (a_6_3 a_6_4 a_6_5 a_7_4 a_7_5 l_5_3 l_6_3 : Nat)
    (l_6_4 l_6_5 h_6_4 h_6_5 h_6_6 : Nat)
    (h_row6_1 : a_6_3=16+l_5_3)
    (h_row6_2 : a_6_4=10)
    (h_row6_3 : a_6_5=4)
    (h_bit5_3 : l_5_3≤1)
    (h_bit6_3 : l_6_3≤1)
    (h_out6 : h_6_6=1)
    (h_lo6_3 : l_6_4=(a_6_3+l_6_3)/10)
    (h_lo6_4 : l_6_5=(a_6_4+l_6_4)/10)
    (h_hi6_5 : h_6_5=(a_6_5+h_6_6)/10)
    (h_hi6_4 : h_6_4=(a_6_4+h_6_5)/10)
    (h_ev6_4 : a_7_4=(a_6_4+l_6_4)%10+ (a_6_3+h_6_4)%10)
    (h_ev6_5 : a_7_5=(a_6_5+l_6_5)%10+ (a_6_4+h_6_5)%10)
    : a_7_4=8+l_5_3 ∧ a_7_5=5 := by
  have cases0 : l_5_3 = 0 ∨ l_5_3 = 1 := by
    clear h_row6_1 h_row6_2 h_row6_3 h_bit6_3 h_out6 h_lo6_3 h_lo6_4 h_hi6_5 h_hi6_4 h_ev6_4 h_ev6_5
    omega
  have cases1 : l_6_3 = 0 ∨ l_6_3 = 1 := by
    clear h_row6_1 h_row6_2 h_row6_3 h_bit5_3 h_out6 h_lo6_3 h_lo6_4 h_hi6_5 h_hi6_4 h_ev6_4 h_ev6_5 cases0
    omega
  rcases cases0 with case0 | case0 <;>
    rcases cases1 with case1 | case1 <;>
    simp_all <;> omega

private theorem repair05_fourteen_seed_penult_eight
    (a_7_5 a_8_4 l_7_5 h_7_6 : Nat)
    (h_row7_2 : a_7_5=5)
    (h_bit7_5 : l_7_5≤1)
    (h_out7 : h_7_6=0)
    (h_sh7_4 : a_8_4=(a_7_5+l_7_5)%10+(a_7_5+h_7_6)%10)
    : a_8_4=10+l_7_5 := by
  have cases0 : l_7_5 = 0 ∨ l_7_5 = 1 := by
    clear h_row7_2 h_out7 h_sh7_4
    omega
  rcases cases0 with case0 | case0 <;>
    simp_all <;> omega

private theorem repair05_fourteen_seed_last_nine
    (a_8_4 a_8_5 a_9_5 l_7_5 l_8_4 l_8_5 h_8_5 : Nat)
    (h_8_6 : Nat)
    (h_penult8 : a_8_4=10+l_7_5)
    (h_hlast8 : a_8_5=10)
    (h_bit7_5 : l_7_5≤1)
    (h_bit8_4 : l_8_4≤1)
    (h_out8 : h_8_6=0)
    (h_lo8_4 : l_8_5=(a_8_4+l_8_4)/10)
    (h_hi8_5 : h_8_5=(a_8_5+h_8_6)/10)
    (h_ev8_5 : a_9_5=(a_8_5+l_8_5)%10+ (a_8_4+h_8_5)%10)
    : a_9_5=2+l_7_5 := by
  have cases0 : l_7_5 = 0 ∨ l_7_5 = 1 := by
    clear h_penult8 h_hlast8 h_bit8_4 h_out8 h_lo8_4 h_hi8_5 h_ev8_5
    omega
  have cases1 : l_8_4 = 0 ∨ l_8_4 = 1 := by
    clear h_penult8 h_hlast8 h_bit7_5 h_out8 h_lo8_4 h_hi8_5 h_ev8_5 cases0
    omega
  rcases cases0 with case0 | case0 <;>
    rcases cases1 with case1 | case1 <;>
    simp_all <;> omega

private theorem repair05_fourteen_seed_last_ten
    (a_9_5 a_10_5 l_7_5 l_9_5 l_10_5 l_10_6 h_9_6 : Nat)
    (h_last9 : a_9_5=2+l_7_5)
    (h_bit7_5 : l_7_5≤1)
    (h_bit9_5 : l_9_5≤1)
    (h_out9 : h_9_6=0)
    (h_od9_5 : a_10_5=(a_9_5+l_9_5)%10+ (a_9_5+h_9_6)%10)
    (h_bit10_5 : l_10_5≤1)
    (h_lo10_5 : l_10_6=(a_10_5+l_10_5)/10)
    (h_ht10 : 5=l_10_6+(a_10_5+1)%10)
    : a_10_5=4 ∧ l_7_5=0 ∧ l_9_5=0 := by
  have cases0 : l_7_5 = 0 ∨ l_7_5 = 1 := by
    clear h_last9 h_bit9_5 h_out9 h_od9_5 h_bit10_5 h_lo10_5 h_ht10
    omega
  have cases1 : l_9_5 = 0 ∨ l_9_5 = 1 := by
    clear h_last9 h_bit7_5 h_out9 h_od9_5 h_bit10_5 h_lo10_5 h_ht10 cases0
    omega
  have cases2 : l_10_5 = 0 ∨ l_10_5 = 1 := by
    clear h_last9 h_bit7_5 h_bit9_5 h_out9 h_od9_5 h_lo10_5 h_ht10 cases0 cases1
    omega
  rcases cases0 with case0 | case0 <;>
    rcases cases1 with case1 | case1 <;>
    rcases cases2 with case2 | case2 <;>
    simp_all <;> omega

private theorem repair05_fourteen_seed_third_eight
    (a_7_4 a_7_5 a_8_3 l_5_3 l_7_4 l_7_5 h_7_5 : Nat)
    (h_7_6 : Nat)
    (h_row7_1 : a_7_4=8+l_5_3)
    (h_row7_2 : a_7_5=5)
    (h_bit5_3 : l_5_3≤1)
    (h_bit7_4 : l_7_4≤1)
    (h_out7 : h_7_6=0)
    (h_lo7_4 : l_7_5=(a_7_4+l_7_4)/10)
    (h_hi7_5 : h_7_5=(a_7_5+h_7_6)/10)
    (h_sh7_3 : a_8_3=(a_7_4+l_7_4)%10+(a_7_4+h_7_5)%10)
    (h_last10_2_1 : l_7_5=0)
    : 16≤a_8_3 ∧ a_8_3≤18 := by
  have cases0 : l_5_3 = 0 ∨ l_5_3 = 1 := by
    clear h_row7_1 h_row7_2 h_bit7_4 h_out7 h_lo7_4 h_hi7_5 h_sh7_3 h_last10_2_1
    omega
  have cases1 : l_7_4 = 0 ∨ l_7_4 = 1 := by
    clear h_row7_1 h_row7_2 h_bit5_3 h_out7 h_lo7_4 h_hi7_5 h_sh7_3 h_last10_2_1 cases0
    omega
  rcases cases0 with case0 | case0 <;>
    rcases cases1 with case1 | case1 <;>
    simp_all <;> omega

private theorem repair05_fourteen_seed_penult_nine
    (a_8_3 a_8_4 a_8_5 a_9_4 l_7_5 l_8_3 l_8_4 : Nat)
    (h_8_4 h_8_5 h_8_6 : Nat)
    (h_third8_1 : 16≤a_8_3)
    (h_third8_2 : a_8_3≤18)
    (h_penult8 : a_8_4=10+l_7_5)
    (h_hlast8 : a_8_5=10)
    (h_last10_2_1 : l_7_5=0)
    (h_bit8_3 : l_8_3≤1)
    (h_out8 : h_8_6=0)
    (h_lo8_3 : l_8_4=(a_8_3+l_8_3)/10)
    (h_hi8_5 : h_8_5=(a_8_5+h_8_6)/10)
    (h_hi8_4 : h_8_4=(a_8_4+h_8_5)/10)
    (h_ev8_4 : a_9_4=(a_8_4+l_8_4)%10+ (a_8_3+h_8_4)%10)
    : 8≤a_9_4 ∧ a_9_4≤10 := by
  have cases0 : a_8_3 = 16 ∨ a_8_3 = 17 ∨ a_8_3 = 18 := by
    clear h_penult8 h_hlast8 h_last10_2_1 h_bit8_3 h_out8 h_lo8_3 h_hi8_5 h_hi8_4 h_ev8_4
    omega
  have cases1 : l_8_3 = 0 ∨ l_8_3 = 1 := by
    clear h_third8_1 h_third8_2 h_penult8 h_hlast8 h_last10_2_1 h_out8 h_lo8_3 h_hi8_5 h_hi8_4 h_ev8_4 cases0
    omega
  rcases cases0 with case0 | case0 | case0 <;>
    rcases cases1 with case1 | case1 <;>
    simp_all <;> omega

private theorem repair05_fourteen_seed_penult_ten
    (a_9_4 a_9_5 a_10_4 l_7_5 l_9_4 l_9_5 h_9_5 : Nat)
    (h_9_6 : Nat)
    (h_penult9_1 : 8≤a_9_4)
    (h_penult9_2 : a_9_4≤10)
    (h_last9 : a_9_5=2+l_7_5)
    (h_last10_2_1 : l_7_5=0)
    (h_last10_2_2 : l_9_5=0)
    (h_bit9_4 : l_9_4≤1)
    (h_out9 : h_9_6=0)
    (h_lo9_4 : l_9_5=(a_9_4+l_9_4)/10)
    (h_hi9_5 : h_9_5=(a_9_5+h_9_6)/10)
    (h_od9_4 : a_10_4=(a_9_4+l_9_4)%10+ (a_9_4+h_9_5)%10)
    : 16≤a_10_4 ∧ a_10_4≤18 := by
  have cases0 : a_9_4 = 8 ∨ a_9_4 = 9 ∨ a_9_4 = 10 := by
    clear h_last9 h_last10_2_1 h_last10_2_2 h_bit9_4 h_out9 h_lo9_4 h_hi9_5 h_od9_4
    omega
  have cases1 : l_9_4 = 0 ∨ l_9_4 = 1 := by
    clear h_penult9_1 h_penult9_2 h_last9 h_last10_2_1 h_last10_2_2 h_out9 h_lo9_4 h_hi9_5 h_od9_4 cases0
    omega
  rcases cases0 with case0 | case0 | case0 <;>
    rcases cases1 with case1 | case1 <;>
    simp_all <;> omega

private theorem repair05_fourteen_seed_last_eleven
    (a_10_4 a_10_5 a_11_5 l_10_4 l_10_5 h_10_5 h_10_6 : Nat)
    (h_penult10_1 : 16≤a_10_4)
    (h_penult10_2 : a_10_4≤18)
    (h_last10_1 : a_10_5=4)
    (h_bit10_4 : l_10_4≤1)
    (h_out10 : h_10_6=1)
    (h_lo10_4 : l_10_5=(a_10_4+l_10_4)/10)
    (h_hi10_5 : h_10_5=(a_10_5+h_10_6)/10)
    (h_ev10_5 : a_11_5=(a_10_5+l_10_5)%10+ (a_10_4+h_10_5)%10)
    : 11≤a_11_5 := by
  have cases0 : a_10_4 = 16 ∨ a_10_4 = 17 ∨ a_10_4 = 18 := by
    clear h_last10_1 h_bit10_4 h_out10 h_lo10_4 h_hi10_5 h_ev10_5
    omega
  have cases1 : l_10_4 = 0 ∨ l_10_4 = 1 := by
    clear h_penult10_1 h_penult10_2 h_last10_1 h_out10 h_lo10_4 h_hi10_5 h_ev10_5 cases0
    omega
  rcases cases0 with case0 | case0 | case0 <;>
    rcases cases1 with case1 | case1 <;>
    simp_all <;> omega

private theorem repair05_positive_digit_cannot_exit_zero
    (a l e : Nat) (ha : 10 ≤ a) (hl : e = (a+l)/10) (he : e = 0) : False := by
  omega

private theorem eleven_edge_longer_block_impossible
    (A L H : Nat → Nat → Nat)
    (hinitial :
      (A 1 1=10 ∧ A 1 2=10 ∧ A 1 3=10 ∧ A 1 4=6 ∧ A 1 5=5) ∨
      (A 1 0=14 ∧ A 1 1=14 ∧ A 1 2=14 ∧ A 1 3=14 ∧ A 1 4=16 ∧ A 1 5=0))
    (hL : ∀ u i, L u i≤1)
    (hlow : ∀ u i, i≤5 → L u (i+1)=(A u i+L u i)/10)
    (hhigh : ∀ u i, i≤5 → H u i=(A u i+H u (i+1))/10)
    (houtside : ∀ u, 1≤u → u≤10 →
      H u 6=if u%4=2 then 1 else 0)
    (hodd : ∀ u, u=1 ∨ u=3 ∨ u=5 ∨ u=9 → ∀ i, i≤5 →
      A (u+1) i=(A u i+L u i)%10+(A u i+H u (i+1))%10)
    (heven : ∀ u, u=2 ∨ u=4 ∨ u=6 ∨ u=8 ∨ u=10 →
      ∀ i, 1≤i → i≤5 →
      A (u+1) i=(A u i+L u i)%10+(A u (i-1)+H u i)%10)
    (hshear : ∀ i, i≤4 →
      A 8 i=(A 7 (i+1)+L 7 (i+1))%10+
        (A 7 (i+1)+H 7 (i+2))%10)
    (hlast8 : A 8 5=10)
    (he7 : L 7 6=0) (he11 : L 11 6=0)
    (ht10 : 5=L 10 6+(A 10 5+1)%10) : False := by
  rcases hinitial with h10 | h14
  · rcases h10 with ⟨a11,a12,a13,a14,a15⟩
    have bit1_1 := hL 1 1
    have out1 : H 1 6=0 := houtside 1 (by decide) (by decide)
    have lo1_1 : L 1 2=(A 1 1+L 1 1)/10 :=
      hlow 1 1 (by decide)
    have lo1_2 : L 1 3=(A 1 2+L 1 2)/10 :=
      hlow 1 2 (by decide)
    have lo1_3 : L 1 4=(A 1 3+L 1 3)/10 :=
      hlow 1 3 (by decide)
    have lo1_4 : L 1 5=(A 1 4+L 1 4)/10 :=
      hlow 1 4 (by decide)
    have hi1_5 : H 1 5=(A 1 5+H 1 6)/10 :=
      hhigh 1 5 (by decide)
    have hi1_4 : H 1 4=(A 1 4+H 1 5)/10 :=
      hhigh 1 4 (by decide)
    have hi1_3 : H 1 3=(A 1 3+H 1 4)/10 :=
      hhigh 1 3 (by decide)
    have hi1_2 : H 1 2=(A 1 2+H 1 3)/10 :=
      hhigh 1 2 (by decide)
    have od1_1 : A 2 1=(A 1 1+L 1 1)%10+
        (A 1 1+H 1 2)%10 := hodd 1 (by decide) 1 (by decide)
    have od1_2 : A 2 2=(A 1 2+L 1 2)%10+
        (A 1 2+H 1 3)%10 := hodd 1 (by decide) 2 (by decide)
    have od1_3 : A 2 3=(A 1 3+L 1 3)%10+
        (A 1 3+H 1 4)%10 := hodd 1 (by decide) 3 (by decide)
    have od1_4 : A 2 4=(A 1 4+L 1 4)%10+
        (A 1 4+H 1 5)%10 := hodd 1 (by decide) 4 (by decide)
    have od1_5 : A 2 5=(A 1 5+L 1 5)%10+
        (A 1 5+H 1 6)%10 := hodd 1 (by decide) 5 (by decide)
    have row2 : (A 2 1=1 ∨ A 2 1=2) ∧ A 2 2=2 ∧ A 2 3=1 ∧
        A 2 4=13 ∧ A 2 5=10 :=
      repair05_ten_seed_row_two
        (A 1 1) (A 1 2) (A 1 3) (A 1 4) (A 1 5) (A 2 1) (A 2 2) (A 2 3) (A 2 4) (A 2 5) (L 1 1)
        (L 1 2) (L 1 3) (L 1 4) (L 1 5) (H 1 2) (H 1 3) (H 1 4) (H 1 5) (H 1 6) a11 a12 a13 a14 a15
        bit1_1 out1 lo1_1 lo1_2 lo1_3 lo1_4 hi1_5 hi1_4 hi1_3 hi1_2 od1_1 od1_2 od1_3 od1_4 od1_5
    have bit2_1 := hL 2 1
    have out2 : H 2 6=1 := houtside 2 (by decide) (by decide)
    have lo2_1 : L 2 2=(A 2 1+L 2 1)/10 :=
      hlow 2 1 (by decide)
    have lo2_2 : L 2 3=(A 2 2+L 2 2)/10 :=
      hlow 2 2 (by decide)
    have lo2_3 : L 2 4=(A 2 3+L 2 3)/10 :=
      hlow 2 3 (by decide)
    have lo2_4 : L 2 5=(A 2 4+L 2 4)/10 :=
      hlow 2 4 (by decide)
    have hi2_5 : H 2 5=(A 2 5+H 2 6)/10 :=
      hhigh 2 5 (by decide)
    have hi2_4 : H 2 4=(A 2 4+H 2 5)/10 :=
      hhigh 2 4 (by decide)
    have hi2_3 : H 2 3=(A 2 3+H 2 4)/10 :=
      hhigh 2 3 (by decide)
    have hi2_2 : H 2 2=(A 2 2+H 2 3)/10 :=
      hhigh 2 2 (by decide)
    have ev2_2 : A 3 2=(A 2 2+L 2 2)%10+
        (A 2 1+H 2 2)%10 := heven 2 (by decide) 2 (by decide) (by decide)
    have ev2_3 : A 3 3=(A 2 3+L 2 3)%10+
        (A 2 2+H 2 3)%10 := heven 2 (by decide) 3 (by decide) (by decide)
    have ev2_4 : A 3 4=(A 2 4+L 2 4)%10+
        (A 2 3+H 2 4)%10 := heven 2 (by decide) 4 (by decide) (by decide)
    have ev2_5 : A 3 5=(A 2 5+L 2 5)%10+
        (A 2 4+H 2 5)%10 := heven 2 (by decide) 5 (by decide) (by decide)
    have row3 : (A 3 2=3 ∨ A 3 2=4) ∧ A 3 3=3 ∧ A 3 4=5 ∧ A 3 5=5 :=
      repair05_ten_seed_row_three
        (A 2 1) (A 2 2) (A 2 3) (A 2 4) (A 2 5) (A 3 2) (A 3 3) (A 3 4) (A 3 5) (L 2 1) (L 2 2)
        (L 2 3) (L 2 4) (L 2 5) (H 2 2) (H 2 3) (H 2 4) (H 2 5) (H 2 6) row2.1 row2.2.1 row2.2.2.1
        row2.2.2.2.1 row2.2.2.2.2 bit2_1 out2 lo2_1 lo2_2 lo2_3 lo2_4 hi2_5 hi2_4 hi2_3 hi2_2 ev2_2
        ev2_3 ev2_4 ev2_5
    have bit3_2 := hL 3 2
    have out3 : H 3 6=0 := houtside 3 (by decide) (by decide)
    have lo3_2 : L 3 3=(A 3 2+L 3 2)/10 :=
      hlow 3 2 (by decide)
    have lo3_3 : L 3 4=(A 3 3+L 3 3)/10 :=
      hlow 3 3 (by decide)
    have lo3_4 : L 3 5=(A 3 4+L 3 4)/10 :=
      hlow 3 4 (by decide)
    have hi3_5 : H 3 5=(A 3 5+H 3 6)/10 :=
      hhigh 3 5 (by decide)
    have hi3_4 : H 3 4=(A 3 4+H 3 5)/10 :=
      hhigh 3 4 (by decide)
    have hi3_3 : H 3 3=(A 3 3+H 3 4)/10 :=
      hhigh 3 3 (by decide)
    have od3_2 : A 4 2=(A 3 2+L 3 2)%10+
        (A 3 2+H 3 3)%10 := hodd 3 (by decide) 2 (by decide)
    have od3_3 : A 4 3=(A 3 3+L 3 3)%10+
        (A 3 3+H 3 4)%10 := hodd 3 (by decide) 3 (by decide)
    have od3_4 : A 4 4=(A 3 4+L 3 4)%10+
        (A 3 4+H 3 5)%10 := hodd 3 (by decide) 4 (by decide)
    have od3_5 : A 4 5=(A 3 5+L 3 5)%10+
        (A 3 5+H 3 6)%10 := hodd 3 (by decide) 5 (by decide)
    have row4 : 6≤A 4 2 ∧ A 4 2≤9 ∧ A 4 3=6 ∧ A 4 4=10 ∧ A 4 5=10 :=
      repair05_ten_seed_row_four
        (A 3 2) (A 3 3) (A 3 4) (A 3 5) (A 4 2) (A 4 3) (A 4 4) (A 4 5) (L 3 2) (L 3 3) (L 3 4)
        (L 3 5) (H 3 3) (H 3 4) (H 3 5) (H 3 6) row3.1 row3.2.1 row3.2.2.1 row3.2.2.2 bit3_2 out3
        lo3_2 lo3_3 lo3_4 hi3_5 hi3_4 hi3_3 od3_2 od3_3 od3_4 od3_5
    have bit4_2 := hL 4 2
    have out4 : H 4 6=0 := houtside 4 (by decide) (by decide)
    have lo4_2 : L 4 3=(A 4 2+L 4 2)/10 :=
      hlow 4 2 (by decide)
    have lo4_3 : L 4 4=(A 4 3+L 4 3)/10 :=
      hlow 4 3 (by decide)
    have lo4_4 : L 4 5=(A 4 4+L 4 4)/10 :=
      hlow 4 4 (by decide)
    have hi4_5 : H 4 5=(A 4 5+H 4 6)/10 :=
      hhigh 4 5 (by decide)
    have hi4_4 : H 4 4=(A 4 4+H 4 5)/10 :=
      hhigh 4 4 (by decide)
    have hi4_3 : H 4 3=(A 4 3+H 4 4)/10 :=
      hhigh 4 3 (by decide)
    have ev4_3 : A 5 3=(A 4 3+L 4 3)%10+
        (A 4 2+H 4 3)%10 := heven 4 (by decide) 3 (by decide) (by decide)
    have ev4_4 : A 5 4=(A 4 4+L 4 4)%10+
        (A 4 3+H 4 4)%10 := heven 4 (by decide) 4 (by decide) (by decide)
    have ev4_5 : A 5 5=(A 4 5+L 4 5)%10+
        (A 4 4+H 4 5)%10 := heven 4 (by decide) 5 (by decide) (by decide)
    have row5 : 12≤A 5 3 ∧ A 5 3≤16 ∧ A 5 4=7 ∧ A 5 5=2 :=
      repair05_ten_seed_row_five
        (A 4 2) (A 4 3) (A 4 4) (A 4 5) (A 5 3) (A 5 4) (A 5 5) (L 4 2) (L 4 3) (L 4 4) (L 4 5)
        (H 4 3) (H 4 4) (H 4 5) (H 4 6) row4.1 row4.2.1 row4.2.2.1 row4.2.2.2.1 row4.2.2.2.2 bit4_2
        out4 lo4_2 lo4_3 lo4_4 hi4_5 hi4_4 hi4_3 ev4_3 ev4_4 ev4_5
    have bit5_3 := hL 5 3
    have out5 : H 5 6=0 := houtside 5 (by decide) (by decide)
    have lo5_3 : L 5 4=(A 5 3+L 5 3)/10 :=
      hlow 5 3 (by decide)
    have lo5_4 : L 5 5=(A 5 4+L 5 4)/10 :=
      hlow 5 4 (by decide)
    have hi5_5 : H 5 5=(A 5 5+H 5 6)/10 :=
      hhigh 5 5 (by decide)
    have hi5_4 : H 5 4=(A 5 4+H 5 5)/10 :=
      hhigh 5 4 (by decide)
    have od5_4 : A 6 4=(A 5 4+L 5 4)%10+
        (A 5 4+H 5 5)%10 := hodd 5 (by decide) 4 (by decide)
    have od5_5 : A 6 5=(A 5 5+L 5 5)%10+
        (A 5 5+H 5 6)%10 := hodd 5 (by decide) 5 (by decide)
    have row6 : A 6 4=15 ∧ A 6 5=4 :=
      repair05_ten_seed_row_six
        (A 5 3) (A 5 4) (A 5 5) (A 6 4) (A 6 5) (L 5 3) (L 5 4) (L 5 5) (H 5 4) (H 5 5) (H 5 6)
        row5.1 row5.2.1 row5.2.2.1 row5.2.2.2 bit5_3 out5 lo5_3 lo5_4 hi5_5 hi5_4 od5_4 od5_5
    have bit6_4 := hL 6 4
    have out6 : H 6 6=1 := houtside 6 (by decide) (by decide)
    have lo6_4 : L 6 5=(A 6 4+L 6 4)/10 :=
      hlow 6 4 (by decide)
    have hi6_5 : H 6 5=(A 6 5+H 6 6)/10 :=
      hhigh 6 5 (by decide)
    have ev6_5 : A 7 5=(A 6 5+L 6 5)%10+
        (A 6 4+H 6 5)%10 := heven 6 (by decide) 5 (by decide) (by decide)
    have row7 : A 7 5=10 :=
      repair05_ten_seed_row_seven
        (A 6 4) (A 6 5) (A 7 5) (L 6 4) (L 6 5) (H 6 5) (H 6 6) row6.1 row6.2 bit6_4 out6 lo6_4
        hi6_5 ev6_5
    have bit7_5 := hL 7 5
    have lo7_5 : L 7 6=(A 7 5+L 7 5)/10 :=
      hlow 7 5 (by decide)
    exact repair05_positive_digit_cannot_exit_zero (A 7 5) (L 7 5) (L 7 6)
      (by simpa only [row7] using (Nat.le_refl 10)) lo7_5 he7
  · rcases h14 with ⟨a10,a11,a12,a13,a14,a15⟩
    have bit1_0 := hL 1 0
    have out1 : H 1 6=0 := houtside 1 (by decide) (by decide)
    have lo1_0 : L 1 1=(A 1 0+L 1 0)/10 :=
      hlow 1 0 (by decide)
    have lo1_1 : L 1 2=(A 1 1+L 1 1)/10 :=
      hlow 1 1 (by decide)
    have lo1_2 : L 1 3=(A 1 2+L 1 2)/10 :=
      hlow 1 2 (by decide)
    have lo1_3 : L 1 4=(A 1 3+L 1 3)/10 :=
      hlow 1 3 (by decide)
    have lo1_4 : L 1 5=(A 1 4+L 1 4)/10 :=
      hlow 1 4 (by decide)
    have hi1_5 : H 1 5=(A 1 5+H 1 6)/10 :=
      hhigh 1 5 (by decide)
    have hi1_4 : H 1 4=(A 1 4+H 1 5)/10 :=
      hhigh 1 4 (by decide)
    have hi1_3 : H 1 3=(A 1 3+H 1 4)/10 :=
      hhigh 1 3 (by decide)
    have hi1_2 : H 1 2=(A 1 2+H 1 3)/10 :=
      hhigh 1 2 (by decide)
    have hi1_1 : H 1 1=(A 1 1+H 1 2)/10 :=
      hhigh 1 1 (by decide)
    have od1_0 : A 2 0=(A 1 0+L 1 0)%10+
        (A 1 0+H 1 1)%10 := hodd 1 (by decide) 0 (by decide)
    have od1_1 : A 2 1=(A 1 1+L 1 1)%10+
        (A 1 1+H 1 2)%10 := hodd 1 (by decide) 1 (by decide)
    have od1_2 : A 2 2=(A 1 2+L 1 2)%10+
        (A 1 2+H 1 3)%10 := hodd 1 (by decide) 2 (by decide)
    have od1_3 : A 2 3=(A 1 3+L 1 3)%10+
        (A 1 3+H 1 4)%10 := hodd 1 (by decide) 3 (by decide)
    have od1_4 : A 2 4=(A 1 4+L 1 4)%10+
        (A 1 4+H 1 5)%10 := hodd 1 (by decide) 4 (by decide)
    have od1_5 : A 2 5=(A 1 5+L 1 5)%10+
        (A 1 5+H 1 6)%10 := hodd 1 (by decide) 5 (by decide)
    have row2 : (A 2 0=9 ∨ A 2 0=10) ∧ A 2 1=10 ∧ A 2 2=10 ∧
        A 2 3=10 ∧ A 2 4=13 ∧ A 2 5=1 :=
      repair05_fourteen_seed_row_two
        (A 1 0) (A 1 1) (A 1 2) (A 1 3) (A 1 4) (A 1 5) (A 2 0) (A 2 1) (A 2 2) (A 2 3) (A 2 4)
        (A 2 5) (L 1 0) (L 1 1) (L 1 2) (L 1 3) (L 1 4) (L 1 5) (H 1 1) (H 1 2) (H 1 3) (H 1 4)
        (H 1 5) (H 1 6) a10 a11 a12 a13 a14 a15 bit1_0 out1 lo1_0 lo1_1 lo1_2 lo1_3 lo1_4 hi1_5
        hi1_4 hi1_3 hi1_2 hi1_1 od1_0 od1_1 od1_2 od1_3 od1_4 od1_5
    have bit2_0 := hL 2 0
    have out2 : H 2 6=1 := houtside 2 (by decide) (by decide)
    have lo2_0 : L 2 1=(A 2 0+L 2 0)/10 :=
      hlow 2 0 (by decide)
    have lo2_1 : L 2 2=(A 2 1+L 2 1)/10 :=
      hlow 2 1 (by decide)
    have lo2_2 : L 2 3=(A 2 2+L 2 2)/10 :=
      hlow 2 2 (by decide)
    have lo2_3 : L 2 4=(A 2 3+L 2 3)/10 :=
      hlow 2 3 (by decide)
    have lo2_4 : L 2 5=(A 2 4+L 2 4)/10 :=
      hlow 2 4 (by decide)
    have hi2_5 : H 2 5=(A 2 5+H 2 6)/10 :=
      hhigh 2 5 (by decide)
    have hi2_4 : H 2 4=(A 2 4+H 2 5)/10 :=
      hhigh 2 4 (by decide)
    have hi2_3 : H 2 3=(A 2 3+H 2 4)/10 :=
      hhigh 2 3 (by decide)
    have hi2_2 : H 2 2=(A 2 2+H 2 3)/10 :=
      hhigh 2 2 (by decide)
    have hi2_1 : H 2 1=(A 2 1+H 2 2)/10 :=
      hhigh 2 1 (by decide)
    have ev2_1 : A 3 1=(A 2 1+L 2 1)%10+
        (A 2 0+H 2 1)%10 := heven 2 (by decide) 1 (by decide) (by decide)
    have ev2_2 : A 3 2=(A 2 2+L 2 2)%10+
        (A 2 1+H 2 2)%10 := heven 2 (by decide) 2 (by decide) (by decide)
    have ev2_3 : A 3 3=(A 2 3+L 2 3)%10+
        (A 2 2+H 2 3)%10 := heven 2 (by decide) 3 (by decide) (by decide)
    have ev2_4 : A 3 4=(A 2 4+L 2 4)%10+
        (A 2 3+H 2 4)%10 := heven 2 (by decide) 4 (by decide) (by decide)
    have ev2_5 : A 3 5=(A 2 5+L 2 5)%10+
        (A 2 4+H 2 5)%10 := heven 2 (by decide) 5 (by decide) (by decide)
    have row3 : A 3 1≤2 ∧ A 3 2=2 ∧ A 3 3=2 ∧ A 3 4=5 ∧ A 3 5=5 :=
      repair05_fourteen_seed_row_three
        (A 2 0) (A 2 1) (A 2 2) (A 2 3) (A 2 4) (A 2 5) (A 3 1) (A 3 2) (A 3 3) (A 3 4) (A 3 5)
        (L 2 0) (L 2 1) (L 2 2) (L 2 3) (L 2 4) (L 2 5) (H 2 1) (H 2 2) (H 2 3) (H 2 4) (H 2 5)
        (H 2 6) row2.1 row2.2.1 row2.2.2.1 row2.2.2.2.1 row2.2.2.2.2.1 row2.2.2.2.2.2 bit2_0 out2
        lo2_0 lo2_1 lo2_2 lo2_3 lo2_4 hi2_5 hi2_4 hi2_3 hi2_2 hi2_1 ev2_1 ev2_2 ev2_3 ev2_4 ev2_5
    have bit3_1 := hL 3 1
    have out3 : H 3 6=0 := houtside 3 (by decide) (by decide)
    have lo3_1 : L 3 2=(A 3 1+L 3 1)/10 :=
      hlow 3 1 (by decide)
    have lo3_2 : L 3 3=(A 3 2+L 3 2)/10 :=
      hlow 3 2 (by decide)
    have lo3_3 : L 3 4=(A 3 3+L 3 3)/10 :=
      hlow 3 3 (by decide)
    have lo3_4 : L 3 5=(A 3 4+L 3 4)/10 :=
      hlow 3 4 (by decide)
    have hi3_5 : H 3 5=(A 3 5+H 3 6)/10 :=
      hhigh 3 5 (by decide)
    have hi3_4 : H 3 4=(A 3 4+H 3 5)/10 :=
      hhigh 3 4 (by decide)
    have hi3_3 : H 3 3=(A 3 3+H 3 4)/10 :=
      hhigh 3 3 (by decide)
    have hi3_2 : H 3 2=(A 3 2+H 3 3)/10 :=
      hhigh 3 2 (by decide)
    have od3_1 : A 4 1=(A 3 1+L 3 1)%10+
        (A 3 1+H 3 2)%10 := hodd 3 (by decide) 1 (by decide)
    have od3_2 : A 4 2=(A 3 2+L 3 2)%10+
        (A 3 2+H 3 3)%10 := hodd 3 (by decide) 2 (by decide)
    have od3_3 : A 4 3=(A 3 3+L 3 3)%10+
        (A 3 3+H 3 4)%10 := hodd 3 (by decide) 3 (by decide)
    have od3_4 : A 4 4=(A 3 4+L 3 4)%10+
        (A 3 4+H 3 5)%10 := hodd 3 (by decide) 4 (by decide)
    have od3_5 : A 4 5=(A 3 5+L 3 5)%10+
        (A 3 5+H 3 6)%10 := hodd 3 (by decide) 5 (by decide)
    have row4 : A 4 1≤5 ∧ A 4 2=4 ∧ A 4 3=4 ∧ A 4 4=10 ∧ A 4 5=10 :=
      repair05_fourteen_seed_row_four
        (A 3 1) (A 3 2) (A 3 3) (A 3 4) (A 3 5) (A 4 1) (A 4 2) (A 4 3) (A 4 4) (A 4 5) (L 3 1)
        (L 3 2) (L 3 3) (L 3 4) (L 3 5) (H 3 2) (H 3 3) (H 3 4) (H 3 5) (H 3 6) row3.1 row3.2.1
        row3.2.2.1 row3.2.2.2.1 row3.2.2.2.2 bit3_1 out3 lo3_1 lo3_2 lo3_3 lo3_4 hi3_5 hi3_4 hi3_3
        hi3_2 od3_1 od3_2 od3_3 od3_4 od3_5
    have bit4_1 := hL 4 1
    have out4 : H 4 6=0 := houtside 4 (by decide) (by decide)
    have lo4_1 : L 4 2=(A 4 1+L 4 1)/10 :=
      hlow 4 1 (by decide)
    have lo4_2 : L 4 3=(A 4 2+L 4 2)/10 :=
      hlow 4 2 (by decide)
    have lo4_3 : L 4 4=(A 4 3+L 4 3)/10 :=
      hlow 4 3 (by decide)
    have lo4_4 : L 4 5=(A 4 4+L 4 4)/10 :=
      hlow 4 4 (by decide)
    have hi4_5 : H 4 5=(A 4 5+H 4 6)/10 :=
      hhigh 4 5 (by decide)
    have hi4_4 : H 4 4=(A 4 4+H 4 5)/10 :=
      hhigh 4 4 (by decide)
    have hi4_3 : H 4 3=(A 4 3+H 4 4)/10 :=
      hhigh 4 3 (by decide)
    have hi4_2 : H 4 2=(A 4 2+H 4 3)/10 :=
      hhigh 4 2 (by decide)
    have ev4_2 : A 5 2=(A 4 2+L 4 2)%10+
        (A 4 1+H 4 2)%10 := heven 4 (by decide) 2 (by decide) (by decide)
    have ev4_3 : A 5 3=(A 4 3+L 4 3)%10+
        (A 4 2+H 4 3)%10 := heven 4 (by decide) 3 (by decide) (by decide)
    have ev4_4 : A 5 4=(A 4 4+L 4 4)%10+
        (A 4 3+H 4 4)%10 := heven 4 (by decide) 4 (by decide) (by decide)
    have ev4_5 : A 5 5=(A 4 5+L 4 5)%10+
        (A 4 4+H 4 5)%10 := heven 4 (by decide) 5 (by decide) (by decide)
    have row5 : 4≤A 5 2 ∧ A 5 2≤9 ∧ A 5 3=8 ∧ A 5 4=5 ∧ A 5 5=2 :=
      repair05_fourteen_seed_row_five
        (A 4 1) (A 4 2) (A 4 3) (A 4 4) (A 4 5) (A 5 2) (A 5 3) (A 5 4) (A 5 5) (L 4 1) (L 4 2)
        (L 4 3) (L 4 4) (L 4 5) (H 4 2) (H 4 3) (H 4 4) (H 4 5) (H 4 6) row4.1 row4.2.1 row4.2.2.1
        row4.2.2.2.1 row4.2.2.2.2 bit4_1 out4 lo4_1 lo4_2 lo4_3 lo4_4 hi4_5 hi4_4 hi4_3 hi4_2 ev4_2
        ev4_3 ev4_4 ev4_5
    have bit5_2 := hL 5 2
    have out5 : H 5 6=0 := houtside 5 (by decide) (by decide)
    have lo5_2 : L 5 3=(A 5 2+L 5 2)/10 :=
      hlow 5 2 (by decide)
    have lo5_3 : L 5 4=(A 5 3+L 5 3)/10 :=
      hlow 5 3 (by decide)
    have lo5_4 : L 5 5=(A 5 4+L 5 4)/10 :=
      hlow 5 4 (by decide)
    have hi5_5 : H 5 5=(A 5 5+H 5 6)/10 :=
      hhigh 5 5 (by decide)
    have hi5_4 : H 5 4=(A 5 4+H 5 5)/10 :=
      hhigh 5 4 (by decide)
    have hi5_3 : H 5 3=(A 5 3+H 5 4)/10 :=
      hhigh 5 3 (by decide)
    have od5_3 : A 6 3=(A 5 3+L 5 3)%10+
        (A 5 3+H 5 4)%10 := hodd 5 (by decide) 3 (by decide)
    have od5_4 : A 6 4=(A 5 4+L 5 4)%10+
        (A 5 4+H 5 5)%10 := hodd 5 (by decide) 4 (by decide)
    have od5_5 : A 6 5=(A 5 5+L 5 5)%10+
        (A 5 5+H 5 6)%10 := hodd 5 (by decide) 5 (by decide)
    have row6 : A 6 3=16+L 5 3 ∧ A 6 4=10 ∧ A 6 5=4 :=
      repair05_fourteen_seed_row_six
        (A 5 2) (A 5 3) (A 5 4) (A 5 5) (A 6 3) (A 6 4) (A 6 5) (L 5 2) (L 5 3) (L 5 4) (L 5 5)
        (H 5 3) (H 5 4) (H 5 5) (H 5 6) row5.1 row5.2.1 row5.2.2.1 row5.2.2.2.1 row5.2.2.2.2 bit5_2
        out5 lo5_2 lo5_3 lo5_4 hi5_5 hi5_4 hi5_3 od5_3 od5_4 od5_5
    have bit5_3 := hL 5 3
    have bit6_3 := hL 6 3
    have out6 : H 6 6=1 := houtside 6 (by decide) (by decide)
    have lo6_3 : L 6 4=(A 6 3+L 6 3)/10 :=
      hlow 6 3 (by decide)
    have lo6_4 : L 6 5=(A 6 4+L 6 4)/10 :=
      hlow 6 4 (by decide)
    have hi6_5 : H 6 5=(A 6 5+H 6 6)/10 :=
      hhigh 6 5 (by decide)
    have hi6_4 : H 6 4=(A 6 4+H 6 5)/10 :=
      hhigh 6 4 (by decide)
    have ev6_4 : A 7 4=(A 6 4+L 6 4)%10+
        (A 6 3+H 6 4)%10 := heven 6 (by decide) 4 (by decide) (by decide)
    have ev6_5 : A 7 5=(A 6 5+L 6 5)%10+
        (A 6 4+H 6 5)%10 := heven 6 (by decide) 5 (by decide) (by decide)
    have row7 : A 7 4=8+L 5 3 ∧ A 7 5=5 :=
      repair05_fourteen_seed_row_seven
        (A 6 3) (A 6 4) (A 6 5) (A 7 4) (A 7 5) (L 5 3) (L 6 3) (L 6 4) (L 6 5) (H 6 4) (H 6 5)
        (H 6 6) row6.1 row6.2.1 row6.2.2 bit5_3 bit6_3 out6 lo6_3 lo6_4 hi6_5 hi6_4 ev6_4 ev6_5
    have bit7_4 := hL 7 4
    have bit7_5 := hL 7 5
    have out7 : H 7 6=0 := houtside 7 (by decide) (by decide)
    have lo7_4 : L 7 5=(A 7 4+L 7 4)/10 :=
      hlow 7 4 (by decide)
    have hi7_5 : H 7 5=(A 7 5+H 7 6)/10 :=
      hhigh 7 5 (by decide)
    have sh7_4 : A 8 4=(A 7 5+L 7 5)%10+(A 7 5+H 7 6)%10 :=
      hshear 4 (by decide)
    have sh7_3 : A 8 3=(A 7 4+L 7 4)%10+(A 7 4+H 7 5)%10 :=
      hshear 3 (by decide)
    have penult8 : A 8 4=10+L 7 5 :=
      repair05_fourteen_seed_penult_eight
        (A 7 5) (A 8 4) (L 7 5) (H 7 6) row7.2 bit7_5 out7 sh7_4
    have bit8_4 := hL 8 4
    have out8 : H 8 6=0 := houtside 8 (by decide) (by decide)
    have lo8_4 : L 8 5=(A 8 4+L 8 4)/10 :=
      hlow 8 4 (by decide)
    have hi8_5 : H 8 5=(A 8 5+H 8 6)/10 :=
      hhigh 8 5 (by decide)
    have ev8_5 : A 9 5=(A 8 5+L 8 5)%10+
        (A 8 4+H 8 5)%10 := heven 8 (by decide) 5 (by decide) (by decide)
    have last9 : A 9 5=2+L 7 5 :=
      repair05_fourteen_seed_last_nine
        (A 8 4) (A 8 5) (A 9 5) (L 7 5) (L 8 4) (L 8 5) (H 8 5) (H 8 6) penult8 hlast8 bit7_5 bit8_4
        out8 lo8_4 hi8_5 ev8_5
    have bit9_5 := hL 9 5
    have out9 : H 9 6=0 := houtside 9 (by decide) (by decide)
    have od9_5 : A 10 5=(A 9 5+L 9 5)%10+
        (A 9 5+H 9 6)%10 := hodd 9 (by decide) 5 (by decide)
    have bit10_5 := hL 10 5
    have lo10_5 : L 10 6=(A 10 5+L 10 5)/10 :=
      hlow 10 5 (by decide)
    have last10 : A 10 5=4 ∧ L 7 5=0 ∧ L 9 5=0 :=
      repair05_fourteen_seed_last_ten
        (A 9 5) (A 10 5) (L 7 5) (L 9 5) (L 10 5) (L 10 6) (H 9 6) last9 bit7_5 bit9_5 out9 od9_5
        bit10_5 lo10_5 ht10
    have third8 : 16≤A 8 3 ∧ A 8 3≤18 :=
      repair05_fourteen_seed_third_eight
        (A 7 4) (A 7 5) (A 8 3) (L 5 3) (L 7 4) (L 7 5) (H 7 5) (H 7 6) row7.1 row7.2 bit5_3 bit7_4
        out7 lo7_4 hi7_5 sh7_3 last10.2.1
    have bit8_3 := hL 8 3
    have lo8_3 : L 8 4=(A 8 3+L 8 3)/10 :=
      hlow 8 3 (by decide)
    have hi8_4 : H 8 4=(A 8 4+H 8 5)/10 :=
      hhigh 8 4 (by decide)
    have ev8_4 : A 9 4=(A 8 4+L 8 4)%10+
        (A 8 3+H 8 4)%10 := heven 8 (by decide) 4 (by decide) (by decide)
    have penult9 : 8≤A 9 4 ∧ A 9 4≤10 :=
      repair05_fourteen_seed_penult_nine
        (A 8 3) (A 8 4) (A 8 5) (A 9 4) (L 7 5) (L 8 3) (L 8 4) (H 8 4) (H 8 5) (H 8 6) third8.1
        third8.2 penult8 hlast8 last10.2.1 bit8_3 out8 lo8_3 hi8_5 hi8_4 ev8_4
    have bit9_4 := hL 9 4
    have lo9_4 : L 9 5=(A 9 4+L 9 4)/10 :=
      hlow 9 4 (by decide)
    have hi9_5 : H 9 5=(A 9 5+H 9 6)/10 :=
      hhigh 9 5 (by decide)
    have od9_4 : A 10 4=(A 9 4+L 9 4)%10+
        (A 9 4+H 9 5)%10 := hodd 9 (by decide) 4 (by decide)
    have penult10 : 16≤A 10 4 ∧ A 10 4≤18 :=
      repair05_fourteen_seed_penult_ten
        (A 9 4) (A 9 5) (A 10 4) (L 7 5) (L 9 4) (L 9 5) (H 9 5) (H 9 6) penult9.1 penult9.2 last9
        last10.2.1 last10.2.2 bit9_4 out9 lo9_4 hi9_5 od9_4
    have bit10_4 := hL 10 4
    have out10 : H 10 6=1 := houtside 10 (by decide) (by decide)
    have lo10_4 : L 10 5=(A 10 4+L 10 4)/10 :=
      hlow 10 4 (by decide)
    have hi10_5 : H 10 5=(A 10 5+H 10 6)/10 :=
      hhigh 10 5 (by decide)
    have ev10_5 : A 11 5=(A 10 5+L 10 5)%10+
        (A 10 4+H 10 5)%10 := heven 10 (by decide) 5 (by decide) (by decide)
    have last11 : 11≤A 11 5 :=
      repair05_fourteen_seed_last_eleven
        (A 10 4) (A 10 5) (A 11 5) (L 10 4) (L 10 5) (H 10 5) (H 10 6) penult10.1 penult10.2
        last10.1 bit10_4 out10 lo10_4 hi10_5 ev10_5
    have bit11_5 := hL 11 5
    have lo11_5 : L 11 6=(A 11 5+L 11 5)/10 :=
      hlow 11 5 (by decide)
    exact repair05_positive_digit_cannot_exit_zero (A 11 5) (L 11 5) (L 11 6)
      (Nat.le_trans (by decide : 10 ≤ 11) last11) lo11_5 he11

/-- Four equal reference cells ending at the third-last cap coordinate
cannot occur at phase one of the SAME complete positive return. The actual
phase-seven crop is retained; this is a fixed-position obstruction, not
an arbitrary-interior propagation claim. -/
theorem returning_phase_one_four_cell_second_shift_exclusion
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 6≤(R 0).length) (rotation : Nat) :
    ¬ (∀ i : Nat, i<4 →
      cell (fullRow k R 1) ((fullRow k R 1).length-6+i)=sixValue rotation 1) := by
  intro hblock
  let Q := fun u => fullRow k R u
  let j := 2+(R 0).length
  let A := fun u i => cell (Q u) (j+i)
  let L := fun u i => lowAt (Q u) (rightFrameAt u).lowIn (j+i)
  let H := fun u i => highAt (Q u) (rightFrameAt u).highIn (j+i)
  have hedge (u : Nat) : Accept (rightFrameAt u) (Q u) (Q (u+1)) :=
    existingLocalColumnEdge k R hk h u
  have hlen (u : Nat) : (Q u).length=j+6 := by
    have hb := (existingSecondShiftPorts u).1
    have hr := existingSecondShiftWidth k R hk h u
    simp only [Q,fullRow,List.length_append,hb,hr,j] <;> omega
  have hL (u i : Nat) : L u i≤1 :=
    existingSecondShiftLowBound (Q u) (hedge u).1 (rightFrameAt u).lowIn
      (j+i) (low_in_le u)
  have hlow (u i : Nat) (hi : i≤5) :
      L u (i+1)=(A u i+L u i)/10 := by
    have hh := existingSecondShiftLowSucc (Q u) (rightFrameAt u).lowIn (j+i)
      (by rw [hlen]; omega)
    simpa only [A,L,Nat.add_assoc] using hh
  have hhigh (u i : Nat) (hi : i≤5) :
      H u i=(A u i+H u (i+1))/10 := by
    have hh := existingSecondShiftHighSucc (Q u) (rightFrameAt u).highIn (j+i)
      (by rw [hlen]; omega)
    simpa only [A,H,Nat.add_assoc] using hh
  have hhighEnd (u : Nat) : H u 6=(rightFrameAt u).highIn := by
    change exitCarry ((Q u).drop (j+6)).reverse (rightFrameAt u).highIn=_
    rw [←hlen u,List.drop_length]
    rfl
  have hlowEnd (u : Nat) : L u 6=exitCarry (Q u) (rightFrameAt u).lowIn := by
    change exitCarry ((Q u).take (j+6)) (rightFrameAt u).lowIn=_
    rw [←hlen u,List.take_length]
  have houtside (u : Nat) (hlo : 1≤u) (hhi : u≤10) :
      H u 6=if u%4=2 then 1 else 0 := by
    rw [hhighEnd]
    have hc : u=1 ∨ u=2 ∨ u=3 ∨ u=4 ∨ u=5 ∨
        u=6 ∨ u=7 ∨ u=8 ∨ u=9 ∨ u=10 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hcrop (u : Nat) (hlo : 1≤u) (hhi : u≤11) (hne : u≠7) :
      (rightFrameAt u).targetLeft.length=0 := by
    have hc : u=1 ∨ u=2 ∨ u=3 ∨ u=4 ∨ u=5 ∨
        u=6 ∨ u=8 ∨ u=9 ∨ u=10 ∨ u=11 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hodd (u : Nat) (hu : u=1 ∨ u=3 ∨ u=5 ∨ u=9)
      (i : Nat) (hi : i≤5) :
      A (u+1) i=(A u i+L u i)%10+(A u i+H u (i+1))%10 := by
    have hlo : 1≤u := by rcases hu with rfl | rfl | rfl | rfl <;> omega
    have hhi : u≤11 := by rcases hu with rfl | rfl | rfl | rfl <;> omega
    have hne : u≠7 := by rcases hu with rfl | rfl | rfl | rfl <;> omega
    have hp : ¬u%2=0 := by rcases hu with rfl | rfl | rfl | rfl <;> omega
    have hc := hcrop u hlo hhi hne
    have hs := right_cap_interior_step u (j+i) (Q u) (Q (u+1))
      (hedge u) (by dsimp [j]; omega) (by rw [hlen]; omega)
      (by rw [hc]; omega) (by rw [hc,Nat.sub_zero,hlen]; omega)
    simpa only [A,L,H,cell,hc,Nat.sub_zero,hp,ite_false,Nat.add_assoc] using hs
  have heven (u : Nat) (hu : u=2 ∨ u=4 ∨ u=6 ∨ u=8 ∨ u=10)
      (i : Nat) (hi : 1≤i) (hi2 : i≤5) :
      A (u+1) i=(A u i+L u i)%10+(A u (i-1)+H u i)%10 := by
    have hlo : 1≤u := by rcases hu with rfl | rfl | rfl | rfl | rfl <;> omega
    have hhi : u≤11 := by rcases hu with rfl | rfl | rfl | rfl | rfl <;> omega
    have hne : u≠7 := by rcases hu with rfl | rfl | rfl | rfl | rfl <;> omega
    have hp : u%2=0 := by rcases hu with rfl | rfl | rfl | rfl | rfl <;> omega
    have hc := hcrop u hlo hhi hne
    have hj : j+i-1=j+(i-1) := by omega
    have hs := right_cap_interior_step u (j+i) (Q u) (Q (u+1))
      (hedge u) (by dsimp [j]; omega) (by rw [hlen]; omega)
      (by rw [hc]; omega) (by rw [hc,Nat.sub_zero,hlen]; omega)
    simpa only [A,L,H,cell,hc,Nat.sub_zero,hp,ite_true,hj] using hs
  have hshear (i : Nat) (hi : i≤4) :
      A 8 i=(A 7 (i+1)+L 7 (i+1))%10+
        (A 7 (i+1)+H 7 (i+2))%10 := by
    have hc : (rightFrameAt 7).targetLeft.length=1 := rfl
    have hp : ¬(7:Nat)%2=0 := by omega
    have hj : j+i+1-1=j+i := by omega
    have hs := right_cap_interior_step 7 (j+i+1) (Q 7) (Q 8)
      (hedge 7) (by dsimp [j]; omega) (by rw [hlen]; omega)
      (by rw [hc]; omega) (by rw [hc,hj,hlen]; omega)
    simpa only [A,L,H,cell,hc,hj,hp,ite_false,Nat.add_assoc] using hs
  have rawLast8 : A 8 5=10+exitCarry (Q 7) (rightFrameAt 7).lowIn := by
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
    have fi7 : (rightFrameAt 7).highIn=0 := rfl
    have hwin : frameWindow (rightFrameAt 7) (Q 7)=
        window (Q 7) (rightFrameAt 7).lowIn 0
          [5+exitCarry (Q 7) (rightFrameAt 7).lowIn] [] [5] := by
      simp only [frameWindow,hpad,fi7,fh0,fh1,fr0,fr1,ite_self]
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
    have hj : (rightFrameAt 7).targetLeft.length+(j+5)=(Q 7).length := by
      rw [hc,hlen]
      omega
    have hm := existingSecondShiftMiddleGet (rightFrameAt 7).targetLeft (Q 8) []
      (j+5) (by rw [hlen]; omega)
    rw [hj] at hm
    have hh := congrArg (fun W : List Nat => W.getD (Q 7).length 0) hout
    have ht : (frameWindow (rightFrameAt 7) (Q 7)).getD (Q 7).length 0=A 8 5 :=
      hh.trans hm
    exact ht.symm.trans hraw
  have low7 : exitCarry (Q 7) (rightFrameAt 7).lowIn=0 := by
    have ht := even_edge_last_output 8 (periodicRow (304*k) R 8) (Q 9)
      (by rw [existingSecondShiftWidth k R hk h 8]; omega) (hedge 8)
      (by rfl) (by rfl) (by change (Q 8).length=(Q 9).length; rw [hlen,hlen])
    have hl : (Q 8).reverse.headD 0=A 8 5 :=
      reverse_head_at_last (Q 8) (j+5) (by rw [hlen] <;> omega)
    change 5=4+exitCarry (Q 8) (rightFrameAt 8).lowIn+
      ((Q 8).reverse.headD 0+0)%10 at ht
    simp only [Nat.add_zero,←hlowEnd 8,hl] at ht
    have hb7 := hL 7 6
    have hb8 := hL 8 5
    have he7 := hlowEnd 7
    have he8 : L 8 6=(A 8 5+L 8 5)/10 := hlow 8 5 (by omega)
    omega
  have he7 : L 7 6=0 := (hlowEnd 7).trans low7
  have hlast8 : A 8 5=10 := by
    simpa only [low7,Nat.add_zero] using rawLast8
  have he11 : L 11 6=0 := by
    rw [hlowEnd]
    exact odd_terminal_exit_zero (rightFrameAt 11) (Q 11) (Q 12) 5
      (low_in_le 11) (hedge 11) (by rw [hlen,hlen])
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have ht10 : 5=L 10 6+(A 10 5+1)%10 := by
    have ht := even_edge_last_output 10 (periodicRow (304*k) R 10) (Q 11)
      (by rw [existingSecondShiftWidth k R hk h 10]; omega) (hedge 10)
      (by rfl) (by rfl) (by change (Q 10).length=(Q 11).length; rw [hlen,hlen])
    have hl : (Q 10).reverse.headD 0=A 10 5 :=
      reverse_head_at_last (Q 10) (j+5) (by rw [hlen] <;> omega)
    change 5=0+exitCarry (Q 10) (rightFrameAt 10).lowIn+
      ((Q 10).reverse.headD 0+1)%10 at ht
    simpa only [Nat.zero_add,←hlowEnd 10,hl] using ht
  have hb (i : Nat) (hi : i<4) : A 1 i=sixValue rotation 1 := by
    have hh : cell (Q 1) ((Q 1).length-6+i)=sixValue rotation 1 := hblock i hi
    have hj : (Q 1).length-6+i=j+i := by rw [hlen]; omega
    rw [hj] at hh
    exact hh
  have index2 : (Q 1).length-4=j+2 := by rw [hlen]; omega
  have index3 : (Q 1).length-3=j+3 := by rw [hlen]; omega
  have index4 : (Q 1).length-2=j+4 := by rw [hlen]; omega
  have index5 : (Q 1).length-1=j+5 := by rw [hlen]; omega
  have hp2 : cell (fullRow k R 1) ((fullRow k R 1).length-4)=sixValue rotation 1 := by
    change cell (Q 1) ((Q 1).length-4)=_
    rw [index2]
    exact hb 2 (by omega)
  have hp3 : cell (fullRow k R 1) ((fullRow k R 1).length-3)=sixValue rotation 1 := by
    change cell (Q 1) ((Q 1).length-3)=_
    rw [index3]
    exact hb 3 (by omega)
  have hs := returning_phase_one_second_shift_pair_restriction k R hk h
    (by omega) rotation hp2 hp3
  change
    (cell (Q 1) ((Q 1).length-4)=10 ∧ cell (Q 1) ((Q 1).length-3)=10 ∧
      cell (Q 1) ((Q 1).length-2)=6 ∧ cell (Q 1) ((Q 1).length-1)=5) ∨
    (cell (Q 1) ((Q 1).length-4)=14 ∧ cell (Q 1) ((Q 1).length-3)=14 ∧
      cell (Q 1) ((Q 1).length-2)=16 ∧ cell (Q 1) ((Q 1).length-1)=0) at hs
  rw [index2,index3,index4,index5] at hs
  have hinitial :
      (A 1 1=10 ∧ A 1 2=10 ∧ A 1 3=10 ∧ A 1 4=6 ∧ A 1 5=5) ∨
      (A 1 0=14 ∧ A 1 1=14 ∧ A 1 2=14 ∧ A 1 3=14 ∧ A 1 4=16 ∧ A 1 5=0) := by
    rcases hs with ⟨h2,h3,h4,h5⟩ | ⟨h2,h3,h4,h5⟩
    · have hv : sixValue rotation 1=10 := (hb 2 (by omega)).symm.trans h2
      exact Or.inl ⟨(hb 1 (by omega)).trans hv,h2,h3,h4,h5⟩
    · have hv : sixValue rotation 1=14 := (hb 2 (by omega)).symm.trans h2
      exact Or.inr ⟨(hb 0 (by omega)).trans hv,(hb 1 (by omega)).trans hv,h2,h3,h4,h5⟩
  exact eleven_edge_longer_block_impossible A L H hinitial hL hlow hhigh
    houtside hodd heven hshear hlast8 he7 he11 ht10

#print axioms returning_phase_one_four_cell_second_shift_exclusion

#print axioms returning_phase_one_second_shift_pair_restriction
end NeutralNineCap.EightBulkSecondShiftPairRestriction
