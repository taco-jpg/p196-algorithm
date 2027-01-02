import P196.Direct196Nongrowth.KFourNineMapAffineMassTransfer
import P196.Direct196Nongrowth.KFourFourteenAliasNineTransfer

/-!
Joint actual mod9/mod11 transport for the SAME original K4 witnesses.
The mass law is reused from442d. The new signed cell identity keeps every
ordinary/reflected quotient and growing delay. Complete row terminals,
both staggered nine-row center blocks, and original digit halves remain.
No general suffix-residue or incoming11 exclusion is asserted.
SOURCE_ONLY_UNCOMPILED; no native execution, search, or parent replay.
-/
namespace Direct196Nongrowth.KFourJointPhaseElevenTransport

open Lychrel196 DecimalDigits FoldedDecimal DecimalMass
open Agent107.FoldedTransducer
open P196.Direct196Overflow.Population
open Direct196Nongrowth.KFourNineMapActualPrefix
open Direct196Nongrowth.KFourNineMapResidualRelation
open Direct196Nongrowth.KFourNineMapAffineMassTransfer
open Direct196Nongrowth.KFourNineMapNeutralAliasPadding
open Direct196Nongrowth.KFourIncomingLargeSecond
open Direct196Nongrowth.KFourIncomingLargeSecondEarlier
open Direct196Nongrowth.KFourIncomingElevenSevenImage
open Direct196Nongrowth.KFourIncomingElevenTwelveHistory
open Direct196Nongrowth.IncomingEntryFrontier
open Direct196Nongrowth.FourEntryStrong

set_option autoImplicit false
set_option Elab.async false

def alternatingSign (i : Nat) : Int := if i % 2 = 0 then 1 else -1

def alternatingSum (q : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => alternatingSum q n + alternatingSign n * q n

def portSum (s : State) : Int := (s.low : Int) + s.high

def elevenCellTerm (s next : State) (x y : Nat) : Int :=
  (y : Int) + delayMass next - delayMass s - 2 * x +
    11 * (pairCharge s next : Int)

/-- Exact equality, before taking residues. Coefficient9 aliases are untouched. -/
theorem original_cell_eleven
    (s next : State) (x y : Nat) (cell : OriginalCell s x next y) :
    elevenCellTerm s next x y = portSum s + portSum next := by
  have affine := original_cell_affine s next x y cell
  unfold CellAffine potentialPositive potentialNegative pairCharge at affine
  dsimp [elevenCellTerm, portSum, pairCharge]
  omega

/-- The signed quotient sum and all delay differences stay in the left side. -/
theorem original_cells_eleven_telescope
    (n : Nat) (states : Nat → State) (input output : Nat → Nat)
    (cells : ∀ i, i < n →
      OriginalCell (states i) (input i) (states (i + 1)) (output i)) :
    alternatingSum (fun i =>
      elevenCellTerm (states i) (states (i + 1)) (input i) (output i)) n =
      portSum (states 0) - alternatingSign n * portSum (states n) := by
  revert cells
  induction n with
  | zero =>
    intro cells
    simp [alternatingSum, alternatingSign]
  | succ n ih =>
    intro cells
    have earlier := ih (fun i hi => cells i (by omega))
    have last := original_cell_eleven (states n) (states (n + 1))
      (input n) (output n) (cells n (by omega))
    rw [alternatingSum, earlier, last]
    by_cases even : n % 2 = 0
    · have nextOdd : (n + 1) % 2 ≠ 0 := by omega
      simp [alternatingSign, even, nextOdd] <;> omega
    · have nextEven : (n + 1) % 2 = 0 := by omega
      simp [alternatingSign, even, nextEven] <;> omega

/-- A true terminal is retained, including its extra pair and center coefficient. -/
structure CompleteJointRow
    (n : Nat) (states : Nat → State) (input output : Nat → Nat)
    (inputCenter extra outputCenter : Option Nat) : Prop where
  mass : CompleteAffine n states input output inputCenter extra outputCenter
  alternating :
    alternatingSum (fun i =>
      elevenCellTerm (states i) (states (i + 1)) (input i) (output i)) n =
      portSum (states 0) - alternatingSign n * portSum (states n)
  terminal : TerminalLink (states n) inputCenter extra outputCenter

theorem original_complete_joint
    (n : Nat) (states : Nat → State) (input output : Nat → Nat)
    (inputCenter extra outputCenter : Option Nat)
    (origin : ∃ ending, ending ≤ 1 ∧ states 0 = initial ending)
    (cells : ∀ i, i < n →
      OriginalCell (states i) (input i) (states (i + 1)) (output i))
    (terminal : TerminalLink (states n) inputCenter extra outputCenter) :
    CompleteJointRow n states input output inputCenter extra outputCenter :=
  ⟨original_complete_affine n states input output inputCenter extra outputCenter
      origin cells terminal,
    original_cells_eleven_telescope n states input output cells, terminal⟩

def ActualJointRow (L : Nat) (q : Nat → Nat) : Prop :=
  CompleteJointRow (L / 2) (actualState L q) q
    (fun i => emit (actualState L q i) (q i) (actualState L q (i + 1)).high)
    (inputCenter L q)
    (terminalExtra (actualState L q (L / 2)) (inputCenter L q))
    (terminalCenter (actualState L q (L / 2)) (inputCenter L q))

theorem actual_joint_row (L : Nat) (q : Nat → Nat) (ad : Admissible L q) :
    ActualJointRow L q := by
  have accepted := actual_accepts L q ad
  exact original_complete_joint (L / 2) (actualState L q) q
    (fun i => emit (actualState L q i) (q i) (actualState L q (i + 1)).high)
    (inputCenter L q)
    (terminalExtra (actualState L q (L / 2)) (inputCenter L q))
    (terminalCenter (actualState L q (L / 2)) (inputCenter L q))
    accepted.1 (fun i hi => ⟨accepted.2.1 i hi, rfl⟩)
    ⟨accepted.2.2, rfl, rfl⟩

structure NineJointRowsAt (J : Nat) (q : NineWords) : Prop where
  physical : PhysicalNineRowsAt J q
  w : ActualJointRow J q.w
  v : ActualJointRow (J + 1) q.v
  u : ActualJointRow (J + 1) q.u
  p : ActualJointRow (J + 1) q.p
  h : ActualJointRow (J + 2) q.h
  g : ActualJointRow (J + 2) q.g
  e : ActualJointRow (J + 3) q.e
  a : ActualJointRow (J + 3) q.a
  b : ActualJointRow (J + 3) q.b

theorem physical_nine_joint
    (J : Nat) (q : NineWords) (physical : PhysicalNineRowsAt J q) :
    NineJointRowsAt J q :=
  ⟨physical,
    actual_joint_row J q.w physical.ad_w,
    actual_joint_row (J + 1) q.v physical.ad_v,
    actual_joint_row (J + 1) q.u physical.ad_u,
    actual_joint_row (J + 1) q.p physical.ad_p,
    actual_joint_row (J + 2) q.h physical.ad_h,
    actual_joint_row (J + 2) q.g physical.ad_g,
    actual_joint_row (J + 3) q.e physical.ad_e,
    actual_joint_row (J + 3) q.a physical.ad_a,
    actual_joint_row (J + 3) q.b physical.ad_b⟩

/- The next four declarations are literal donors from296fd, including
its public weight definition. Private proofs are copied here because
their original private names are not importable public suppliers. -/
def elevenWeight (i : Nat) : Nat := if i%2=0 then 1 else 10

private theorem ten_power_eleven (i : Nat) :
    10^i%11=elevenWeight i := by
  have raw := congrArg (fun x : Nat => x%11) (AstraModular.ten_pow_mod99 i)
  have reduced : 10^i%11=(if i%2=0 then 1 else 10)%11 := by
    simpa only [Nat.mod_mod_of_dvd _ (by decide : 11 ∣ 99)] using raw
  by_cases even : i%2=0 <;> simpa [elevenWeight,even] using reduced

private theorem value_split_at (q : Nat → Nat) (a b : Nat) :
    value q (a+b)=value q a+10^a*value (fun i => q (a+i)) b := by
  induction b with
  | zero => simp [value]
  | succ b ih =>
    rw [show a+(b+1)=(a+b)+1 by omega]
    simp only [value,ih,Nat.pow_add,Nat.mul_add]
    simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm,Nat.add_assoc]

private theorem odd_folded_value_eleven (p : Nat → Nat) (k : Nat) :
    value p (2*k+1)%11=
      (value (columnSum p (2*k+1)) k+p k*10^k)%11 := by
  have tailEq :
      value (fun i => p (k+1+i)) k=
        value (reflected (reflected p (2*k+1)) k) k := by
    apply value_congr
    intro i hi
    simp only [reflected]
    congr 1
    omega
  have tailMod :
      value (fun i => p (k+1+i)) k%11=
        ((if k%2=0 then 10 else 1)*value (reflected p (2*k+1)) k)%11 := by
    rw [tailEq]
    have raw := congrArg (fun x : Nat => x%11)
      (AstraModular.reflected_mod99 (reflected p (2*k+1)) k)
    simpa only [Nat.mod_mod_of_dvd _ (by decide : 11 ∣ 99)] using raw
  have split := value_split_at p (k+1) k
  rw [show k+1+k=2*k+1 by omega] at split
  have paired : value (columnSum p (2*k+1)) k=
      value p k+value (reflected p (2*k+1)) k :=
    value_add p (reflected p (2*k+1)) k
  have low : value p (k+1)=value p k+p k*10^k := rfl
  rw [split,low,paired]
  by_cases even : k%2=0
  · have nextOdd : (k+1)%2≠0 := by omega
    simp only [Nat.add_mod,Nat.mul_mod,tailMod,ten_power_eleven,
      elevenWeight,even,nextOdd,if_pos,if_neg,Nat.reduceMod,
      Nat.one_mul,Nat.mul_one,Nat.mod_mod]
    omega
  · have nextEven : (k+1)%2=0 := by omega
    simp only [Nat.add_mod,Nat.mul_mod,tailMod,ten_power_eleven,
      elevenWeight,even,nextEven,if_pos,if_neg,Nat.reduceMod,
      Nat.one_mul,Nat.mul_one,Nat.mod_mod]
    omega

/-- Even width retains the original digit-half value; paired columns alone
do not determine the original alternating decimal residue. -/
private theorem even_folded_value_eleven (p : Nat → Nat) (k : Nat) :
    (value p (2 * k) + value (columnSum p (2 * k)) k) % 11 =
      (2 * value p k) % 11 := by
  have tailEq :
      value (fun i => p (k + i)) k =
        value (reflected (reflected p (2 * k)) k) k := by
    apply value_congr
    intro i hi
    simp only [reflected]
    congr 1
    omega
  have tailMod :
      value (fun i => p (k + i)) k % 11 =
        ((if k % 2 = 0 then 10 else 1) *
          value (reflected p (2 * k)) k) % 11 := by
    rw [tailEq]
    have raw := congrArg (fun x : Nat => x % 11)
      (AstraModular.reflected_mod99 (reflected p (2 * k)) k)
    simpa only [Nat.mod_mod_of_dvd _ (by decide : 11 ∣ 99)] using raw
  have split := value_split_at p k k
  rw [show k + k = 2 * k by omega] at split
  have paired : value (columnSum p (2 * k)) k =
      value p k + value (reflected p (2 * k)) k :=
    value_add p (reflected p (2 * k)) k
  rw [split, paired]
  by_cases even : k % 2 = 0
  · simp only [Nat.add_mod, Nat.mul_mod, tailMod, ten_power_eleven,
      elevenWeight, even, if_pos, Nat.reduceMod,
      Nat.one_mul, Nat.mul_one, Nat.mod_mod]
    omega
  · simp only [Nat.add_mod, Nat.mul_mod, tailMod, ten_power_eleven,
      elevenWeight, even, if_neg, Nat.reduceMod,
      Nat.one_mul, Nat.mul_one, Nat.mod_mod]
    omega

/-- This zero is automatic for symmetric even-width columns. It cannot
replace the previous lemma's original digit-half condition. -/
theorem even_column_residue_automatic (w : Nat → Nat) (n : Nat) :
    value (columnSum w (2 * n)) (2 * n) % 11 = 0 := by
  apply Nat.mod_eq_zero_of_dvd
  exact AstraModular.even_symmetric_value_dvd11 (columnSum w (2 * n)) (2 * n)
    (by omega) (fun i hi => columnSum_symmetric w (2 * n) i hi)

private theorem column_mass_even (d : Nat → Nat) (n : Nat) :
    wordSum (columnSum d (2 * n)) (2 * n) =
      2 * wordSum (columnSum d (2 * n)) n := by
  let q := columnSum d (2 * n)
  have tail : wordSum (fun i => q (n + i)) n = wordSum (reflected q n) n := by
    apply wordSum_congr
    intro i hi
    calc
      q (n + i) = q (2 * n - 1 - (n + i)) :=
        columnSum_symmetric d (2 * n) (n + i) (by omega)
      _ = q (n - 1 - i) := congrArg q (by omega)
      _ = reflected q n i := rfl
  have split := DecimalUnboundedMass.wordSum_split q n n
  rw [show n + n = 2 * n by omega, tail, wordSum_reflected] at split
  change wordSum q (2 * n) = 2 * wordSum q n
  omega

private theorem column_mass_odd (d : Nat → Nat) (n : Nat) :
    wordSum (columnSum d (2 * n + 1)) (2 * n + 1) =
      2 * wordSum (columnSum d (2 * n + 1)) n +
        columnSum d (2 * n + 1) n := by
  let q := columnSum d (2 * n + 1)
  have tail : wordSum (fun i => q (n + 1 + i)) n = wordSum (reflected q n) n := by
    apply wordSum_congr
    intro i hi
    calc
      q (n + 1 + i) = q (2 * n + 1 - 1 - (n + 1 + i)) :=
        columnSum_symmetric d (2 * n + 1) (n + 1 + i) (by omega)
      _ = q (n - 1 - i) := congrArg q (by omega)
      _ = reflected q n i := rfl
  have split := DecimalUnboundedMass.wordSum_split q (n + 1) n
  rw [show n + 1 + n = 2 * n + 1 by omega, tail, wordSum_reflected] at split
  have head : wordSum q (n + 1) = wordSum q n + q n := rfl
  change wordSum q (2 * n + 1) = 2 * wordSum q n + q n
  omega

/-- Parity refers to W. E is three columns wider. The even-W branch has
an actual E center coefficient; odd W has one further E pair. -/
def eSuffixMass (parity : CenterParity) (n cut : Nat) (q : Nat → Nat) : Nat :=
  2 * wordSum (fun offset => q (cut + offset)) (n + 1 - cut) +
    match parity with
    | .even => q (n + 1)
    | .odd => 2 * q (n + 1)

theorem paired_e_mass_even (e : Nat → Nat) (n cut : Nat) (room : cut ≤ n + 1) :
    wordSum (columnSum e (2 * n + 3)) (2 * n + 3) =
      2 * wordSum (columnSum e (2 * n + 3)) cut +
        eSuffixMass .even n cut (columnSum e (2 * n + 3)) := by
  have full := column_mass_odd e (n + 1)
  rw [show 2 * (n + 1) + 1 = 2 * n + 3 by omega] at full
  have split := DecimalUnboundedMass.wordSum_split (columnSum e (2 * n + 3))
    cut (n + 1 - cut)
  rw [show cut + (n + 1 - cut) = n + 1 by omega] at split
  dsimp [eSuffixMass]
  omega

theorem paired_e_mass_odd (e : Nat → Nat) (n cut : Nat) (room : cut ≤ n + 1) :
    wordSum (columnSum e (2 * n + 4)) (2 * n + 4) =
      2 * wordSum (columnSum e (2 * n + 4)) cut +
        eSuffixMass .odd n cut (columnSum e (2 * n + 4)) := by
  have full := column_mass_even e (n + 2)
  rw [show 2 * (n + 2) = 2 * n + 4 by omega] at full
  have last : wordSum (columnSum e (2 * n + 4)) (n + 2) =
      wordSum (columnSum e (2 * n + 4)) (n + 1) +
        columnSum e (2 * n + 4) (n + 1) := rfl
  have split := DecimalUnboundedMass.wordSum_split (columnSum e (2 * n + 4))
    cut (n + 1 - cut)
  rw [show cut + (n + 1 - cut) = n + 1 by omega] at split
  dsimp [eSuffixMass]
  omega

private theorem canonical_column_phase
    (clock L : Nat) (d : Nat → Nat)
    (canonical : Canonical (orbit 196 clock) d L) :
    wordSum (columnSum d L) L % 9 = (2 * phase clock) % 9 := by
  have represented := digitSum_value d L canonical.2.1
  rw [canonical.2.2.2] at represented
  calc
    wordSum (columnSum d L) L % 9 =
        (2 * digitSum (orbit 196 clock)) % 9 := by
      rw [wordSum_columns, represented]
    _ = (2 * phase clock) % 9 := by
      have scaled := congrArg (fun r : Nat => (2 * r) % 9) (orbit_mass_phase clock)
      simpa only [Nat.mul_mod, Nat.mod_mod, Nat.reduceMod] using scaled

/-- Explicit paired residue at every cut. The left half of the original
digits remains in the even branch; the odd branch uses its true center digit. -/
def PairedWResidueAt (J : Nat) (w : Nat → Nat) : Prop :=
  (J = 2 * (J / 2) ∧
    ∀ cut, cut ≤ J / 2 →
      (value (columnSum w J) cut +
        10 ^ cut * value (fun i => columnSum w J (cut + i)) (J / 2 - cut)) % 11 =
        (2 * value w (J / 2)) % 11) ∨
  (J = 2 * (J / 2) + 1 ∧
    columnSum w J (J / 2) = 2 * w (J / 2) ∧
    ∀ cut, cut ≤ J / 2 →
      (value (columnSum w J) cut +
        10 ^ cut * value (fun i => columnSum w J (cut + i)) (J / 2 - cut) +
        w (J / 2) * 10 ^ (J / 2)) % 11 = 0)

theorem actual_w_paired_residue
    (clock J : Nat) (w : Nat → Nat)
    (canonical : Canonical (orbit 196 clock) w J) (late : 6 ≤ clock) :
    value w J % 11 = 0 ∧ PairedWResidueAt J w := by
  have zero : value w J % 11 = 0 := by
    rw [canonical.2.2.2]
    exact AstraModular.orbit_mod11_eq_zero_of_six_le 196 clock (by decide) late
  refine ⟨zero, ?_⟩
  have division := Nat.mod_add_div J 2
  have remainder := Nat.mod_lt J (by decide : 0 < 2)
  by_cases even : J % 2 = 0
  · have width : J = 2 * (J / 2) := by omega
    refine Or.inl ⟨width, ?_⟩
    intro cut room
    have folded := even_folded_value_eleven w (J / 2)
    rw [← width] at folded
    have reduced : value (columnSum w J) (J / 2) % 11 =
        (2 * value w (J / 2)) % 11 := by
      simpa only [Nat.add_mod, zero, Nat.zero_add, Nat.mod_mod] using folded
    have split := value_split_at (columnSum w J) cut (J / 2 - cut)
    rw [show cut + (J / 2 - cut) = J / 2 by omega] at split
    rw [← split]
    exact reduced
  · have width : J = 2 * (J / 2) + 1 := by omega
    have center : columnSum w J (J / 2) = 2 * w (J / 2) := by
      simp only [columnSum, reflected]
      rw [show J - 1 - J / 2 = J / 2 by omega]
      omega
    refine Or.inr ⟨width, center, ?_⟩
    intro cut room
    have folded := odd_folded_value_eleven w (J / 2)
    rw [← width, zero] at folded
    have split := value_split_at (columnSum w J) cut (J / 2 - cut)
    rw [show cut + (J / 2 - cut) = J / 2 by omega] at split
    rw [← split]
    exact folded.symm

/-- All actual maps and both true center blocks are retained first. -/
structure JointActualAt
    (t L W U K J : Nat) (d e g h p u v w : Nat → Nat) : Prop where
  earlier : TwelveSevenSixteenPreviousAt t K v w J
  path : NinePrefixToCenterAt L W U K J d e g h p u v w
  old_affine : SameAffineAt L W U K J d e g h p u v w
  rows : NineJointRowsAt J (witnessWords L W U K J d e g h p u v w)
  canonical_e : Canonical (orbit 196 (t - 4 + 1)) e L
  late_width : 47 ≤ J
  w_mod_eleven : value w J % 11 = 0
  w_paired : PairedWResidueAt J w
  same_phase : phase (t - 4 + 1) = phase (t - 9)
  w_phase : wordSum (columnSum w J) J % 9 = (2 * phase (t - 9)) % 9
  e_phase : wordSum (columnSum e L) L % 9 = (2 * phase (t - 9)) % 9
  e_nonzero_three : wordSum (columnSum e L) L % 3 ≠ 0
  e_prefix_three : wordSum (columnSum e L) 3 = 6
  paired_e :
    (J = 2 * (J / 2) ∧
      columnSum e L (J / 2 + 1) = 2 * e (J / 2 + 1) ∧
      ∀ cut, cut ≤ J / 2 + 1 →
        wordSum (columnSum e L) L =
          2 * wordSum (columnSum e L) cut +
            eSuffixMass .even (J / 2) cut (columnSum e L)) ∨
    (J = 2 * (J / 2) + 1 ∧
      ∀ cut, cut ≤ J / 2 + 1 →
        wordSum (columnSum e L) L =
          2 * wordSum (columnSum e L) cut +
            eSuffixMass .odd (J / 2) cut (columnSum e L))

theorem joint_at_same_witness
    (t L W U K J : Nat) (d e g h p u v w : Nat → Nat)
    (time : 110 ≤ t)
    (earlier : TwelveSevenSixteenPreviousAt t K v w J)
    (path : NinePrefixToCenterAt L W U K J d e g h p u v w)
    (affine : SameAffineAt L W U K J d e g h p u v w)
    (canonicalE : Canonical (orbit 196 (t - 4 + 1)) e L)
    (lateWidth : 47 ≤ J)
    (nonzero : wordSum (columnSum e L) L % 3 ≠ 0)
    (prefixMass : wordSum (columnSum e L) 3 = 6) :
    JointActualAt t L W U K J d e g h p u v w := by
  have wResidue := actual_w_paired_residue (t - 9) J w earlier.canonical (by omega)
  have samePhase : phase (t - 4 + 1) = phase (t - 9) := by
    have sameRemainder : (t - 4 + 1) % 6 = (t - 9) % 6 := by omega
    unfold phase
    rw [sameRemainder]
  have ePhase := canonical_column_phase (t - 4 + 1) L e canonicalE
  rw [samePhase] at ePhase
  refine ⟨earlier, path, affine, physical_nine_joint J _ path.physical,
    canonicalE, lateWidth, wResidue.1, wResidue.2, samePhase,
    canonical_column_phase (t - 9) J w earlier.canonical,
    ePhase, nonzero, prefixMass, ?_⟩
  have widths := path.first.widths
  rcases path.terminal with even | odd
  · have eWidth : L = 2 * (J / 2) + 3 := by omega
    have center : columnSum e L (J / 2 + 1) = 2 * e (J / 2 + 1) := by
      simp only [columnSum, reflected]
      rw [show L - 1 - (J / 2 + 1) = J / 2 + 1 by omega]
      omega
    refine Or.inl ⟨even.1, center, ?_⟩
    intro cut room
    have mass := paired_e_mass_even e (J / 2) cut room
    simpa only [← eWidth] using mass
  · have eWidth : L = 2 * (J / 2) + 4 := by omega
    refine Or.inr ⟨odd.1, ?_⟩
    intro cut room
    have mass := paired_e_mass_odd e (J / 2) cut room
    simpa only [← eWidth] using mass

/-- A callable comparison at the actual completed-alias witness.
The required suffix1 is equivalent to this precise prefix/phase condition.
Neither side of the equivalence is asserted unconditionally. -/
theorem joint_alias_suffix_target_iff
    (t L W U K J : Nat) (d e g h p u v w : Nat → Nat)
    (given : JointActualAt t L W U K J d e g h p u v w) :
    JointActualAt t L W U K J d e g h p u v w ∧
    ((J = 2 * (J / 2) ∧
      ∀ alias : Direct196Nongrowth.KFourFourteenAliasNineTransfer.CompletedAliasNineAt
          (J / 2) .even
          (controlAt J (witnessWords L W U K J d e g h p u v w))
          (labelsAt (witnessWords L W U K J d e g h p u v w))
          (flagsAt (witnessWords L W U K J d e g h p u v w)),
        Direct196Nongrowth.KFourFourteenAliasNineTransfer.CompletedAliasNineAt
          (J / 2) .even
          (controlAt J (witnessWords L W U K J d e g h p u v w))
          (labelsAt (witnessWords L W U K J d e g h p u v w))
          (flagsAt (witnessWords L W U K J d e g h p u v w)) ∧
        (eSuffixMass .even (J / 2) 10 (columnSum e L) % 3 = 1 ↔
          wordSum (columnSum e L) 5 % 3 = (phase (t - 9) + 2) % 3)) ∨
     (J = 2 * (J / 2) + 1 ∧
      ∀ alias : Direct196Nongrowth.KFourFourteenAliasNineTransfer.CompletedAliasNineAt
          (J / 2) .odd
          (controlAt J (witnessWords L W U K J d e g h p u v w))
          (labelsAt (witnessWords L W U K J d e g h p u v w))
          (flagsAt (witnessWords L W U K J d e g h p u v w)),
        Direct196Nongrowth.KFourFourteenAliasNineTransfer.CompletedAliasNineAt
          (J / 2) .odd
          (controlAt J (witnessWords L W U K J d e g h p u v w))
          (labelsAt (witnessWords L W U K J d e g h p u v w))
          (flagsAt (witnessWords L W U K J d e g h p u v w)) ∧
        (eSuffixMass .odd (J / 2) 10 (columnSum e L) % 3 = 1 ↔
          wordSum (columnSum e L) 5 % 3 = (phase (t - 9) + 2) % 3))) := by
  have compare : ∀ (parity : CenterParity),
      (∀ cut, cut ≤ J / 2 + 1 →
        wordSum (columnSum e L) L =
          2 * wordSum (columnSum e L) cut +
            eSuffixMass parity (J / 2) cut (columnSum e L)) →
      ∀ alias : Direct196Nongrowth.KFourFourteenAliasNineTransfer.CompletedAliasNineAt
          (J / 2) parity
          (controlAt J (witnessWords L W U K J d e g h p u v w))
          (labelsAt (witnessWords L W U K J d e g h p u v w))
          (flagsAt (witnessWords L W U K J d e g h p u v w)),
        eSuffixMass parity (J / 2) 10 (columnSum e L) % 3 = 1 ↔
          wordSum (columnSum e L) 5 % 3 = (phase (t - 9) + 2) % 3 := by
    intro parity masses alias
    have room := alias.relative.domain.2
    have total := masses 10 (by omega)
    have added := alias.accumulated_pair_mass
    change 2 * columnSum e L 5 + 2 * columnSum e L 6 +
      2 * columnSum e L 7 + 2 * columnSum e L 8 +
      2 * columnSum e L 9 = 106 at added
    have cutMass : 2 * wordSum (columnSum e L) 10 =
        2 * wordSum (columnSum e L) 5 + 106 := by
      simp only [wordSum]
      omega
    have reduced := congrArg (fun x : Nat => x % 3) given.e_phase
    have massThree : wordSum (columnSum e L) L % 3 =
        (2 * phase (t - 9)) % 3 := by
      simpa only [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9)] using reduced
    omega
  refine ⟨given, ?_⟩
  rcases given.paired_e with even | odd
  · refine Or.inl ⟨even.1, ?_⟩
    intro alias
    exact ⟨alias, compare .even even.2.2 alias⟩
  · refine Or.inr ⟨odd.1, ?_⟩
    intro alias
    exact ⟨alias, compare .odd odd.2 alias⟩

/-- This is scalar affine freedom only. It supplies no NineCell, terminal,
word realization, clock, or actual196 witness. It shows why the joint
modular equations alone cannot replace the missing coupled-cell implication. -/
theorem scalar_joint_equations_allow_unit
    (phaseValue pairedPrefix centerTerm : Nat) (unit : phaseValue % 3 ≠ 0) :
    ∃ eRemainder wRemainder : Nat,
      (12 + eRemainder) % 9 = (2 * phaseValue) % 9 ∧
      (pairedPrefix + 10 * wRemainder + centerTerm) % 11 = 0 ∧
      (12 + eRemainder) % 3 ≠ 0 := by
  refine ⟨2 * phaseValue + 6, pairedPrefix + centerTerm, ?_, ?_, ?_⟩
  · omega
  · have exactMultiple :
        pairedPrefix + 10 * (pairedPrefix + centerTerm) + centerTerm =
          11 * (pairedPrefix + centerTerm) := by omega
    rw [exactMultiple]
    simp [Nat.mul_mod]
  · omega

/-- Whole original16 caller and the SAME selected u/v/w/J are retained.
The two modular hypotheses are conclusions of the original canonical rows,
not new caller guards. All four head12 modes and both centers remain. -/
theorem actual_original16_joint_transport
(t L : Nat) (d : Nat → Nat)
    (ht : 110 ≤ t) (hcan : Canonical (orbit 196 t) d L)
    (hfirst : ∀ u, u ≤ t → ¬ Palindrome (orbit 196 u))
    (hpal : Palindrome (orbit 196 (t + 1)))
    (W : Nat) (e g : Nat → Nat)
    (hzero : carry (columnSum d L) L = 0)
    (hlow : ∀ i, i < L → columnSum d L i ≤ 9)
    (hg : Canonical (orbit 196 (t - 4)) g W)
    (hcarry : carry (columnSum g W) W = 1)
    (hlater : ∀ u, t - 4 < u → u ≤ t → ∀ (f : Nat → Nat) (K : Nat),
      Canonical (orbit 196 u) f K → carry (columnSum f K) K = 0)
    (hentry : IncomingEntryProfiledRun t L 4 W d e g)
    (h p : Nat → Nat) (U K : Nat)
    (history : LargeSecondHistoryAt t L W e g h U)
    (terminal : LargeSecondTerminalAt (columnSum e L)
      (nextColumns (columnSum e L) L)
      (nextColumns (nextColumns (columnSum e L) L) L)
      (columnSum d L) L)
    (third : LargeSecondThirdAt L W U d e g h)
    (previous : LargeSecondEarlierAt t U h p K)
    (eleven : columnSum g W 1 = 11)
    (held : IncomingElevenTwelveHistoryAt t L W U K d e g h p)
    (endOne : carry (columnSum p K) K = 1) :
    IncomingElevenTwelveHistoryAt t L W U K d e g h p ∧
      ∃ (u v w : Nat → Nat) (J : Nat),
        SevenZeroNinePreviousAt t K p u ∧
        ThreeTenPreviousAt t K u v ∧
        columnSum v K 2 = 9 ∧ carry (columnSum v K) 3 = 1 ∧
        Agent124.Forward.Mem Agent124.FwdW3.fset
          (SevenColumnProjection.wordPrefix (columnSum u K) 3) ∧
        Agent124.Forward.Mem Agent124.FwdW3.fset
          (SevenColumnProjection.wordPrefix (columnSum v K) 3) ∧
        TwelveSevenSixteenPreviousAt t K v w J ∧
        JointActualAt t L W U K J d e g h p u v w := by
  obtain ⟨sameHeld, u, v, w, J, seven, three, vNine, vCarry,
    uMem, vMem, previousW, path, lateWidth, affine, nonzero⟩ :=
      actual_original16_affine_mass_transfer t L d ht hcan hfirst hpal W e g
        hzero hlow hg hcarry hlater hentry h p U K history terminal third
        previous eleven held endOne
  have original := held.original.original.original
  obtain ⟨_roomW, _roomL, _hNine, _gNine, eTwo, _gBackTwo, _gBackThree⟩ :=
    original.growing endOne
  have eOne : columnSum e L 1 = 3 := by
    rcases history.correlated with ten | elevenCase
    · have wrong := ten.1
      omega
    · exact elevenCase.2.2
  have eZero := terminal.heads.1
  have prefixMass : wordSum (columnSum e L) 3 = 6 := by
    simp only [wordSum]
    omega
  have canonicalE := (hentry.strong.four rfl).full.profiled.run.start
  exact ⟨sameHeld, u, v, w, J, seven, three, vNine, vCarry, uMem, vMem,
    previousW, joint_at_same_witness t L W U K J d e g h p u v w ht
      previousW path affine canonicalE lateWidth nonzero prefixMass⟩

end Direct196Nongrowth.KFourJointPhaseElevenTransport
