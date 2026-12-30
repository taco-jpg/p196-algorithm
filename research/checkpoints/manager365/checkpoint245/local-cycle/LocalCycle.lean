import P196.Direct196Nongrowth.KFourUnitFourGenuinePrefixCore
import P196.Direct196Nongrowth.KFourUnitFourZeroThirdBandBalanceCore

/-!
A fixed local cycle for the existing genuine-prefix relation with the
actual S-preimage carry equations added. No certificate closure is rerun.
The witness is local/raw: it does not supply a finite symmetric word,
canonical digits, a departure endpoint, final_low or actual196 history.
SOURCE_ONLY_UNCOMPILED.
-/
namespace Direct196Nongrowth.KFourUnitFourZeroThirdBandDriftCore

open DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourUnitFourEarlierHighCore
open Direct196Nongrowth.KFourUnitFourGenuinePrefixCore
open Direct196Nongrowth.KFourUnitFourZeroThirdFirstResetCore
open Direct196Nongrowth.KFourUnitFourZeroThirdBandBalanceCore

set_option autoImplicit false
set_option Elab.async false

structure EarlierCut where
  sourceLow : Nat
  sourceBack : Nat
  prefix : PrefixCut
deriving DecidableEq

/-- PrefixEdge is reused literally. The extra three equalities are
the two true source carry transitions and the nongrowing S-to-P map. -/
def EarlierEdge (s t : EarlierCut) (source p q z y : Nat) : Prop :=
  PrefixEdge s.prefix t.prefix p q z y ∧
    source ≤ 18 ∧ s.sourceLow ≤ 1 ∧ s.sourceBack ≤ 1 ∧
    t.sourceLow ≤ 1 ∧ t.sourceBack ≤ 1 ∧
    t.sourceLow = (source + s.sourceLow) / 10 ∧
    s.sourceBack = (source + t.sourceBack) / 10 ∧
    p + 10 * (t.sourceLow + s.sourceBack) =
      2 * source + s.sourceLow + t.sourceBack

def sameEarlierCut (S P Q Z Y : Nat → Nat) (K i : Nat) : EarlierCut :=
  ⟨carry S i, backCarry S K i, samePrefixCut P Q Z Y K i⟩

/-- This bridge retains S/P/Q width K and Z/Y width K+1. It applies
only to an actual A-nine cell before the SAME first high. -/
theorem same_earlier_edge
    (S P Q Z Y A : Nat → Nat) (K m i : Nat)
    (hS : Admissible K S) (hSng : carry S K = 0)
    (hSP : ∀ r, r < K → nextColumns S K r = P r)
    (hRows : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 m)
    (hi3 : 3 ≤ i) (him : i < m) (hNine : A i = 9) :
    EarlierEdge (sameEarlierCut S P Q Z Y K i)
      (sameEarlierCut S P Q Z Y K (i + 1))
      (S i) (P i) (Q i) (Z i) (Y i) := by
  have hiK : i < K := Nat.lt_trans him hFirst.valid
  have hp := same_prefix_edge P Q Z Y A K i hRows (by omega) hiK
    (hFirst.low_carries i (by omega))
    (hFirst.low_carries (i + 1) (by omega))
    (hFirst.before i him) hNine
  have cb := carry_bounded S K hS.2.2.1
  have tr := folded_carry_transition S K i hiK hS.2.2.2.1
  have hs := next_column_no_overflow S K i hiK hS.2.2.2.1 hSng
  rw [hSP i hiK] at hs
  have ix : K - (i + 1) = K - 1 - i := by omega
  refine ⟨hp, hS.2.2.1 i hiK,
    cb i (by omega), cb (K - i) (by omega),
    cb (i + 1) (by omega), cb (K - (i + 1)) (by omega),
    tr.1, ?_, ?_⟩
  · simpa only [sameEarlierCut, backCarry, ix] using tr.2
  · simpa only [sameEarlierCut, backCarry, ix] using hs

def localForwardPotential (s t : EarlierCut) : Nat :=
  8 * (t.sourceLow + s.sourceLow) +
    4 * t.prefix.qLow + 2 * t.prefix.zLow + t.prefix.yLow

def localBackwardPotential (s t : EarlierCut) : Nat :=
  8 * (t.sourceBack + s.sourceBack) +
    4 * (t.prefix.pBack + s.prefix.pBack) +
    4 * s.prefix.qBack + 2 * t.prefix.zBack + t.prefix.yBack

def localSignedPotential (s t : EarlierCut) : Int :=
  10 * (localForwardPotential s t : Int) -
    (localBackwardPotential s t : Int)

def signedPotential (S P Q Z Y : Nat → Nat) (K i : Nat) : Int :=
  10 * (forwardPotential S Q Z Y i : Int) -
    (backwardPotential S P Q Z Y K i : Int)

theorem same_local_potentials
    (S P Q Z Y : Nat → Nat) (K i : Nat) :
    localForwardPotential (sameEarlierCut S P Q Z Y K (i - 1))
        (sameEarlierCut S P Q Z Y K i) = forwardPotential S Q Z Y i ∧
      localBackwardPotential (sameEarlierCut S P Q Z Y K (i - 1))
        (sameEarlierCut S P Q Z Y K i) = backwardPotential S P Q Z Y K i := by
  constructor <;> rfl

/-- The exact signed defect is a potential difference, not a positive drift. -/
theorem signed_balance
    (S P Q Z Y A : Nat → Nat) (K i : Nat)
    (h : EarlierBandEquation S P Q Z Y A K i) :
    16 * ((S i : Int) + (S (i - 1) : Int)) - (A i : Int) -
        9 * ((forwardPotential S Q Z Y i : Int) +
          (backwardPotential S P Q Z Y K i : Int)) =
      signedPotential S P Q Z Y K (i + 1) -
        signedPotential S P Q Z Y K i := by
  have hc := compressed_balance S P Q Z Y A K i h
  unfold signedPotential
  omega

/-- Two consecutive lifted edges give precisely the seven weighted
row equations used by the interval balance, with no free delayed Q bit. -/
theorem local_compressed_balance
    (s t u : EarlierCut) (sp pp qp zp yp source p q z y : Nat)
    (hPrev : EarlierEdge s t sp pp qp zp yp)
    (hNow : EarlierEdge t u source p q z y) :
    9 + 10 * (localForwardPotential t u + localBackwardPotential s t) =
      16 * (source + sp) + localForwardPotential s t +
        localBackwardPotential t u := by
  rcases hPrev with ⟨hpPrev, _hsp, _hsl, _hsb, _htl, _htb, _hslStep,
    _hsbStep, ePrev⟩
  rcases hNow with ⟨hpNow, _hs, _htl', _htb', _hul, _hub, _htlStep,
    _htbStep, eNow⟩
  rcases hpPrev with ⟨_hsBound, _htBound, _hpp, _hqp, _hzp, _hyp,
    _hSafePrev, hPreviousQ, _hpBackPrev, _hqLowPrev, hqBackPrev,
    _hzLowPrev, _hzBackPrev, _hyLowPrev, _hyBackPrev,
    ePQPrev, _eQZPrev, _eZYPrev, _eYAPrev⟩
  rcases hpNow with ⟨_htBound', _huBound, _hp, _hq, _hz, _hy,
    _hSafeNow, _hCurrentQ, _hpBackNow, _hqLowNow, _hqBackNow,
    _hzLowNow, _hzBackNow, _hyLowNow, _hyBackNow,
    ePQNow, eQZNow, eZYNow, eYANow⟩
  rw [hPreviousQ, ← hqBackPrev] at eQZNow
  unfold localForwardPotential localBackwardPotential
  omega

/-- Four cycle cuts followed by the six cuts in the two reset preludes.
The prefix records are literal entries14,22,14,22,0,2,1,11,0,2 of the
already supplied certificate. No closure search is performed here. -/
def witnessCut (i : Fin 10) : EarlierCut :=
  match i.val with
  | 0 => ⟨0, 0, ⟨0, 0, 0, 1, 0, 1, 0, 1⟩⟩
  | 1 => ⟨0, 1, ⟨18, 0, 1, 0, 0, 1, 0, 1⟩⟩
  | 2 => ⟨1, 0, ⟨0, 0, 0, 1, 0, 1, 0, 1⟩⟩
  | 3 => ⟨0, 0, ⟨18, 0, 1, 0, 0, 1, 0, 1⟩⟩
  | 4 => ⟨1, 0, ⟨0, 0, 0, 0, 1, 0, 0, 1⟩⟩
  | 5 => ⟨0, 1, ⟨4, 0, 0, 0, 0, 0, 0, 1⟩⟩
  | 6 => ⟨1, 0, ⟨0, 0, 0, 1, 1, 0, 0, 1⟩⟩
  | 7 => ⟨0, 0, ⟨18, 0, 1, 0, 1, 0, 0, 1⟩⟩
  | 8 => ⟨0, 0, ⟨0, 0, 0, 0, 1, 0, 0, 1⟩⟩
  | 9 => ⟨0, 0, ⟨4, 0, 0, 0, 0, 0, 0, 1⟩⟩
  | _ => ⟨0, 0, ⟨0, 0, 0, 1, 0, 1, 0, 1⟩⟩

theorem witness_prefix_invariants :
    PrefixInvariant (witnessCut 0).prefix ∧
    PrefixInvariant (witnessCut 1).prefix ∧
    PrefixInvariant (witnessCut 2).prefix ∧
    PrefixInvariant (witnessCut 3).prefix ∧
    PrefixInvariant (witnessCut 4).prefix ∧
    PrefixInvariant (witnessCut 5).prefix ∧
    PrefixInvariant (witnessCut 6).prefix ∧
    PrefixInvariant (witnessCut 7).prefix ∧
    PrefixInvariant (witnessCut 8).prefix ∧
    PrefixInvariant (witnessCut 9).prefix := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨⟨14, by decide⟩, rfl⟩
  · exact ⟨⟨22, by decide⟩, rfl⟩
  · exact ⟨⟨14, by decide⟩, rfl⟩
  · exact ⟨⟨22, by decide⟩, rfl⟩
  · exact ⟨⟨0, by decide⟩, rfl⟩
  · exact ⟨⟨2, by decide⟩, rfl⟩
  · exact ⟨⟨1, by decide⟩, rfl⟩
  · exact ⟨⟨11, by decide⟩, rfl⟩
  · exact ⟨⟨0, by decide⟩, rfl⟩
  · exact ⟨⟨2, by decide⟩, rfl⟩

theorem witness_even_safe :
    ∀ i : Fin 10, PrefixBounded (witnessCut i).prefix ∧
      PrefixSafe (witnessCut i).prefix ∧
      (witnessCut i).prefix.previousQ % 2 = 0 ∧
      (witnessCut i).prefix.previousQ ≠ 9 ∧
      (witnessCut i).prefix.pBack = 0 := by
  unfold PrefixBounded PrefixSafe witnessCut
  decide +kernel

theorem four_cycle :
    EarlierEdge (witnessCut 0) (witnessCut 1) 4 9 18 9 9 ∧
    EarlierEdge (witnessCut 1) (witnessCut 2) 10 0 0 9 9 ∧
    EarlierEdge (witnessCut 2) (witnessCut 3) 4 9 18 9 9 ∧
    EarlierEdge (witnessCut 3) (witnessCut 0) 0 0 0 9 9 := by
  unfold EarlierEdge PrefixEdge PrefixBounded PrefixSafe witnessCut
  decide +kernel

/-- At column3: S=0, P=2 and reflected source carry at4 equals1. -/
theorem reset_delta_one_prelude :
    EarlierEdge (witnessCut 4) (witnessCut 5) 0 2 4 4 9 ∧
    EarlierEdge (witnessCut 5) (witnessCut 2) 10 0 0 4 9 ∧
    (witnessCut 4).sourceLow = 1 ∧
    (witnessCut 4).sourceBack = 0 ∧
    (witnessCut 5).sourceLow = 0 ∧
    (witnessCut 5).sourceBack = 1 ∧
    2 = 2 * 0 + 1 + 1 := by
  unfold EarlierEdge PrefixEdge PrefixBounded PrefixSafe witnessCut
  decide +kernel

/-- At column3: S=4, P=9 and reflected source carry at4 equals0. -/
theorem reset_delta_zero_prelude :
    EarlierEdge (witnessCut 6) (witnessCut 7) 4 9 18 9 9 ∧
    EarlierEdge (witnessCut 7) (witnessCut 8) 0 0 0 9 9 ∧
    EarlierEdge (witnessCut 8) (witnessCut 9) 1 2 4 4 9 ∧
    EarlierEdge (witnessCut 9) (witnessCut 0) 0 0 0 4 9 ∧
    (witnessCut 6).sourceLow = 1 ∧
    (witnessCut 6).sourceBack = 0 ∧
    (witnessCut 7).sourceLow = 0 ∧
    (witnessCut 7).sourceBack = 0 ∧
    9 = 2 * 4 + 1 + 0 := by
  unfold EarlierEdge PrefixEdge PrefixBounded PrefixSafe witnessCut
  decide +kernel

theorem cycle_signed_values :
    localSignedPotential (witnessCut 3) (witnessCut 0) = -3 ∧
    localSignedPotential (witnessCut 0) (witnessCut 1) = 25 ∧
    localSignedPotential (witnessCut 1) (witnessCut 2) = 69 ∧
    localSignedPotential (witnessCut 2) (witnessCut 3) = 113 := by
  unfold localSignedPotential localForwardPotential localBackwardPotential witnessCut
  decide +kernel

/-- The local cycle contains positive and negative increments, with total0. -/
theorem cycle_signed_drifts :
    localSignedPotential (witnessCut 0) (witnessCut 1) -
        localSignedPotential (witnessCut 3) (witnessCut 0) = 28 ∧
    localSignedPotential (witnessCut 1) (witnessCut 2) -
        localSignedPotential (witnessCut 0) (witnessCut 1) = 44 ∧
    localSignedPotential (witnessCut 2) (witnessCut 3) -
        localSignedPotential (witnessCut 1) (witnessCut 2) = 44 ∧
    localSignedPotential (witnessCut 3) (witnessCut 0) -
        localSignedPotential (witnessCut 2) (witnessCut 3) = -116 ∧
    (28 : Int) + 44 + 44 - 116 = 0 := by
  rcases cycle_signed_values with ⟨h0, h1, h2, h3⟩
  refine ⟨by omega, by omega, by omega, by omega, by decide⟩

/-- No strictly increasing rank on these closed phase pairs exists.
This statement concerns the exhibited local cycle, not actual orbit reachability. -/
theorem no_strict_phase_rank (rank : EarlierCut → EarlierCut → Int) :
    ¬ (rank (witnessCut 3) (witnessCut 0) < rank (witnessCut 0) (witnessCut 1) ∧
      rank (witnessCut 0) (witnessCut 1) < rank (witnessCut 1) (witnessCut 2) ∧
      rank (witnessCut 1) (witnessCut 2) < rank (witnessCut 2) (witnessCut 3) ∧
      rank (witnessCut 2) (witnessCut 3) < rank (witnessCut 3) (witnessCut 0)) := by
  rintro ⟨h01, h12, h23, h30⟩
  omega

#print axioms EarlierCut
#print axioms EarlierCut.mk
#print axioms EarlierEdge
#print axioms sameEarlierCut
#print axioms same_earlier_edge
#print axioms localForwardPotential
#print axioms localBackwardPotential
#print axioms localSignedPotential
#print axioms signedPotential
#print axioms same_local_potentials
#print axioms signed_balance
#print axioms local_compressed_balance
#print axioms witnessCut
#print axioms witness_prefix_invariants
#print axioms witness_even_safe
#print axioms four_cycle
#print axioms reset_delta_one_prelude
#print axioms reset_delta_zero_prelude
#print axioms cycle_signed_values
#print axioms cycle_signed_drifts
#print axioms no_strict_phase_rank

end Direct196Nongrowth.KFourUnitFourZeroThirdBandDriftCore
