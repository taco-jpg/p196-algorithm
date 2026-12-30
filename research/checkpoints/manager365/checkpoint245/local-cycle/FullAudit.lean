import P196.Direct196Nongrowth.KFourUnitFourZeroThirdBandDriftCore

open DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourUnitFourEarlierHighCore
open Direct196Nongrowth.KFourUnitFourGenuinePrefixCore
open Direct196Nongrowth.KFourUnitFourZeroThirdFirstResetCore
open Direct196Nongrowth.KFourUnitFourZeroThirdBandBalanceCore
open Direct196Nongrowth.KFourUnitFourZeroThirdBandDriftCore

set_option autoImplicit false
set_option Elab.async false

example : Type :=
  EarlierCut

example (sourceLow sourceBack : Nat) (prefix : PrefixCut) : EarlierCut :=
  EarlierCut.mk sourceLow sourceBack prefix

example (s t : EarlierCut) (source p q z y : Nat) : Prop :=
  EarlierEdge s t source p q z y

example (S P Q Z Y : Nat → Nat) (K i : Nat) : EarlierCut :=
  sameEarlierCut S P Q Z Y K i

example
    (S P Q Z Y A : Nat → Nat) (K m i : Nat)
    (hS : Admissible K S) (hSng : carry S K = 0)
    (hSP : ∀ r, r < K → nextColumns S K r = P r)
    (hRows : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 m)
    (hi3 : 3 ≤ i) (him : i < m) (hNine : A i = 9) :
    EarlierEdge (sameEarlierCut S P Q Z Y K i)
      (sameEarlierCut S P Q Z Y K (i + 1))
      (S i) (P i) (Q i) (Z i) (Y i) :=
  same_earlier_edge S P Q Z Y A K m i hS hSng hSP hRows hFirst hi3 him hNine

example (s t : EarlierCut) : Nat :=
  localForwardPotential s t

example (s t : EarlierCut) : Nat :=
  localBackwardPotential s t

example (s t : EarlierCut) : Int :=
  localSignedPotential s t

example (S P Q Z Y : Nat → Nat) (K i : Nat) : Int :=
  signedPotential S P Q Z Y K i

example
    (S P Q Z Y : Nat → Nat) (K i : Nat) :
    localForwardPotential (sameEarlierCut S P Q Z Y K (i - 1))
        (sameEarlierCut S P Q Z Y K i) = forwardPotential S Q Z Y i ∧
      localBackwardPotential (sameEarlierCut S P Q Z Y K (i - 1))
        (sameEarlierCut S P Q Z Y K i) = backwardPotential S P Q Z Y K i :=
  same_local_potentials S P Q Z Y K i

example
    (S P Q Z Y A : Nat → Nat) (K i : Nat)
    (h : EarlierBandEquation S P Q Z Y A K i) :
    16 * ((S i : Int) + (S (i - 1) : Int)) - (A i : Int) -
        9 * ((forwardPotential S Q Z Y i : Int) +
          (backwardPotential S P Q Z Y K i : Int)) =
      signedPotential S P Q Z Y K (i + 1) -
        signedPotential S P Q Z Y K i :=
  signed_balance S P Q Z Y A K i h

example
    (s t u : EarlierCut) (sp pp qp zp yp source p q z y : Nat)
    (hPrev : EarlierEdge s t sp pp qp zp yp)
    (hNow : EarlierEdge t u source p q z y) :
    9 + 10 * (localForwardPotential t u + localBackwardPotential s t) =
      16 * (source + sp) + localForwardPotential s t +
        localBackwardPotential t u :=
  local_compressed_balance s t u sp pp qp zp yp source p q z y hPrev hNow

example (i : Fin 10) : EarlierCut :=
  witnessCut i

example :
    PrefixInvariant (witnessCut 0).prefix ∧
    PrefixInvariant (witnessCut 1).prefix ∧
    PrefixInvariant (witnessCut 2).prefix ∧
    PrefixInvariant (witnessCut 3).prefix ∧
    PrefixInvariant (witnessCut 4).prefix ∧
    PrefixInvariant (witnessCut 5).prefix ∧
    PrefixInvariant (witnessCut 6).prefix ∧
    PrefixInvariant (witnessCut 7).prefix ∧
    PrefixInvariant (witnessCut 8).prefix ∧
    PrefixInvariant (witnessCut 9).prefix :=
  witness_prefix_invariants

example (i : Fin 10) :
    PrefixBounded (witnessCut i).prefix ∧
      PrefixSafe (witnessCut i).prefix ∧
      (witnessCut i).prefix.previousQ % 2 = 0 ∧
      (witnessCut i).prefix.previousQ ≠ 9 ∧
      (witnessCut i).prefix.pBack = 0 :=
  witness_even_safe i

example :
    EarlierEdge (witnessCut 0) (witnessCut 1) 4 9 18 9 9 ∧
    EarlierEdge (witnessCut 1) (witnessCut 2) 10 0 0 9 9 ∧
    EarlierEdge (witnessCut 2) (witnessCut 3) 4 9 18 9 9 ∧
    EarlierEdge (witnessCut 3) (witnessCut 0) 0 0 0 9 9 :=
  four_cycle

example :
    EarlierEdge (witnessCut 4) (witnessCut 5) 0 2 4 4 9 ∧
    EarlierEdge (witnessCut 5) (witnessCut 2) 10 0 0 4 9 ∧
    (witnessCut 4).sourceLow = 1 ∧
    (witnessCut 4).sourceBack = 0 ∧
    (witnessCut 5).sourceLow = 0 ∧
    (witnessCut 5).sourceBack = 1 ∧
    2 = 2 * 0 + 1 + 1 :=
  reset_delta_one_prelude

example :
    EarlierEdge (witnessCut 6) (witnessCut 7) 4 9 18 9 9 ∧
    EarlierEdge (witnessCut 7) (witnessCut 8) 0 0 0 9 9 ∧
    EarlierEdge (witnessCut 8) (witnessCut 9) 1 2 4 4 9 ∧
    EarlierEdge (witnessCut 9) (witnessCut 0) 0 0 0 4 9 ∧
    (witnessCut 6).sourceLow = 1 ∧
    (witnessCut 6).sourceBack = 0 ∧
    (witnessCut 7).sourceLow = 0 ∧
    (witnessCut 7).sourceBack = 0 ∧
    9 = 2 * 4 + 1 + 0 :=
  reset_delta_zero_prelude

example :
    localSignedPotential (witnessCut 3) (witnessCut 0) = -3 ∧
    localSignedPotential (witnessCut 0) (witnessCut 1) = 25 ∧
    localSignedPotential (witnessCut 1) (witnessCut 2) = 69 ∧
    localSignedPotential (witnessCut 2) (witnessCut 3) = 113 :=
  cycle_signed_values

example :
    localSignedPotential (witnessCut 0) (witnessCut 1) -
        localSignedPotential (witnessCut 3) (witnessCut 0) = 28 ∧
    localSignedPotential (witnessCut 1) (witnessCut 2) -
        localSignedPotential (witnessCut 0) (witnessCut 1) = 44 ∧
    localSignedPotential (witnessCut 2) (witnessCut 3) -
        localSignedPotential (witnessCut 1) (witnessCut 2) = 44 ∧
    localSignedPotential (witnessCut 3) (witnessCut 0) -
        localSignedPotential (witnessCut 2) (witnessCut 3) = -116 ∧
    (28 : Int) + 44 + 44 - 116 = 0 :=
  cycle_signed_drifts

example (rank : EarlierCut → EarlierCut → Int) :
    ¬ (rank (witnessCut 3) (witnessCut 0) < rank (witnessCut 0) (witnessCut 1) ∧
      rank (witnessCut 0) (witnessCut 1) < rank (witnessCut 1) (witnessCut 2) ∧
      rank (witnessCut 1) (witnessCut 2) < rank (witnessCut 2) (witnessCut 3) ∧
      rank (witnessCut 2) (witnessCut 3) < rank (witnessCut 3) (witnessCut 0)) :=
  no_strict_phase_rank rank

#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdBandDriftCore.EarlierCut
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdBandDriftCore.EarlierCut.mk
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdBandDriftCore.EarlierEdge
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdBandDriftCore.sameEarlierCut
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdBandDriftCore.same_earlier_edge
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdBandDriftCore.localForwardPotential
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdBandDriftCore.localBackwardPotential
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdBandDriftCore.localSignedPotential
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdBandDriftCore.signedPotential
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdBandDriftCore.same_local_potentials
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdBandDriftCore.signed_balance
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdBandDriftCore.local_compressed_balance
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdBandDriftCore.witnessCut
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdBandDriftCore.witness_prefix_invariants
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdBandDriftCore.witness_even_safe
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdBandDriftCore.four_cycle
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdBandDriftCore.reset_delta_one_prelude
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdBandDriftCore.reset_delta_zero_prelude
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdBandDriftCore.cycle_signed_values
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdBandDriftCore.cycle_signed_drifts
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdBandDriftCore.no_strict_phase_rank
