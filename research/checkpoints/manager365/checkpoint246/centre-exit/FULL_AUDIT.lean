import P196.Direct196Nongrowth.KFourUnitFourZeroThirdBandExitCore

open DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourUnitFourEarlierHighCore
open Direct196Nongrowth.KFourUnitFourGenuinePrefixCore
open Direct196Nongrowth.KFourUnitFourZeroThirdBandDriftCore
open Direct196Nongrowth.KFourUnitFourZeroThirdBandCentreCore
open Direct196Nongrowth.KFourUnitFourZeroThirdBandExitCore

set_option autoImplicit false
set_option Elab.async false

example (Y : Nat → Nat) (L a r : Nat) : Prop :=
  FirstYHighAfter Y L a r

example (Y : Nat → Nat) (L a r : Nat)
    (start : a ≤ r) (valid : r < L) (half : 2 * r < L) (large : 10 ≤ Y r)
    (before : ∀ i, a ≤ i → i < r → Y i = 9)
    (cuts : ∀ i, a ≤ i → i ≤ r → carry Y i = 0 ∧ backCarry Y L i = 1)
    (next_low : carry Y (r + 1) = 1)
    (inner_back : backCarry Y L (r + 1) ≤ 1) : FirstYHighAfter Y L a r :=
  @FirstYHighAfter.mk Y L a r start valid half large before cuts next_low inner_back

example (P Q Z Y A : Nat → Nat) (K r : Nat) :
    PreHighColumn P Q Z Y A K r ↔
    (P r ≤ 9 ∧ carry P r = 0 ∧ carry P (r + 1) = 0 ∧
  Q r + 10 * backCarry P K r =
    2 * P r + backCarry P K (r + 1) ∧
  Z r + 10 * (carry Q (r + 1) + backCarry Q K (r - 1)) =
    Q r + Q (r - 1) + carry Q r + backCarry Q K r ∧
  Y r + 10 * (carry Z (r + 1) + backCarry Z (K + 1) r) =
    2 * Z r + carry Z r + backCarry Z (K + 1) (r + 1) ∧
  A r + 10 * (carry Y (r + 1) + backCarry Y (K + 1) r) =
    2 * Y r + carry Y r + backCarry Y (K + 1) (r + 1)) := Iff.rfl

example (Y : Nat → Nat) (L a : Nat)
    (hY : Admissible L Y) (hRoom : 2 * a ≤ L)
    (hLow : carry Y a = 0) (hBack : backCarry Y L a = 1) :
    ∃ r, FirstYHighAfter Y L a r :=
  first_y_high_exists Y L a hY hRoom hLow hBack

example (P Q Z Y A : Nat → Nat) (K j r : Nat)
    (hRows : FourStepRows P Q Z Y A K)
    (hj : 3 ≤ j) (hjK : j < K + 1)
    (hExit : FirstYHighAfter Y (K + 1) 3 r) (hAj : A j ≤ 8) :
    r ≤ j :=
  first_y_exit_le_departure P Q Z Y A K j r hRows hj hjK hExit hAj

example (P Q Z Y A : Nat → Nat) (K m r : Nat)
    (hRows : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 m) (hr3 : 3 ≤ r) (hrm : r < m) :
    PreHighColumn P Q Z Y A K r :=
  pre_high_column P Q Z Y A K m r hRows hFirst hr3 hrm

example (P Q Z Y A : Nat → Nat) (K a r : Nat)
    (hRows : FourStepRows P Q Z Y A K)
    (hExit : FirstYHighAfter Y (K + 1) a r) :
    A r + 20 = 2 * Y r + backCarry Y (K + 1) (r + 1) :=
  first_exit_YA_balance P Q Z Y A K a r hRows hExit

example (P Q Z Y A : Nat → Nat) (K m j : Nat)
    (hRows : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 m)
    (hInitial : PrefixInitial P Q Z Y K 3)
    (hj : 3 ≤ j) (hBand : ∀ i, 3 ≤ i → i < j → A i = 9)
    (hAj : A j ≤ 8) (hjm : j < m) :
    ∃ r, r ≤ j ∧ r < m ∧ FirstYHighAfter Y (K + 1) 3 r ∧
      PreHighColumn P Q Z Y A K r ∧
      (r < j → Y r = 14 ∧ backCarry Y (K + 1) (r + 1) = 1) ∧
      (r = j → Y j ≤ 14 ∧
        A j + 20 = 2 * Y j + backCarry Y (K + 1) (j + 1) ∧
        (Y j = 14 → A j = 8 ∧ backCarry Y (K + 1) (j + 1) = 0)) :=
  earliest_y_exit_before_departure P Q Z Y A K m j hRows hFirst hInitial hj hBand hAj hjm

example : localExitCut = (⟨1, 0, ⟨8, 0, 0, 0, 1, 0, 1, 1⟩⟩ : EarlierCut) := rfl

example :
    EarlierEdge (witnessCut 1) localExitCut 12 4 8 17 14 ∧
    PrefixInvariant localExitCut.prefix ∧
    localExitCut.prefix.yLow = 1 ∧ localExitCut.prefix.yBack = 1 :=
  local_predeparture_exit

#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdBandExitCore.FirstYHighAfter
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdBandExitCore.FirstYHighAfter.mk
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdBandExitCore.PreHighColumn
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdBandExitCore.first_y_high_exists
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdBandExitCore.first_y_exit_le_departure
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdBandExitCore.pre_high_column
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdBandExitCore.first_exit_YA_balance
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdBandExitCore.earliest_y_exit_before_departure
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdBandExitCore.localExitCut
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdBandExitCore.local_predeparture_exit
