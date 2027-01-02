import P196.Actual196NongrowthAdjacency.SourceNineSeventeenThreeSixthRestriction
import P196.Actual196NongrowthAdjacency.NongrowingZeroFourNineNextGuard

set_option autoImplicit false

open DecimalDigits FoldedDecimal
open Direct196Nongrowth (DoubleLowGuard)

example
    (L : Nat) (B : Nat → Nat)
    (ad : Admissible L B) (room : 6≤L)
    (flat : carry B L=0) (zero : B 2=0) (four : B 3=4) (nine : B 4=9)
    (guarded : DoubleLowGuard (B 3)
      (carry B 3+carry B (L-1-3))
      (carry (nextColumns B L) 3+carry (nextColumns B L) (L-1-3))) :
    B 5=9 ∨ 14≤B 5 := by
  exact P196.Actual196NongrowthAdjacency.NongrowingZeroFourNineNextGuard.nongrowing_zero_four_nine_guard_fifth_gap L B ad room flat zero four nine guarded

#print axioms P196.Actual196NongrowthAdjacency.NongrowingZeroFourNineNextGuard.nongrowing_zero_four_nine_guard_fifth_gap


namespace NongrowingZeroFourNineCompleteAudit
open DecimalDigits FoldedDecimal Direct196Nongrowth
set_option autoImplicit false
set_option Elab.async false

example (q : Nat → Nat) (L : Nat)
    (hq : ∀ i, i < L → q i ≤ 18) :
    ∀ i, i ≤ L → carry q i ≤ 1 :=
  @DecimalDigits.carry_bounded q L hq

example (q : Nat → Nat) (L i : Nat)
    (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j)) :
    carry q (i + 1) = (q i + carry q i) / 10 ∧
    carry q (L - i) = (q i + carry q (L - 1 - i)) / 10 :=
  @FoldedDecimal.folded_carry_transition q L i hi hs

example (q : Nat → Nat) (L i : Nat)
    (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j))
    (hc : carry q L = 0) :
    nextColumns q L i =
      (q i + carry q i) % 10 + (q i + carry q (L - 1 - i)) % 10 :=
  @FoldedDecimal.folded_emission_no_overflow q L i hi hs hc

example (q : Nat → Nat) (L i : Nat)
    (hi : i < L) (hc : carry q L = 1) :
    nextColumns q L i =
      (q i + carry q i) % 10 + extended q L (L - i) :=
  @FoldedDecimal.folded_emission_overflow q L i hi hc

example (q : Nat → Nat) (L i : Nat)
    (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j)) :
    extended q L (L - (i + 1)) =
      (q i + carry q (L - 1 - i)) % 10 :=
  @FoldedDecimal.folded_delay_update q L i hi hs

example (q : Nat → Nat) (L : Nat) (ha : Admissible L q) :
    Admissible (nextWidth q L) (nextColumns q L) :=
  @NormalizationBridge.admissible_next q L ha

example (L : Nat) (q : Nat → Nat) :
    @FoldedDecimal.Admissible L q ↔
    (0 < L ∧ 0 < q 0 ∧ (∀ i, i < L → q i ≤ 18) ∧
  (∀ i, i < L → q i = q (L - 1 - i)) ∧
  (∀ i, i < L → i = L - 1 - i → q i % 2 = 0)) := Iff.rfl

example (q : Nat → Nat) (L : Nat) :
    @FoldedDecimal.nextWidth q L =
    (if carry q L = 0 then L else L + 1) := rfl

example (q : Nat → Nat) (L : Nat) (i : Nat) :
    @FoldedDecimal.nextColumns q L i =
    (if carry q L = 0 then columnSum (output q) L i
  else columnSum (extended q L) (L + 1) i) := rfl

example (q : Nat → Nat) (L i : Nat) :
    @DecimalDigits.extended q L i =
    (if i < L then output q i else carry q L) := rfl

example (a s t : Nat) :
    @Direct196Nongrowth.DoubleLowGuard a s t ↔
    (a % 5 = 0 ∨
  (a % 5 = 1 ∧ 2 * s + t ≤ 5) ∨
  (a % 5 = 2 ∧ s = 0 ∧ t ≤ 1) ∨
  (a % 5 = 4 ∧ (s = 2 ∨ (s = 1 ∧ 1 ≤ t)))) := Iff.rfl

example (q : Nat → Nat) : DecimalDigits.carry q 0=0 := rfl

example (q : Nat → Nat) (i : Nat) :
    DecimalDigits.carry q (i+1)=(q i+DecimalDigits.carry q i)/10 := rfl

end NongrowingZeroFourNineCompleteAudit

open DecimalDigits FoldedDecimal Direct196Nongrowth
open Direct196Nongrowth.ThreeEntryElevenReturnInterior

namespace SourceNineSeventeenThreeSixthRestrictionAudit
set_option autoImplicit false
set_option Elab.async false

macro "threeAuditInterior[" n:ident "]" : term => do
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Direct196Nongrowth.ThreeEntryElevenReturnInterior
    (`Direct196Nongrowth.ThreeEntryElevenReturnInterior ++ n.getId))).raw⟩

macro "threeAuditFuture[" n:ident "]" : term => do
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196NongrowthAdjacency.FreshFourteenCoupledFuturePorts
    (`P196.Actual196NongrowthAdjacency.FreshFourteenCoupledFuturePorts ++ n.getId))).raw⟩

macro "threeAuditCurrent[" n:ident "]" : term => do
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196NongrowthAdjacency.SourceNineSeventeenThreeSixthRestriction
    (`P196.Actual196NongrowthAdjacency.SourceNineSeventeenThreeSixthRestriction ++ n.getId))).raw⟩

theorem parent_carry_bounded (q : Nat → Nat) (L : Nat)
    (hq : ∀ i, i < L → q i ≤ 18) :
    ∀ i, i ≤ L → carry q i ≤ 1 := by
  exact DecimalDigits.carry_bounded q L hq

#print axioms SourceNineSeventeenThreeSixthRestrictionAudit.parent_carry_bounded

theorem parent_folded_carry_transition (q : Nat → Nat) (L i : Nat)
    (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j)) :
    carry q (i + 1) = (q i + carry q i) / 10 ∧
    carry q (L - i) = (q i + carry q (L - 1 - i)) / 10 := by
  exact FoldedDecimal.folded_carry_transition q L i hi hs

#print axioms SourceNineSeventeenThreeSixthRestrictionAudit.parent_folded_carry_transition

theorem parent_growing_row (K W : Nat) (S P : Nat → Nat)
    (admissible : Admissible K S) (width : K+1=W)
    (growing : carry S K=1)
    (mapped : ∀ j,j<W → nextColumns S K j=P j)
    (i : Nat) (positive : 0<i) (room : i<K) :
    P i=(S i+carry S i)%10+(S (i-1)+carry S (K-i))%10 := by
  exact threeAuditInterior[growing_row] K W S P admissible width growing mapped i positive room

#print axioms SourceNineSeventeenThreeSixthRestrictionAudit.parent_growing_row

theorem parent_folded_emission_no_overflow (q : Nat → Nat) (L i : Nat)
    (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j))
    (hc : carry q L = 0) :
    nextColumns q L i =
      (q i + carry q i) % 10 + (q i + carry q (L - 1 - i)) % 10 := by
  exact FoldedDecimal.folded_emission_no_overflow q L i hi hs hc

#print axioms SourceNineSeventeenThreeSixthRestrictionAudit.parent_folded_emission_no_overflow

theorem parent_return_nine_future_ports
    (K W L delta : Nat) (S P R Q B : Nat → Nat)
    (rows : ReturnRows K W L S P R Q B)
    (event : ReturnInteriorAt K W S P R Q 2)
    (deltaBit : delta≤1) (sourceNine : S 2=9)
    (deltaZero : delta=0 → 11≤S 3) (deltaOne : delta=1 → S 3=9) :
    P 2=17 ∧ carry P (W-3)=delta ∧ carry R (W-3)+delta=1 ∧
    R 2=14+delta ∧ Q 2=9+delta ∧
    (delta=1 → P 3=9 ∧ R 3=0 ∧ Q 3=1 ∧ carry R (W-4)=0) ∧
    (delta=0 → 15≤S 3 ∧ 4≤Q 3) := by
  exact threeAuditFuture[return_nine_future_ports] K W L delta S P R Q B rows event deltaBit sourceNine deltaZero deltaOne

#print axioms SourceNineSeventeenThreeSixthRestrictionAudit.parent_return_nine_future_ports

theorem parent_nongrowing_zero_four_nine_guard_fifth_gap
    (L : Nat) (B : Nat → Nat)
    (ad : Admissible L B) (room : 6≤L)
    (flat : carry B L=0) (zero : B 2=0) (four : B 3=4) (nine : B 4=9)
    (guarded : DoubleLowGuard (B 3)
      (carry B 3+carry B (L-1-3))
      (carry (nextColumns B L) 3+carry (nextColumns B L) (L-1-3))) :
    B 5=9 ∨ 14≤B 5 := by
  exact P196.Actual196NongrowthAdjacency.NongrowingZeroFourNineNextGuard.nongrowing_zero_four_nine_guard_fifth_gap L B ad room flat zero four nine guarded

#print axioms SourceNineSeventeenThreeSixthRestrictionAudit.parent_nongrowing_zero_four_nine_guard_fifth_gap

theorem parent_supplied_return_terminal_thirteen_fourth_values
    (K W L : Nat) (S P R Q B : Nat → Nat)
    (rows : ReturnRows K W L S P R Q B)
    (event : ReturnInteriorAt K W S P R Q 2)
    (nine : Q 2=9) (thirteen : Q 3=13) :
    B 4=9 ∧ (Q 4=5 ∨ Q 4=14) := by
  exact P196.Actual196NongrowthAdjacency.SourceNineSeventeenSixSmallSixthExclusion.supplied_return_terminal_thirteen_fourth_values K W L S P R Q B rows event nine thirteen

#print axioms SourceNineSeventeenThreeSixthRestrictionAudit.parent_supplied_return_terminal_thirteen_fourth_values

theorem current_sixth_join
    (s sh shNext p phNext r rhNext q qh qhNext b : Nat)
    (sBound : s≤18) (sBit : shNext≤1) (pBit : phNext≤1)
    (rBit : rhNext≤1) (qBit : qhNext≤1)
    (sReverse : sh=(s+shNext)/10)
    (pMap : p=s%10+3+sh)
    (pReverse : 0=(p+phNext)/10)
    (rMap : r=(p+1)%10+(p+phNext)%10)
    (rReverse : 0=(r+rhNext)/10)
    (qMap : q=r+(r+rhNext)%10)
    (qReverse : qh=(q+qhNext)/10)
    (bMap : b=q%10+(5+qh)%10)
    (gap : b=9 ∨ 14≤b) :
    ((p=4 ∧ (s=1 ∨ s=10)) ∨ (p=9 ∧ (s=6 ∨ s=15))) ∧
      r=9 ∧ q=18 ∧ b=14 ∧ phNext=0 ∧ rhNext=0 ∧ qh=1 := by
  exact threeAuditCurrent[sixth_join] s sh shNext p phNext r rhNext q qh qhNext b sBound sBit pBit rBit qBit sReverse pMap pReverse rMap rReverse qMap qReverse bMap gap

#print axioms SourceNineSeventeenThreeSixthRestrictionAudit.current_sixth_join

theorem current_large_seventh_impossible
    (p phNext r rhNext q qh qhNext b : Nat)
    (pLower : 5≤p) (pBit : phNext≤1)
    (rBit : rhNext≤1) (qBit : qhNext≤1)
    (pReverse : 0=(p+phNext)/10)
    (rMap : r=(p+1)%10+(p+phNext)%10)
    (rReverse : 0=(r+rhNext)/10)
    (qMap : q=r+(r+rhNext)%10)
    (qReverse : qh=(q+qhNext)/10)
    (bMap : b=(q+1)%10+(18+qh)%10)
    (notEighteen : b≠18) : False := by
  exact threeAuditCurrent[large_seventh_impossible] p phNext r rhNext q qh qhNext b pLower pBit rBit qBit pReverse rMap rReverse qMap qReverse bMap notEighteen

#print axioms SourceNineSeventeenThreeSixthRestrictionAudit.current_large_seventh_impossible

theorem current_supplied_source_nine_seventeen_three_sixth
    (K W L : Nat) (S P R Q B : Nat → Nat)
    (rows : ReturnRows K W L S P R Q B)
    (event : ReturnInteriorAt K W S P R Q 2)
    (nine : S 2=9) (seventeen : S 3=17) (three : S 4=3) :
    (S 5=1 ∨ S 5=10) ∧
      P 4=11 ∧ R 4=2 ∧ Q 3=13 ∧ Q 4=5 ∧ B 4=9 ∧
      carry P (W-5)=0 ∧ carry R (W-5)=0 ∧
      P 5=4 ∧ R 5=9 ∧ Q 5=18 ∧ B 5=14 ∧
      carry P (W-6)=0 ∧ carry R (W-6)=0 ∧ carry Q (W-5)=1 := by
  exact P196.Actual196NongrowthAdjacency.SourceNineSeventeenThreeSixthRestriction.supplied_source_nine_seventeen_three_sixth K W L S P R Q B rows event nine seventeen three

#print axioms SourceNineSeventeenThreeSixthRestrictionAudit.current_supplied_source_nine_seventeen_three_sixth

end SourceNineSeventeenThreeSixthRestrictionAudit
