import P196.Actual196NongrowthAdjacency.SourceNineSeventeenFiveSixthRestriction

namespace SourceNineSeventeenFiveSixthRestrictionAudit
open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth
open Direct196Nongrowth.ThreeEntryIncomingAdjacent
open Direct196Nongrowth.ThreeEntryElevenReturnInterior

set_option autoImplicit false
set_option Elab.async false

macro "auditSeventeenFiveInterior[" n:ident "]" : term => do
  let supplier := `P196.Direct196Nongrowth.ThreeEntryElevenReturnInterior
  let owner := `Direct196Nongrowth.ThreeEntryElevenReturnInterior
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

macro "auditSeventeenFiveFuture[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.FreshFourteenCoupledFuturePorts
  let owner := `P196.Actual196NongrowthAdjacency.FreshFourteenCoupledFuturePorts
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

example
    (K W L : Nat) (S P R Q B : Nat → Nat)
    (rows : ReturnRows K W L S P R Q B)
    (event : ReturnInteriorAt K W S P R Q 2)
    (nine : S 2=9) (seventeen : S 3=17)
    (five : S 4=5) (small : S 5≤9) :
    (S 5=0 ∨ S 5=2) ∧ B 5=9 ∧ carry P (W-6)=1 ∧
    (S 5=0 → P 5=5 ∧ R 5=12 ∧ Q 5=4 ∧
      carry R (W-6)=0 ∧ carry Q (W-5)=0) ∧
    (S 5=2 → P 5=7 ∧ R 5=16 ∧ Q 5=13 ∧
      carry R (W-6)=1 ∧ carry Q (W-5)=1) := by
  exact P196.Actual196NongrowthAdjacency.SourceNineSeventeenFiveSixthRestriction.supplied_source_nine_seventeen_five_small_sixth K W L S P R Q B rows event nine seventeen five small

example (q : Nat → Nat) (L : Nat)
    (hq : ∀ i, i < L → q i ≤ 18) :
    ∀ i, i ≤ L → carry q i ≤ 1 := by
  exact DecimalDigits.carry_bounded q L hq

example (q : Nat → Nat) (L i : Nat)
    (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j)) :
    carry q (i + 1) = (q i + carry q i) / 10 ∧
    carry q (L - i) = (q i + carry q (L - 1 - i)) / 10 := by
  exact FoldedDecimal.folded_carry_transition q L i hi hs

example (K W : Nat) (S P : Nat → Nat)
    (admissible : Admissible K S) (width : K+1=W)
    (growing : carry S K=1)
    (mapped : ∀ j,j<W → nextColumns S K j=P j)
    (i : Nat) (positive : 0<i) (room : i<K) :
    P i=(S i+carry S i)%10+(S (i-1)+carry S (K-i))%10 := by
  exact auditSeventeenFiveInterior[growing_row] K W S P admissible width growing mapped i positive room

example (q : Nat → Nat) (L i : Nat)
    (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j))
    (hc : carry q L = 0) :
    nextColumns q L i =
      (q i + carry q i) % 10 + (q i + carry q (L - 1 - i)) % 10 := by
  exact FoldedDecimal.folded_emission_no_overflow q L i hi hs hc

example
    (K W L delta : Nat) (S P R Q B : Nat → Nat)
    (rows : ReturnRows K W L S P R Q B)
    (event : ReturnInteriorAt K W S P R Q 2)
    (deltaBit : delta≤1) (sourceNine : S 2=9)
    (deltaZero : delta=0 → 11≤S 3) (deltaOne : delta=1 → S 3=9) :
    P 2=17 ∧ carry P (W-3)=delta ∧ carry R (W-3)+delta=1 ∧
    R 2=14+delta ∧ Q 2=9+delta ∧
    (delta=1 → P 3=9 ∧ R 3=0 ∧ Q 3=1 ∧ carry R (W-4)=0) ∧
    (delta=0 → 15≤S 3 ∧ 4≤Q 3) := by
  exact auditSeventeenFiveFuture[return_nine_future_ports] K W L delta S P R Q B rows event deltaBit sourceNine deltaZero deltaOne

example (W : Nat) (q : Nat → Nat) (i : Nat)  :
    Direct196Nongrowth.ThreeEntryIncomingAdjacent.IncomingPairRestrictions W q i ↔
    ((q (i - 1) + q i + carry q i + carry q (W - i)) % 5 ≠ 3 ∧
  (q (i - 1) ≤ 8 → q i ≤ 8 →
    (q (i - 1) + q i) % 5 ≠ 3) ∧
  (q (i - 1) ≤ 8 → 10 ≤ q i →
    (q (i - 1) + q i) % 5 ≠ 2) ∧
  (10 ≤ q (i - 1) → q i ≤ 8 →
    (q (i - 1) + q i) % 5 ≠ 2) ∧
  (10 ≤ q (i - 1) → 10 ≤ q i →
    (q (i - 1) + q i) % 5 ≠ 1) ∧
  (q (i - 1) = 9 → q i = 9 →
    1 ≤ carry q i + carry q (W - i))) := Iff.rfl

example (K W L : Nat) (S P R Q B : Nat → Nat)  :
    Direct196Nongrowth.ThreeEntryElevenReturnInterior.ReturnRows K W L S P R Q B ↔
    (Admissible K S ∧ Admissible W P ∧ Admissible W R ∧
  Admissible W Q ∧ Admissible L B ∧ K+1=W ∧ W+1=L ∧
  carry S K=1 ∧ carry P W=0 ∧ carry R W=0 ∧ carry Q W=1 ∧
  carry B L=0 ∧
  (∀ j,j<W → nextColumns S K j=P j) ∧
  (∀ j,j<W → nextColumns P W j=R j) ∧
  (∀ j,j<W → nextColumns R W j=Q j) ∧
  (∀ j,j<L → nextColumns Q W j=B j) ∧
  S 0=11 ∧ S 1=7 ∧ P 0=2 ∧ P 1=9 ∧ R 0=5 ∧ R 1=9 ∧
  Q 0=11 ∧ Q 1=9 ∧ carry P (W-1)=1 ∧ carry R (W-1)=1 ∧
  (∀ j,j<L → DoubleLowGuard (B j)
    (carry B j+carry B (L-1-j))
    (carry (nextColumns B L) j+carry (nextColumns B L) (L-1-j))) ∧
  (∃ j,j<L ∧ 10≤B j) ∧
  (∀ j,0<j → j<W → IncomingPhysicalCell W L Q B j ∧
    IncomingPairRestrictions W Q j)) := Iff.rfl

example (K W : Nat) (S P R Q : Nat → Nat) (i : Nat)  :
    Direct196Nongrowth.ThreeEntryElevenReturnInterior.ReturnInteriorAt K W S P R Q i ↔
    (2≤i ∧ i<K ∧ 2*i+2<W ∧ i%2=0 ∧
  (∀ j,0<j → j<i → P j=9 ∧ R j=9 ∧ Q j=9) ∧
  (∀ j,0<j → j<i →
    (j%2=1 → S j=7 ∨ S j=16) ∧
    (j%2=0 → S j=2 ∨ S j=11)) ∧
  carry P i=0 ∧ carry P (W-i)=1 ∧
  carry R i=0 ∧ carry R (W-i)=1 ∧ carry Q i=1 ∧
  14≤P i ∧ P i≤17 ∧ 9≤R i ∧ Q i≤11 ∧
  carry P (W-1-i)≤1 ∧ carry R (W-1-i)≤1 ∧
  R i+20=2*P i+carry P (W-1-i) ∧
  Q i+10*(R i/10+1)=2*R i+carry R (W-1-i) ∧
  Q i≠3 ∧ Q i≠8 ∧
  (P i=15 → carry P (W-1-i)+carry R (W-1-i)≤1) ∧
  (P i=17 → 1≤carry P (W-1-i)+carry R (W-1-i) ∧
    S (i-1)=7 ∧ S i=9 ∧ carry S i=0 ∧
    carry S (i+1)=0 ∧ carry S (K-i)=1 ∧ carry S (K-1-i)=1)) := Iff.rfl

#check P196.Actual196NongrowthAdjacency.SourceNineSeventeenFiveSixthRestriction.supplied_source_nine_seventeen_five_small_sixth
#print axioms P196.Actual196NongrowthAdjacency.SourceNineSeventeenFiveSixthRestriction.supplied_source_nine_seventeen_five_small_sixth

macro "auditSeventeenFiveOwn[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.SourceNineSeventeenFiveSixthRestriction
  let owner := `P196.Actual196NongrowthAdjacency.SourceNineSeventeenFiveSixthRestriction
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

example
    (L : Nat) (B : Nat → Nat)
    (ad : Admissible L B) (room : 6≤L)
    (flat : carry B L=0) (zero : B 2=0) (four : B 3=4) (nine : B 4=9)
    (guarded : DoubleLowGuard (B 3)
      (carry B 3+carry B (L-1-3))
      (carry (nextColumns B L) 3+carry (nextColumns B L) (L-1-3))) :
    B 5=9 ∨ 14≤B 5 := by
  exact P196.Actual196NongrowthAdjacency.NongrowingZeroFourNineNextGuard.nongrowing_zero_four_nine_guard_fifth_gap L B ad room flat zero four nine guarded

example
    (K W L : Nat) (S P R Q B : Nat → Nat)
    (rows : ReturnRows K W L S P R Q B)
    (event : ReturnInteriorAt K W S P R Q 2)
    (nine : Q 2=9) (thirteen : Q 3=13) :
    B 4=9 ∧ (Q 4=5 ∨ Q 4=14) := by
  exact P196.Actual196NongrowthAdjacency.SourceNineSeventeenSixSmallSixthExclusion.supplied_return_terminal_thirteen_fourth_values K W L S P R Q B rows event nine thirteen

theorem literal_private_sixth_join
    (s sh shNext p phNext r rhNext q qh qhNext b : Nat)
    (small : s≤9) (sBit : shNext≤1)
    (pBit : phNext≤1) (rBit : rhNext≤1) (qBit : qhNext≤1)
    (sReverse : sh=(s+shNext)/10)
    (pMap : p=s+5+sh)
    (pReverse : 0=(p+phNext)/10)
    (rMap : r=(p+1)%10+(p+phNext)%10)
    (rReverse : 1=(r+rhNext)/10)
    (qMap : q=r%10+(r+rhNext)%10)
    (qReverse : qh=(q+qhNext)/10)
    (bMap : b=(q+1)%10+(14+qh)%10)
    (gap : b=9 ∨ 14≤b) :
    (s=0 ∨ s=2) ∧ b=9 ∧ phNext=1 ∧
    (s=0 → p=5 ∧ r=12 ∧ q=4 ∧ rhNext=0 ∧ qh=0) ∧
    (s=2 → p=7 ∧ r=16 ∧ q=13 ∧ rhNext=1 ∧ qh=1) := by
  exact auditSeventeenFiveOwn[sixth_join] s sh shNext p phNext r rhNext q qh qhNext b small sBit pBit rBit qBit sReverse pMap pReverse rMap rReverse qMap qReverse bMap gap

example
    (s sh shNext p phNext r rhNext q qh qhNext b : Nat)
    (small : s≤9) (sBit : shNext≤1)
    (pBit : phNext≤1) (rBit : rhNext≤1) (qBit : qhNext≤1)
    (sReverse : sh=(s+shNext)/10)
    (pMap : p=s+5+sh)
    (pReverse : 0=(p+phNext)/10)
    (rMap : r=(p+1)%10+(p+phNext)%10)
    (rReverse : 1=(r+rhNext)/10)
    (qMap : q=r%10+(r+rhNext)%10)
    (qReverse : qh=(q+qhNext)/10)
    (bMap : b=(q+1)%10+(14+qh)%10)
    (gap : b=9 ∨ 14≤b) :
    (s=0 ∨ s=2) ∧ b=9 ∧ phNext=1 ∧
    (s=0 → p=5 ∧ r=12 ∧ q=4 ∧ rhNext=0 ∧ qh=0) ∧
    (s=2 → p=7 ∧ r=16 ∧ q=13 ∧ rhNext=1 ∧ qh=1) := by
  exact literal_private_sixth_join s sh shNext p phNext r rhNext q qh qhNext b small sBit pBit rBit qBit sReverse pMap pReverse rMap rReverse qMap qReverse bMap gap

#check P196.Actual196NongrowthAdjacency.NongrowingZeroFourNineNextGuard.nongrowing_zero_four_nine_guard_fifth_gap
#print axioms P196.Actual196NongrowthAdjacency.NongrowingZeroFourNineNextGuard.nongrowing_zero_four_nine_guard_fifth_gap
#check P196.Actual196NongrowthAdjacency.SourceNineSeventeenSixSmallSixthExclusion.supplied_return_terminal_thirteen_fourth_values
#print axioms P196.Actual196NongrowthAdjacency.SourceNineSeventeenSixSmallSixthExclusion.supplied_return_terminal_thirteen_fourth_values
#check SourceNineSeventeenFiveSixthRestrictionAudit.literal_private_sixth_join
#print axioms SourceNineSeventeenFiveSixthRestrictionAudit.literal_private_sixth_join

end SourceNineSeventeenFiveSixthRestrictionAudit
