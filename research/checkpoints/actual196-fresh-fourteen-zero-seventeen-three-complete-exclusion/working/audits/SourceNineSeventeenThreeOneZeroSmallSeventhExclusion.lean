import P196.Actual196NongrowthAdjacency.SourceNineSeventeenThreeOneZeroSmallSeventhExclusion

set_option autoImplicit false
set_option Elab.async false
open DecimalDigits FoldedDecimal SevenColumnProjection Direct196Nongrowth
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.ThreeEntryElevenReturnInterior
open P196.Actual196NongrowthAdjacency.FreshFourteenSmallFourthPorts

example
    (K W L : Nat) (S P R Q B : Nat → Nat)
    (rows : ReturnRows K W L S P R Q B)
    (event : ReturnInteriorAt K W S P R Q 2)
    (nine : S 2=9) (seventeen : S 3=17) (three : S 4=3)
    (one : S 5=1) (zeroSix : S 6=0) (smallSeven : S 7≤3) : False :=
  @P196.Actual196NongrowthAdjacency.SourceNineSeventeenThreeOneZeroSmallSeventhExclusion.supplied_source_nine_seventeen_three_one_zero_small_seventh_impossible K W L S P R Q B rows event nine seventeen three one zeroSix smallSeven

#print axioms P196.Actual196NongrowthAdjacency.SourceNineSeventeenThreeOneZeroSmallSeventhExclusion.supplied_source_nine_seventeen_three_one_zero_small_seventh_impossible

example
    (K W L : Nat) (S P R Q B : Nat → Nat)
    (rows : ReturnRows K W L S P R Q B)
    (event : ReturnInteriorAt K W S P R Q 2)
    (nine : S 2=9) (seventeen : S 3=17) (three : S 4=3) :
    (S 5=1 ∨ S 5=10) ∧
      P 4=11 ∧ R 4=2 ∧ Q 3=13 ∧ Q 4=5 ∧ B 4=9 ∧
      carry P (W-5)=0 ∧ carry R (W-5)=0 ∧
      P 5=4 ∧ R 5=9 ∧ Q 5=18 ∧ B 5=14 ∧
      carry P (W-6)=0 ∧ carry R (W-6)=0 ∧ carry Q (W-5)=1 :=
  @P196.Actual196NongrowthAdjacency.SourceNineSeventeenThreeSixthRestriction.supplied_source_nine_seventeen_three_sixth K W L S P R Q B rows event nine seventeen three

#print axioms P196.Actual196NongrowthAdjacency.SourceNineSeventeenThreeSixthRestriction.supplied_source_nine_seventeen_three_sixth

example
    (L n : Nat) (B : Nat → Nat)
    (ad : Admissible L B) (room : 4+n<L)
    (flat : carry B L=0) (zero : B 2=0) (four : B 3=4)
    (guarded : DoubleLowGuard (B 3)
      (carry B 3+carry B (L-1-3))
      (carry (nextColumns B L) 3+carry (nextColumns B L) (L-1-3)))
    (neutral : ∀ j,4≤j → j<4+n → B j=9) :
    carry B (4+n)=0 ∧ carry B (L-(4+n))=1 ∧
      carry (nextColumns B L) (L-(4+n))=1 ∧
      (B (4+n)=9 ∨ 14≤B (4+n)) :=
  @P196.Actual196NongrowthAdjacency.NongrowingZeroFourNeutralRunGuard.nongrowing_zero_four_neutral_run_guard L n B ad room flat zero four guarded neutral

#print axioms P196.Actual196NongrowthAdjacency.NongrowingZeroFourNeutralRunGuard.nongrowing_zero_four_neutral_run_guard

example
    (L n : Nat) (B : Nat → Nat)
    (ad : Admissible L B) (room : n+1<L)
    (flat : carry B L=0) (fourteen : B n=14)
    (low : carry B n=0)
    (nextHigh : carry (nextColumns B L) (L-n)=1) :
    14≤B (n+1) :=
  @P196.Actual196NongrowthAdjacency.NongrowingFourteenNextGuard.nongrowing_fourteen_boundary_next_ge_fourteen L n B ad room flat fourteen low nextHigh

#print axioms P196.Actual196NongrowthAdjacency.NongrowingFourteenNextGuard.nongrowing_fourteen_boundary_next_ge_fourteen

example (q : Nat → Nat) (L : Nat)
    (hq : ∀ i, i < L → q i ≤ 18) :
    ∀ i, i ≤ L → carry q i ≤ 1 :=
  @DecimalDigits.carry_bounded q L hq

#print axioms DecimalDigits.carry_bounded

example (q : Nat → Nat) (L i : Nat)
    (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j)) :
    carry q (i + 1) = (q i + carry q i) / 10 ∧
    carry q (L - i) = (q i + carry q (L - 1 - i)) / 10 :=
  @FoldedDecimal.folded_carry_transition q L i hi hs

#print axioms FoldedDecimal.folded_carry_transition

example (q : Nat → Nat) (L i : Nat)
    (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j))
    (hc : carry q L = 0) :
    nextColumns q L i =
      (q i + carry q i) % 10 + (q i + carry q (L - 1 - i)) % 10 :=
  @FoldedDecimal.folded_emission_no_overflow q L i hi hs hc

#print axioms FoldedDecimal.folded_emission_no_overflow

example (q : Nat → Nat) (L i : Nat)
    (hi : i < L) (hc : carry q L = 1) :
    nextColumns q L i =
      (q i + carry q i) % 10 + extended q L (L - i) :=
  @FoldedDecimal.folded_emission_overflow q L i hi hc

#print axioms FoldedDecimal.folded_emission_overflow

example (q : Nat → Nat) (L i : Nat)
    (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j)) :
    extended q L (L - (i + 1)) =
      (q i + carry q (L - 1 - i)) % 10 :=
  @FoldedDecimal.folded_delay_update q L i hi hs

#print axioms FoldedDecimal.folded_delay_update


namespace SourceThreeOneOutgoingPrivateAudit
macro "outgoingPrivate0[" n:ident "]" : term => do
  let supplier := `P196.Direct196Nongrowth.ThreeEntryElevenReturnInterior
  let owner := `Direct196Nongrowth.ThreeEntryElevenReturnInterior
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

theorem growing_row_contract (K W : Nat) (S P : Nat → Nat)
    (admissible : Admissible K S) (width : K+1=W)
    (growing : carry S K=1)
    (mapped : ∀ j,j<W → nextColumns S K j=P j)
    (i : Nat) (positive : 0<i) (room : i<K) :
    P i=(S i+carry S i)%10+(S (i-1)+carry S (K-i))%10 :=
  outgoingPrivate0[growing_row] K W S P admissible width growing mapped i positive room

#print axioms SourceThreeOneOutgoingPrivateAudit.growing_row_contract

macro "outgoingPrivate1[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.FreshFourteenCoupledFuturePorts
  let owner := `P196.Actual196NongrowthAdjacency.FreshFourteenCoupledFuturePorts
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

theorem return_nine_future_ports_contract
    (K W L delta : Nat) (S P R Q B : Nat → Nat)
    (rows : ReturnRows K W L S P R Q B)
    (event : ReturnInteriorAt K W S P R Q 2)
    (deltaBit : delta≤1) (sourceNine : S 2=9)
    (deltaZero : delta=0 → 11≤S 3) (deltaOne : delta=1 → S 3=9) :
    P 2=17 ∧ carry P (W-3)=delta ∧ carry R (W-3)+delta=1 ∧
    R 2=14+delta ∧ Q 2=9+delta ∧
    (delta=1 → P 3=9 ∧ R 3=0 ∧ Q 3=1 ∧ carry R (W-4)=0) ∧
    (delta=0 → 15≤S 3 ∧ 4≤Q 3) :=
  outgoingPrivate1[return_nine_future_ports] K W L delta S P R Q B rows event deltaBit sourceNine deltaZero deltaOne

#print axioms SourceThreeOneOutgoingPrivateAudit.return_nine_future_ports_contract

end SourceThreeOneOutgoingPrivateAudit
