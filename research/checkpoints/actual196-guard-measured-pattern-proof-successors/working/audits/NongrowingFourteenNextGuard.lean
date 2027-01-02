import P196.Actual196NongrowthAdjacency.NongrowingFourteenNextGuard

open DecimalDigits FoldedDecimal
set_option autoImplicit false
set_option Elab.async false

example
    (L n : Nat) (B : Nat → Nat)
    (ad : Admissible L B) (room : n+1<L)
    (flat : carry B L=0) (fourteen : B n=14)
    (low : carry B n=0)
    (nextHigh : carry (nextColumns B L) (L-n)=1) :
    14≤B (n+1) :=
  P196.Actual196NongrowthAdjacency.NongrowingFourteenNextGuard.nongrowing_fourteen_boundary_next_ge_fourteen L n B ad room flat fourteen low nextHigh

#check P196.Actual196NongrowthAdjacency.NongrowingFourteenNextGuard.nongrowing_fourteen_boundary_next_ge_fourteen
#print axioms P196.Actual196NongrowthAdjacency.NongrowingFourteenNextGuard.nongrowing_fourteen_boundary_next_ge_fourteen

namespace NongrowingFourteenNextCompleteAudit
open DecimalDigits FoldedDecimal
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

example (q : Nat → Nat) : DecimalDigits.carry q 0=0 := rfl

example (q : Nat → Nat) (i : Nat) :
    DecimalDigits.carry q (i+1)=(q i+DecimalDigits.carry q i)/10 := rfl

end NongrowingFourteenNextCompleteAudit
