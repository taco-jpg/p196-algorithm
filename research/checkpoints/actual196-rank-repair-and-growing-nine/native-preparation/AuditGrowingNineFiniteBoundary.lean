import P196.Actual196NongrowthAdjacency.GrowingNineFiniteBoundary

open Lychrel196 DecimalDigits FoldedDecimal

set_option autoImplicit false
set_option Elab.async false

example
    (K W : Nat) (S P : Nat → Nat)
    (sAd : Admissible K S) (pAd : Admissible W P)
    (width : K+1=W) (growing : carry S K=1)
    (mapped : ∀ j,j<W → nextColumns S K j=P j)
    (head : S 0=11) (room : 4≤K)
    (sourceNine : S 3=9) (targetNine : P 3=9)
    (sourceLow : carry S 3=0)
    (sourceHigh : carry S (K-3)=1) (targetHigh : carry P (W-3)=1) :
    False := by
  exact P196.Actual196NongrowthAdjacency.GrowingNineFiniteBoundary.growing_nine_zero_one_impossible K W S P sAd pAd width growing mapped head room sourceNine targetNine sourceLow sourceHigh targetHigh

#print axioms P196.Actual196NongrowthAdjacency.GrowingNineFiniteBoundary.growing_nine_zero_one_impossible

example (K : Nat) (S : Nat → Nat) :
    FoldedDecimal.Admissible K S ↔
    (0<K ∧ 0<S 0 ∧ (∀ i,i<K → S i≤18) ∧
      (∀ i,i<K → S i=S (K-1-i)) ∧
      (∀ i,i<K → i=K-1-i → S i%2=0)) := Iff.rfl
