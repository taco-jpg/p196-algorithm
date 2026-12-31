import P196.Actual196NongrowthAdjacency.OneFiveElevenThirteenFiveTwelveExclusion

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open Actual196TwoFourteenOuterDescent
open P196.Actual196NongrowthAdjacency.OneFiveElevenThirteenFiveTwelveExclusion
set_option autoImplicit false
set_option Elab.async false

example
    (q : Nat → Nat) (K : Nat) (ad : Admissible K q) (room : 6≤K)
    (mode : DecimalDigits.carry q K=1)
    (word : wordPrefix (nextColumns q K) 6=[1,5,11,13,5,12]) :
    SaturatedGrowingProfile q K :=
  supplied_one_five_eleven_thirteen_five_twelve_growing_profile q K ad room mode word

example
    (t W : Nat) (d : Nat → Nat) (room : 6≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[1,5,11,13,5,12]) :
    SaturatedActualHistory t W d :=
  actual_one_five_eleven_thirteen_five_twelve_history t W d room can word

example
    (t W : Nat) (d : Nat → Nat) (room : 6≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[1,5,11,13,5,12]) : False :=
  actual_one_five_eleven_thirteen_five_twelve_impossible t W d room can word

example (q : Nat → Nat) (K : Nat) :
    SaturatedGrowingProfile q K = (
∃ a b w, a<2 ∧ b<2 ∧ w<2 ∧ wordPrefix q 6=[10,4+9*a,7+9*b,15,9,2] ∧
    DecimalDigits.carry q 1=1 ∧ DecimalDigits.carry q 2=a ∧
    DecimalDigits.carry q 3=b ∧ DecimalDigits.carry q 4=1 ∧
    DecimalDigits.carry q 5=1 ∧ DecimalDigits.carry q 6=0 ∧
    DecimalDigits.carry q (K-1)=a ∧ DecimalDigits.carry q (K-2)=b ∧
    DecimalDigits.carry q (K-3)=1 ∧ DecimalDigits.carry q (K-4)=0 ∧
    DecimalDigits.carry q (K-5)=0 ∧ DecimalDigits.carry q (K-6)=w
    ) := rfl

example (t W : Nat) (d : Nat → Nat) :
    SaturatedActualHistory t W d = (
Canonical (orbit 196 t) d W ∧
    wordPrefix (columnSum d W) 6=[1,5,11,13,5,12] ∧ 0<t ∧ 7≤W ∧
    ∃ e K, PreviousColumnRow t W d e K 1 ∧ K+1=W ∧ 6≤K ∧
      SaturatedGrowingProfile (columnSum e K) K
    ) := rfl

example
    (t L : Nat) (d e : Nat → Nat) (K mode : Nat) :
    PreviousColumnRow t L d e K mode = (

  Canonical (orbit 196 (t-1)) e K ∧ nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K = mode
    ) := rfl

#print axioms supplied_one_five_eleven_thirteen_five_twelve_growing_profile
#print axioms actual_one_five_eleven_thirteen_five_twelve_history
#print axioms actual_one_five_eleven_thirteen_five_twelve_impossible
#check SaturatedGrowingProfile
#check SaturatedActualHistory
#check PreviousColumnRow
