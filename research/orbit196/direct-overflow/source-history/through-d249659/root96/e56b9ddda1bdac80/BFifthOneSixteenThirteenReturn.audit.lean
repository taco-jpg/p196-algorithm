import P196.Direct196Overflow.BFifthOneSixteenThirteenReturn
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization
open Agent107.FoldedTransducer
open Direct196Overflow.BFifteenThreeFivePlusReturn
  (FifteenThreeFivePlusEarlierAt)
open Direct196Overflow.BSixteenThirteenEightPlusReturn
  (SixteenThirteenEightPlusEarlierAt)
open Direct196Overflow.BFifthOneSixteenThirteenReturn
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

example : ∀ (t n b j : Nat) (d : Nat → Nat),
    FifteenThreeFivePlusEarlierAt t n b j d →
    FifthOneSixteenThirteenEarlierAt t n b j d :=
  strengthen_same_fifth_one

#check (FifthOneSixteenThirteenEarlierAt :
  Nat → Nat → Nat → Nat → (Nat → Nat) → Prop)

example (t n b j : Nat) (d : Nat → Nat) :
    FifthOneSixteenThirteenEarlierAt t n b j d = (
  Canonical (orbit 196 t) d n ∧
  wordPrefix (columnSum d n) 3=[15,3,b+5+9*j] ∧
  b<2 ∧ j<2 ∧ j=0 ∧ 6≤n ∧ 6≤t ∧
  ∃ (r : Nat → Nat) (R : Nat),
    Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧
    R=n ∧ 6≤R ∧ nextWidth (columnSum r R) R=n ∧
    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    carry (columnSum r R) R=0 ∧ wordPrefix (columnSum r R) 3=[7,11,12] ∧
    carry (columnSum r R) 1=0 ∧ carry (columnSum r R) (R-1)=1 ∧
    carry (columnSum r R) 2=1 ∧ carry (columnSum r R) (R-2)=1 ∧
    carry (columnSum r R) 3=1 ∧ carry (columnSum r R) (R-3)=b ∧
    actualState R (columnSum r R) 1=⟨0,0,1,-1,true⟩ ∧
    actualState R (columnSum r R) 2=⟨0,1,1,-1,true⟩ ∧
    actualState R (columnSum r R) 3=⟨0,1,b,-1,true⟩ ∧
    ∃ (e : Nat → Nat) (K : Nat),
      Canonical (orbit 196 ((t-1)-1)) e K ∧ Admissible K (columnSum e K) ∧
      5≤K ∧ K+1=R ∧ nextWidth (columnSum e K) K=R ∧
      (∀ i,i<R → nextColumns (columnSum e K) K i=columnSum r R i) ∧
      carry (columnSum e K) K=1 ∧
      ∃ a u v : Nat,a<2 ∧ u<2 ∧ v<2 ∧
      wordPrefix (columnSum e K) 3=[16,4+9*a,8+9*u] ∧
      carry (columnSum e K) 1=1 ∧ carry (columnSum e K) (K-1)=a ∧
      carry (columnSum e K) 2=a ∧ carry (columnSum e K) (K-2)=u ∧
      carry (columnSum e K) 3=u ∧ carry (columnSum e K) (K-3)=v ∧
      SevenColumn.carry (8+9*u) v=u ∧
      actualState K (columnSum e K) 1=⟨1,1,a,Int.ofNat (6+a),true⟩ ∧
      actualState K (columnSum e K) 2=⟨1,a,u,Int.ofNat ((4+9*a+u)%10),true⟩ ∧
      actualState K (columnSum e K) 3=⟨1,u,v,Int.ofNat ((8+9*u+v)%10),true⟩ ∧
      (K=5 → u=0 ∧ v=a) ∧ (K=6 → v=u)
      ∧ a=1 ∧ 6≤K ∧ 6≤((t-1)-1) ∧ 7≤n ∧ 8≤t ∧
      SixteenThirteenEightPlusEarlierAt ((t-1)-1) K u e) := rfl

#print axioms Direct196Overflow.BFifthOneSixteenThirteenReturn.strengthen_same_fifth_one
#print axioms Direct196Overflow.BFifthOneSixteenThirteenReturn.FifthOneSixteenThirteenEarlierAt
