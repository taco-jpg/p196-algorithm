import P196.Direct196Overflow.BFifteenThreeFivePlusReturn
import P196.Direct196Overflow.BForbiddenEightTwoPair
import P196.Direct196Overflow.BSixteenThirteenEightPlusReturn

/-!
SOURCE_ONLY_UNCOMPILED. Thin SAME-witness continuation of the accepted
fifteen-three-five-plus history. The whole old predicate body below is
literal, including the actual intermediate [7,11,12] and every old corner.
Copied fields receive zero new mathematical credit.

The accepted pair exclusion forces the old first bit a=1 on the SAME e/K.
The new sixteen-thirteen-eight-plus return is then attached to that e/K/u.
Its source peer is complete; its native acceptance is pending at authorship.
No actual-entry wrapper, fourth-column restriction or new age guard is added.
-/
namespace Direct196Overflow.BFifthOneSixteenThirteenReturn
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization
open Agent107.FoldedTransducer
open Direct196Overflow.BFifteenThreeFivePlusReturn
  (FifteenThreeFivePlusEarlierAt)
open Direct196Overflow.BForbiddenEightTwoPair
  (actual_sixteen_family_first_bit_one)
open Direct196Overflow.BSixteenThirteenEightPlusReturn
  (SixteenThirteenEightPlusEarlierAt previous_sixteen_thirteen_eight_plus)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

/-- Literal old history, extended inside its SAME oldest e/K/a/u/v tuple. -/
def FifthOneSixteenThirteenEarlierAt
    (t n b j : Nat) (d : Nat → Nat) : Prop :=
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
      SixteenThirteenEightPlusEarlierAt ((t-1)-1) K u e

/-- Preserve every old witness and clause, then append the pair-selected bit
and the complete new ancestry on the SAME actual oldest e. -/
theorem strengthen_same_fifth_one
    (t n b j : Nat) (d : Nat → Nat)
    (old : FifteenThreeFivePlusEarlierAt t n b j d) :
    FifthOneSixteenThirteenEarlierAt t n b j d := by
  rcases old with ⟨can,head,bbit,jbit,jzero,room,clock,
    r,R,canR,adR,Rn,roomR,nextR,mapR,zeroR,headR,
    rl1,rh1,rl2,rh2,rl3,rh3,rc1,rc2,rc3,
    e,K,canE,adE,roomE,widthE,nextE,mapE,oneE,
    a,u,v,abit,ubit,vbit,source,el1,eh1,el2,eh2,el3,eh3,back,
    ec1,ec2,ec3,corner5,corner6⟩
  have firstBit : a=1 :=
    actual_sixteen_family_first_bit_one ((t-1)-1) K a (8+9*u) e
      (by omega) abit canE source
  have selectedHead : wordPrefix (columnSum e K) 3=[16,13,8+9*u] := by
    simpa only [firstBit,Nat.mul_one,Nat.reduceAdd] using source
  have older := previous_sixteen_thirteen_eight_plus ((t-1)-1) K u e
    ubit canE selectedHead
  have oldestRoom : 6≤K := older.2.2.2.1
  have oldestClock : 6≤((t-1)-1) := older.2.2.2.2.1
  have currentRoom : 7≤n := by omega
  have currentClock : 8≤t := by omega
  exact ⟨can,head,bbit,jbit,jzero,room,clock,
    r,R,canR,adR,Rn,roomR,nextR,mapR,zeroR,headR,
    rl1,rh1,rl2,rh2,rl3,rh3,rc1,rc2,rc3,
    e,K,canE,adE,roomE,widthE,nextE,mapE,oneE,
    a,u,v,abit,ubit,vbit,source,el1,eh1,el2,eh2,el3,eh3,back,
    ec1,ec2,ec3,corner5,corner6,
    firstBit,oldestRoom,oldestClock,currentRoom,currentClock,older⟩

#print axioms Direct196Overflow.BFifthOneSixteenThirteenReturn.strengthen_same_fifth_one
#print axioms Direct196Overflow.BFifthOneSixteenThirteenReturn.FifthOneSixteenThirteenEarlierAt

end Direct196Overflow.BFifthOneSixteenThirteenReturn
