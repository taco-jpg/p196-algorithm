import P196.Direct196Overflow.BThirteenFiveNineFifteenReturn
import P196.DigitCarry.TerminalGrowingSixthExclusion

/-! SOURCE_ONLY_UNCOMPILED.
This module retains the complete original three-row history and excludes only
its a=0, u=1 physical subcase. The four new finite certificates have not been
executed by Lean. No old certificate or accepted provider proof is replayed.
Root supplied the initial eight-head/four-layer observation. The present
source derives the necessary own clock from the retained width, avoiding any
new age hypothesis on the original caller.
-/
namespace Direct196Overflow.BThirteenFiveNineFifteenFirstBit
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open Agent107.FoldedTransducer
open SevenColumn (NoOverflow OverflowTail)
open DecimalPrefixCylinderAncestry DecimalTerminalNineGrowingCylinders
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

private def lowOneHeads : List (List Nat) := [[12,3,13,9,3,6],[12,3,13,9,3,7],[12,3,13,9,3,8],[12,3,13,9,3,9],[12,3,13,9,3,15],[12,3,13,9,3,16],[12,3,13,9,3,17],[12,3,13,9,3,18]]

private def lowOneLayer1 : List (List Nat) := [[6,1,16,14,1,3],[6,1,16,14,1,4],[6,1,16,14,1,7],[6,1,16,14,1,8],[6,1,16,14,1,9]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem lowOneLayer1_checked :
    inverseLayerClosed lowOneHeads=lowOneLayer1 := by decide

private def lowOneLayer2 : List (List Nat) := [[3,0,18,6,10,11],[3,0,18,6,10,13],[3,0,18,6,10,14]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem lowOneLayer2_checked :
    inverseLayerClosed lowOneLayer1=lowOneLayer2 := by decide

private def lowOneLayer3 : List (List Nat) := [[1,10,8,13,4,15],[1,10,8,13,4,16],[1,10,8,13,4,17]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem lowOneLayer3_checked :
    inverseLayerClosed lowOneLayer2=lowOneLayer3 := by decide

private def lowOneLayer4 : List (List Nat) := []
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem lowOneLayer4_checked :
    inverseLayerClosed lowOneLayer3=lowOneLayer4 := by decide

private theorem four_layer_certificate :
    inverseLayersClosed lowOneHeads 4=[] := by
  simp only [inverseLayersClosed,lowOneLayer1_checked,lowOneLayer2_checked,
    lowOneLayer3_checked,lowOneLayer4_checked,lowOneLayer4]

theorem actual196_no_low_one_sixth_late (t J : Nat) (e : Nat → Nat)
    (late : 14≤t) (can : Canonical (orbit 196 t) e J) :
    cols (columnSum e J) 0 6 ∉ [[12,3,13,9,3,6],[12,3,13,9,3,7],[12,3,13,9,3,8],[12,3,13,9,3,9],[12,3,13,9,3,15],[12,3,13,9,3,16],[12,3,13,9,3,17],[12,3,13,9,3,18]] := by
  intro member
  obtain ⟨_,_,_,oldMember⟩ :=
    _root_.DecimalTerminalGrowingSixthExclusion.actual196_six_prefix_ancestry_closed
      t 4 J e (by omega) can lowOneHeads member
  rw [four_layer_certificate] at oldMember
  exact List.not_mem_nil oldMember

private theorem low_one_sixth_domain
    (x z k p r : Nat) (xBound : x≤18) (kbit : k<2)
    (pbit : p<2) (rbit : r<2)
    (emission : z=x%10+(3+k))
    (wReverse : (x+p)/10=k) (zReverse : (z+r)/10=1) :
    x=6 ∨ x=7 ∨ x=8 ∨ x=9 ∨ x=15 ∨ x=16 ∨ x=17 ∨ x=18 := by
  have range : (6≤x ∧ x≤9) ∨ (15≤x ∧ x≤18) := by
    rcases (show k=0 ∨ k=1 by omega) with rfl | rfl
    · have xSmall : x<10 := by omega
      have modX : x%10=x := Nat.mod_eq_of_lt xSmall
      rw [modX] at emission
      exact Or.inl ⟨by omega,by omega⟩
    · have xLower : 9≤x := by omega
      by_cases xNine : x=9
      · exact Or.inl ⟨by omega,by omega⟩
      have xLarge : 10≤x := by omega
      have quotient : x/10=1 := by omega
      have remainder : x%10+10=x := by
        simpa only [quotient,Nat.mul_one] using Nat.mod_add_div x 10
      exact Or.inr ⟨by omega,xBound⟩
  omega

private theorem low_one_head_mem (x : Nat)
    (hx : x=6 ∨ x=7 ∨ x=8 ∨ x=9 ∨ x=15 ∨ x=16 ∨ x=17 ∨ x=18) :
    [12,3,13,9,3,x]∈lowOneHeads := by
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

/-- The original complete existential body, with one additional bit implication
inside that same existential. All three rows and their original physical
sixth-column equations are retained literally. -/
def ThirteenFiveNineFifteenFirstBitAt
    (t n u : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d n ∧
  wordPrefix (columnSum d n) 5=[13,5,9,15,5+9*u] ∧
  u<2 ∧ 12≤n ∧ 6≤t ∧
  ∃ (y : Nat → Nat) (K : Nat) (z : Nat → Nat) (R : Nat)
      (w : Nat → Nat) (W a k : Nat),
    a<2 ∧
    k<2 ∧
    11≤W ∧
    12≤K ∧
    12≤R ∧
    Canonical (orbit 196 (t-1)) y K ∧
    Admissible K (columnSum y K) ∧
    K=n ∧
    5≤t-1 ∧
    nextWidth (columnSum y K) K=n ∧
    (∀ i,i<n → nextColumns (columnSum y K) K i=columnSum d n i) ∧
    carry (columnSum y K) K=0 ∧
    wordPrefix (columnSum y K) 5=[6,12,14,7,2+5*u] ∧
    NoOverflow [13,5,9,15,5+9*u] (wordPrefix (columnSum y K) 5) 0 0 ∧
    carry (columnSum y K) 1=0 ∧
    carry (columnSum y K) (K-1)=1 ∧
    carry (columnSum y K) 2=1 ∧
    carry (columnSum y K) (K-2)=1 ∧
    carry (columnSum y K) 3=1 ∧
    carry (columnSum y K) (K-3)=0 ∧
    carry (columnSum y K) 4=0 ∧
    carry (columnSum y K) (K-4)=0 ∧
    carry (columnSum y K) 5=0 ∧
    carry (columnSum y K) (K-5)=1-u ∧
    actualState K (columnSum y K) 1=⟨0,0,1,-1,true⟩ ∧
    actualState K (columnSum y K) 2=⟨0,1,1,-1,true⟩ ∧
    actualState K (columnSum y K) 3=⟨0,1,0,-1,true⟩ ∧
    actualState K (columnSum y K) 4=⟨0,0,0,-1,true⟩ ∧
    actualState K (columnSum y K) 5=⟨0,0,1-u,-1,true⟩ ∧
    SevenColumn.carry (2+5*u) (1-u)=0 ∧
    Canonical (orbit 196 (t-2)) z R ∧
    Admissible R (columnSum z R) ∧
    R=K ∧
    4≤t-2 ∧
    nextWidth (columnSum z R) R=K ∧
    (∀ i,i<K → nextColumns (columnSum z R) R i=columnSum y K i) ∧
    carry (columnSum z R) R=0 ∧
    wordPrefix (columnSum z R) 5=[3,6,7,3,11+2*u] ∧
    NoOverflow [6,12,14,7,2+5*u] (wordPrefix (columnSum z R) 5) 0 0 ∧
    carry (columnSum z R) 1=0 ∧
    carry (columnSum z R) (R-1)=0 ∧
    carry (columnSum z R) 2=0 ∧
    carry (columnSum z R) (R-2)=0 ∧
    carry (columnSum z R) 3=0 ∧
    carry (columnSum z R) (R-3)=0 ∧
    carry (columnSum z R) 4=0 ∧
    carry (columnSum z R) (R-4)=1 ∧
    carry (columnSum z R) 5=1 ∧
    carry (columnSum z R) (R-5)=u ∧
    actualState R (columnSum z R) 1=⟨0,0,0,-1,true⟩ ∧
    actualState R (columnSum z R) 2=⟨0,0,0,-1,true⟩ ∧
    actualState R (columnSum z R) 3=⟨0,0,0,-1,true⟩ ∧
    actualState R (columnSum z R) 4=⟨0,0,1,-1,true⟩ ∧
    actualState R (columnSum z R) 5=⟨0,1,u,-1,true⟩ ∧
    SevenColumn.carry (11+2*u) u=1 ∧
    Canonical (orbit 196 (t-3)) w W ∧
    Admissible W (columnSum w W) ∧
    W+1=R ∧
    3≤t-3 ∧
    nextWidth (columnSum w W) W=R ∧
    (∀ i,i<R → nextColumns (columnSum w W) W i=columnSum z R i) ∧
    carry (columnSum w W) W=1 ∧
    wordPrefix (columnSum w W) 5=[12,3+9*a,13,9,1+2*u] ∧
    OverflowTail [6,7,3,11+2*u] (segment (columnSum w W) 1 4) 12 1 1 ∧
    carry (columnSum w W) 1=1 ∧
    carry (columnSum w W) (W-1)=a ∧
    carry (columnSum w W) 2=a ∧
    carry (columnSum w W) (W-2)=1 ∧
    carry (columnSum w W) 3=1 ∧
    carry (columnSum w W) (W-3)=0 ∧
    carry (columnSum w W) 4=1 ∧
    carry (columnSum w W) (W-4)=0 ∧
    carry (columnSum w W) 5=0 ∧
    carry (columnSum w W) (W-5)=k ∧
    actualState W (columnSum w W) 1=⟨1,1,a,Int.ofNat (2+a),true⟩ ∧
    actualState W (columnSum w W) 2=⟨1,a,1,Int.ofNat (4-a),true⟩ ∧
    actualState W (columnSum w W) 3=⟨1,1,0,Int.ofNat (3),true⟩ ∧
    actualState W (columnSum w W) 4=⟨1,1,0,Int.ofNat (9),true⟩ ∧
    actualState W (columnSum w W) 5=⟨1,0,k,Int.ofNat (1+2*u+k),true⟩ ∧
    SevenColumn.carry (1+2*u) k=0 ∧
    columnSum z R 5=(columnSum w W 5)%10+(1+2*u+k) ∧
    columnSum y K 5=(columnSum z R 5+1)%10+(columnSum z R 5+carry (columnSum z R) (R-6))%10 ∧
    columnSum d n 5=(columnSum y K 5)%10+(columnSum y K 5+carry (columnSum y K) (K-6))%10 ∧
    SevenColumn.carry (columnSum w W 5) (carry (columnSum w W) (W-6))=k ∧
    SevenColumn.carry (columnSum z R 5) (carry (columnSum z R) (R-6))=u ∧
    SevenColumn.carry (columnSum y K 5) (carry (columnSum y K) (K-6))=1-u ∧
    (u=1 → a=1)

theorem previous_thirteen_five_nine_fifteen_first_bit
    (t n u : Nat) (d : Nat → Nat) (room : 6≤n) (ubit : u<2)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 5=[13,5,9,15,5+9*u]) :
    ThirteenFiveNineFifteenFirstBitAt t n u d := by
  have history :=
    _root_.Direct196Overflow.BThirteenFiveNineFifteenReturn.previous_thirteen_five_nine_fifteen
      t n u d room ubit can head
  unfold _root_.Direct196Overflow.BThirteenFiveNineFifteenReturn.ThirteenFiveNineFifteenEarlierAt at history
  rcases history with ⟨currentCan,currentHead,currentBit,currentRoom,currentClock,y,K,z,R,
    w,W,a,k,f00,f01,f02,f03,f04,
    f05,f06,f07,f08,f09,f10,f11,f12,f13,
    f14,f15,f16,f17,f18,f19,f20,f21,f22,
    f23,f24,f25,f26,f27,f28,f29,f30,f31,
    f32,f33,f34,f35,f36,f37,f38,f39,f40,
    f41,f42,f43,f44,f45,f46,f47,f48,f49,
    f50,f51,f52,f53,f54,f55,f56,f57,f58,
    f59,f60,f61,f62,f63,f64,f65,f66,f67,
    f68,f69,f70,f71,f72,f73,f74,f75,f76,
    f77,f78,f79,f80,f81,f82,f83,f84,f85⟩
  have oldestLate : 14≤t-3 := by
    obtain ⟨otherDigits,otherWidth,otherCan,_lower,upper⟩ :=
      DecimalWidthGrowth.numeric196_width_bounds (t-3)
    have sameWidth : W=otherWidth :=
      (_root_.PaperSaturatedReturn.canonical_unique (orbit 196 (t-3))
        w otherDigits W otherWidth f55 otherCan).1
    omega
  have selectedBit : u=1 → a=1 := by
    intro uOne
    by_cases aOne : a=1
    · exact aOne
    apply False.elim
    have aZero : a=0 := by omega
    have xBound : columnSum w W 5≤18 := f56.2.2.1 5 (by omega)
    have wNextBit : carry (columnSum w W) (W-6)<2 := by
      have bound := carry_bounded (columnSum w W) W f56.2.2.1 (W-6) (by omega)
      omega
    have zNextBit : carry (columnSum z R) (R-6)<2 := by
      have bound := carry_bounded (columnSum z R) R f31.2.2.1 (R-6) (by omega)
      omega
    have nextEmission :
        columnSum z R 5=(columnSum w W 5)%10+(3+k) := by
      simpa only [uOne,Nat.mul_one,Nat.reduceAdd] using f80
    have wReverse :
        (columnSum w W 5+carry (columnSum w W) (W-6))/10=k := by
      simpa only [SevenColumn.carry] using f83
    have zReverse :
        (columnSum z R 5+carry (columnSum z R) (R-6))/10=1 := by
      simpa only [SevenColumn.carry,uOne] using f84
    have sixth := low_one_sixth_domain
      (columnSum w W 5) (columnSum z R 5) k
      (carry (columnSum w W) (W-6)) (carry (columnSum z R) (R-6))
      xBound f01 wNextBit zNextBit nextEmission wReverse zReverse
    have oldHead : wordPrefix (columnSum w W) 5=[12,3,13,9,3] := by
      simpa only [aZero,uOne,Nat.mul_zero,Nat.mul_one,Nat.add_zero,Nat.reduceAdd] using f62
    have head6 : cols (columnSum w W) 0 6=
        [12,3,13,9,3,columnSum w W 5] := by
      exact congrArg (fun xs : List Nat => xs ++ [columnSum w W 5]) oldHead
    have member : cols (columnSum w W) 0 6∈lowOneHeads := by
      rw [head6]
      exact low_one_head_mem _ sixth
    exact actual196_no_low_one_sixth_late (t-3) W w oldestLate f55 member
  exact ⟨currentCan,currentHead,currentBit,currentRoom,currentClock,y,K,z,R,
    w,W,a,k,f00,f01,f02,f03,f04,
    f05,f06,f07,f08,f09,f10,f11,f12,f13,
    f14,f15,f16,f17,f18,f19,f20,f21,f22,
    f23,f24,f25,f26,f27,f28,f29,f30,f31,
    f32,f33,f34,f35,f36,f37,f38,f39,f40,
    f41,f42,f43,f44,f45,f46,f47,f48,f49,
    f50,f51,f52,f53,f54,f55,f56,f57,f58,
    f59,f60,f61,f62,f63,f64,f65,f66,f67,
    f68,f69,f70,f71,f72,f73,f74,f75,f76,
    f77,f78,f79,f80,f81,f82,f83,f84,f85,
    selectedBit⟩

#print axioms actual196_no_low_one_sixth_late
#print axioms previous_thirteen_five_nine_fifteen_first_bit
end Direct196Overflow.BThirteenFiveNineFifteenFirstBit
