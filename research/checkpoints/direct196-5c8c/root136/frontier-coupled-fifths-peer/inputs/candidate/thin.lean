import Lean
import P196.Direct196Overflow.BTenThreeElevenNineReturn
import P196.Direct196Overflow.BFiveOneFifteenFourteenFifth

/-! SOURCE_ONLY_UNCOMPILED.
The complete supplied103119 predecessor body is retained on the same r/R.
Only its nongrowing branch is refined: the same51514 predecessor and the
current103119 row both have fifth9, with the physical fifth cut retained.
The entire legal growing9 branch is unchanged.
-/
namespace Direct196Overflow.BTenThreeElevenNineFifth
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open Agent107.FoldedTransducer
open SevenColumn (NoOverflow OverflowTail lowDigit)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000

macro "accepted103119FifthTen[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  let space := `Direct196Overflow.BTenEighteenZeroNineReturn
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

def TenThreeElevenNineFifthAt (t n : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d n ∧
  wordPrefix (columnSum d n) 4=[10,3,11,9] ∧
  8≤n ∧ 4≤t ∧ ∃ (r : Nat → Nat) (R : Nat),
    (Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧
    7≤R ∧ 3≤t-1 ∧ nextWidth (columnSum r R) R=n ∧
    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    ((R=n ∧ 9≤R ∧ carry (columnSum r R) R=0 ∧
      NoOverflow [10,3,11,9] (wordPrefix (columnSum r R) 4) 0 0 ∧
      wordPrefix (columnSum r R) 4=[5,1,15,14] ∧
      carry (columnSum r R) 1=0 ∧ carry (columnSum r R) (R-1)=0 ∧
      carry (columnSum r R) 2=0 ∧ carry (columnSum r R) (R-2)=1 ∧
      carry (columnSum r R) 3=1 ∧ carry (columnSum r R) (R-3)=1 ∧
      carry (columnSum r R) 4=1 ∧ carry (columnSum r R) (R-4)=0 ∧
      actualState R (columnSum r R) 1=⟨0,0,0,-1,true⟩ ∧
      actualState R (columnSum r R) 2=⟨0,0,1,-1,true⟩ ∧
      actualState R (columnSum r R) 3=⟨0,1,1,-1,true⟩ ∧
      actualState R (columnSum r R) 4=⟨0,1,0,-1,true⟩) ∨
     (R+1=n ∧ carry (columnSum r R) R=1 ∧
      OverflowTail [3,11,9] (segment (columnSum r R) 1 3) 9 0 1 ∧
      ∃ a b f : Nat,a<2 ∧ b<2 ∧ f<2 ∧
      wordPrefix (columnSum r R) 4=[9,13,7+9*a,2+9*b] ∧
      carry (columnSum r R) 1=0 ∧ carry (columnSum r R) (R-1)=1 ∧
      carry (columnSum r R) 2=1 ∧ carry (columnSum r R) (R-2)=a ∧
      carry (columnSum r R) 3=a ∧ carry (columnSum r R) (R-3)=b ∧
      carry (columnSum r R) 4=b ∧ carry (columnSum r R) (R-4)=f ∧
      SevenColumn.carry (2+9*b) f=b ∧
      actualState R (columnSum r R) 1=⟨1,0,1,0,true⟩ ∧
      actualState R (columnSum r R) 2=⟨1,1,a,Int.ofNat ((13+a)%10),true⟩ ∧
      actualState R (columnSum r R) 3=⟨1,a,b,Int.ofNat ((7+9*a+b)%10),true⟩ ∧
      actualState R (columnSum r R) 4=⟨1,b,f,Int.ofNat ((2+9*b+f)%10),true⟩ ∧
      (R=7 → b=0 ∧ f=a) ∧ (R=8 → f=b)))) ∧
    (carry (columnSum r R) R=0 →
      _root_.Direct196Overflow.BFiveOneFifteenFourteenReturn.FiveOneFifteenFourteenEarlierAt (t-1) R r ∧
      columnSum r R 4=9 ∧ columnSum d n 4=9 ∧
      carry (columnSum r R) 5=1 ∧ carry (columnSum r R) (R-5)=0 ∧
      actualState R (columnSum r R) 5=⟨0,1,0,-1,true⟩)

theorem previous_ten_three_eleven_nine_fifth
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[10,3,11,9]) :
    TenThreeElevenNineFifthAt t n d := by
  have history := _root_.Direct196Overflow.BTenThreeElevenNineReturn.previous_ten_three_eleven_nine
    t n d can head
  rcases history with ⟨_can,_head,room,clock,r,R,original⟩
  refine ⟨can,head,room,clock,r,R,original,?_⟩
  intro zero
  rcases original with ⟨canR,ad,_roomR,_clockR,_next,maps,modes⟩
  rcases modes with nongrowing | growing
  · rcases nongrowing with ⟨_width,roomR9,_zero,_no,source,
      _low1,_far1,_low2,_far2,_low3,_far3,low4,far4,
      _cut1,_cut2,_cut3,_cut4⟩
    obtain ⟨retained,gap⟩ :=
      _root_.Direct196Overflow.BFiveOneFifteenFourteenFifth.previous_five_one_fifteen_fourteen_fifth
        (t-1) R r canR source
    have reverse := (folded_carry_transition (columnSum r R) R 4
      (by omega) ad.2.2.2.1).2
    rw [show R-1-4=R-5 by omega,far4] at reverse
    have upper : columnSum r R 4≤9 := by omega
    have fifthR : columnSum r R 4=9 := by
      rcases gap with nine | large
      · exact nine
      · omega
    rw [fifthR] at reverse
    have far5 : carry (columnSum r R) (R-5)=0 := by omega
    have forward := (folded_carry_transition (columnSum r R) R 4
      (by omega) ad.2.2.2.1).1
    have low5 : carry (columnSum r R) 5=1 := by
      simpa only [fifthR,low4] using forward
    have emission := folded_emission_no_overflow (columnSum r R) R 4
      (by omega) ad.2.2.2.1 zero
    have current : columnSum d n 4=9 := by
      simpa only [maps 4 (by omega),fifthR,low4,
        show R-1-4=R-5 by omega,far5] using emission
    have cut5 := accepted103119FifthTen[nongrowing_next_cut]
      (columnSum r R) R 4 1 0 zero low5 far5
    exact ⟨retained,fifthR,current,low5,far5,cut5⟩
  · have one := growing.2.1
    omega

end Direct196Overflow.BTenThreeElevenNineFifth

#print axioms Direct196Overflow.BTenThreeElevenNineFifth.previous_ten_three_eleven_nine_fifth
#print axioms Direct196Overflow.BTenThreeElevenNineFifth.TenThreeElevenNineFifthAt
