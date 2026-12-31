import Lean
import P196.Direct196Overflow.BFiveNineTenFifteenNineNineSeventhLate
import P196.Direct196Overflow.BNeutralSevenRangeActualExclusion

/-! SOURCE_ONLY_UNCOMPILED.
The complete inherited neutral history is impossible: its SAME source lies
in one of the36 all-clock excluded seven-prefixes with9<=source6<=14.
Retain every old parent/current witness, map, carry, alternative and neutral
guard. The SAME parent bits now satisfy1<=c+a and c=0 implies a=1.
Here a is the parent-history bit, distinct from the source bit bound inside
NeutralSeventhLateAt. No intermediate NonNine/Eighth/Ninth module is used.
The original actual six-prefix caller and all its inputs remain unchanged.
-/
namespace Direct196Overflow.BFiveNineTenFifteenNineNineNeutralEliminated
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open Agent107.FoldedTransducer
open _root_.Direct196Overflow.BFiveNineTenFifteenNineNineSeventhProjection
  (FiveNineTenFifteenNineNineSeventhProjectionAt
   actual_five_nine_ten_fifteen_nine_nine_seventh_projection)
open _root_.Direct196Overflow.BFiveNineTenFifteenNineNineSeventhLate
  (NeutralSeventhLateAt TwoFourteenFourteenSeventeenNineSeventhLateAt
   FiveNineTenFifteenNineNineSeventhLateAt
   five_nine_ten_fifteen_nine_nine_seventh_late_of_history)
open _root_.Direct196Overflow.BNeutralSevenRangeActualExclusion
  (actual_neutral_seven_range_impossible)
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def TwoFourteenFourteenSeventeenNineNeutralEliminatedAt
    (t n c : Nat) (d currentDigits : Nat → Nat) : Prop :=
  c<2 ∧ Canonical (orbit 196 t) d n ∧
  wordPrefix (columnSum d n) 6=[2,14,14,17,9,4+5*c] ∧
  10≤n ∧ 2≤t ∧ ∃ e a b,
    Canonical (orbit 196 (t-1)) e n ∧
    Admissible n (columnSum e n) ∧ a<2 ∧ b<2 ∧
    nextWidth (columnSum e n) n=n ∧
    (∀ i,i<n → nextColumns (columnSum e n) n i=columnSum d n i) ∧
    carry (columnSum e n) n=0 ∧
    SevenColumn.NoOverflow [2,14,14,17,9,4+5*c]
      (wordPrefix (columnSum e n) 6) 0 0 ∧
    wordPrefix (columnSum e n) 5=[1,7,7,8,9+5*a] ∧
    carry (columnSum e n) 1=0 ∧ carry (columnSum e n) 2=0 ∧
    carry (columnSum e n) 3=0 ∧ carry (columnSum e n) 4=0 ∧
    carry (columnSum e n) 5=a ∧ carry (columnSum e n) 6=b ∧
    carry (columnSum e n) (n-1)=0 ∧ carry (columnSum e n) (n-2)=0 ∧
    carry (columnSum e n) (n-3)=0 ∧ carry (columnSum e n) (n-4)=1 ∧
    carry (columnSum e n) (n-5)=1 ∧
    actualState n (columnSum e n) 1=⟨0,0,0,-1,true⟩ ∧
    actualState n (columnSum e n) 2=⟨0,0,0,-1,true⟩ ∧
    actualState n (columnSum e n) 3=⟨0,0,0,-1,true⟩ ∧
    actualState n (columnSum e n) 4=⟨0,0,1,-1,true⟩ ∧
    actualState n (columnSum e n) 5=⟨0,a,1,-1,true⟩ ∧
    ((c=0 ∧ wordPrefix (columnSum e n) 6=[1,7,7,8,9+5*a,12-a] ∧
        b=1 ∧ carry (columnSum e n) (n-6)=a ∧
        actualState n (columnSum e n) 6=⟨0,1,a,-1,true⟩) ∨
     (c=1 ∧ wordPrefix (columnSum e n) 6=[1,7,7,8,9+5*a,9+5*b] ∧
        a≤b ∧ carry (columnSum e n) (n-6)=1-a ∧
        actualState n (columnSum e n) 6=⟨0,b,1-a,-1,true⟩))
    ∧ (c=0 → a=0 → NeutralSeventhLateAt (t-1) n e d currentDigits)
    ∧ 1≤c+a
    ∧ (c=0 → a=1)

def FiveNineTenFifteenNineNineNeutralEliminatedAt
    (t n : Nat) (d : Nat → Nat) : Prop :=
  12≤n ∧ ∃ e c, Canonical (orbit 196 (t-1)) e n ∧
      Admissible n (columnSum e n) ∧ c<2 ∧
      nextWidth (columnSum e n) n=n ∧
      (∀ i,i<n → nextColumns (columnSum e n) n i=columnSum d n i) ∧
      carry (columnSum e n) n=0 ∧
      wordPrefix (columnSum e n) 6=[2,14,14,17,9,4+5*c] ∧
      carry (columnSum e n) 1=0 ∧ carry (columnSum e n) 2=1 ∧
      carry (columnSum e n) 3=1 ∧ carry (columnSum e n) 4=1 ∧
      carry (columnSum e n) 5=1 ∧ carry (columnSum e n) 6=c ∧
      carry (columnSum e n) (n-1)=1 ∧ carry (columnSum e n) (n-2)=1 ∧
      carry (columnSum e n) (n-3)=1 ∧ carry (columnSum e n) (n-4)=0 ∧
      carry (columnSum e n) (n-5)=0 ∧ carry (columnSum e n) (n-6)=0
      ∧ TwoFourteenFourteenSeventeenNineNeutralEliminatedAt (t-1) n c e d

theorem neutral_seventh_late_impossible
    (t n : Nat) (d parentDigits currentDigits : Nat → Nat)
    (history : NeutralSeventhLateAt t n d parentDigits currentDigits) : False := by
  obtain ⟨_lower,_upper,_wide,_clock,e,K,p,a,r,s,z,k,
    canE,_ad,_width,_roomK,_next,_maps,_one,pbit,abit,rbit,_sbit,_zbit,_kbit,
    _source5,_raw,_low1,_low2,_low3,_low4,_low5,_high1,_high2,_high3,_high4,_high5,_high6,
    _emitted,_reverse,_cut6,_edge,seventh,_coupled,_currentBound,sourceBound,_centerBound,
    _currentLower,_currentUpper,_nine,firstPorts,_physicalWidth,_sourceLate,_sourceWide,_currentWide⟩ :=
      history
  obtain ⟨_currentRoom,_sourceRoom,sourceLower,_sourceUpper,
    _middleProjection,_middleBound,source7,_rest⟩ := seventh rfl
  exact actual_neutral_seven_range_impossible
    (t-1) K e canE p a r (columnSum e K 6)
    pbit abit rbit firstPorts sourceLower sourceBound source7

private theorem eliminated_parent_history
    (t n c : Nat) (d currentDigits : Nat → Nat)
    (history : TwoFourteenFourteenSeventeenNineSeventhLateAt t n c d currentDigits) :
    TwoFourteenFourteenSeventeenNineNeutralEliminatedAt t n c d currentDigits := by
  obtain ⟨cbit,can,head,wide,clock,e,a,b,canE,ad,abit,bbit,next,maps,
    zero,raw,source5,low1,low2,low3,low4,low5,low6,
    far1,far2,far3,far4,far5,cut1,cut2,cut3,cut4,cut5,branches,neutral⟩ :=
      history
  have bitLower : 1≤c+a := by
    by_cases positive : 1≤c+a
    · exact positive
    · have cZero : c=0 := by omega
      have aZero : a=0 := by omega
      exact False.elim
        (neutral_seventh_late_impossible (t-1) n e d currentDigits (neutral cZero aZero))
  have zeroForcesOne : c=0 → a=1 := by
    intro cZero
    omega
  exact ⟨cbit,can,head,wide,clock,e,a,b,canE,ad,abit,bbit,next,maps,
    zero,raw,source5,low1,low2,low3,low4,low5,low6,
    far1,far2,far3,far4,far5,cut1,cut2,cut3,cut4,cut5,branches,neutral,
    bitLower,zeroForcesOne⟩

theorem five_nine_ten_fifteen_nine_nine_neutral_eliminated_of_history
    (t n : Nat) (d : Nat → Nat)
    (history : FiveNineTenFifteenNineNineSeventhProjectionAt t n d) :
    FiveNineTenFifteenNineNineNeutralEliminatedAt t n d := by
  have retained := five_nine_ten_fifteen_nine_nine_seventh_late_of_history t n d history
  obtain ⟨wide,e,c,canE,ad,cbit,next,maps,zero,source6,
    low1,low2,low3,low4,low5,low6,far1,far2,far3,far4,far5,far6,earlier⟩ :=
      retained
  have upgraded := eliminated_parent_history (t-1) n c e d earlier
  exact ⟨wide,e,c,canE,ad,cbit,next,maps,zero,source6,
    low1,low2,low3,low4,low5,low6,far1,far2,far3,far4,far5,far6,upgraded⟩

theorem actual_five_nine_ten_fifteen_nine_nine_neutral_eliminated
    (t n : Nat) (d : Nat → Nat) (room : 6≤n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 6=[5,9,10,15,9,9]) :
    FiveNineTenFifteenNineNineNeutralEliminatedAt t n d :=
  five_nine_ten_fifteen_nine_nine_neutral_eliminated_of_history t n d
    (actual_five_nine_ten_fifteen_nine_nine_seventh_projection t n d room can head)

end Direct196Overflow.BFiveNineTenFifteenNineNineNeutralEliminated
