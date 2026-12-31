import P196.Direct196Overflow.BSixFourteenFourteenReturn

/-! SOURCE_ONLY_UNCOMPILED. Refine the complete accepted SAME377 history
at current fourth9. The older fourth is6+9*f and its low carry equals f.
The complete original selected body, including every witness and cut,
remains literal. Width5/6 of the older row is impossible; physical width7/8
corners are retained. No whole3779 exclusion or P196 resolution is claimed.
-/
namespace Direct196Overflow.BThreeSevenSevenNineReturn
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open SevenColumn (NoOverflow OverflowTail)
open Agent107.FoldedTransducer
open Actual196FourteenSourceNineReturnSlice (prefix_three)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

private theorem selected_nine_scalar
    (E j f l c : Nat) (bound : E≤18) (jbit : j<2)
    (fbit : f<2) (cbit : c<2)
    (forward : l=SevenColumn.carry E j)
    (reverse : SevenColumn.carry E c=f)
    (emission : 9=(E+j)%10+(3+9*j+f)%10) :
    E=6+9*f ∧ l=f := by
  change l=(E+j)/10 at forward
  change (E+c)/10=f at reverse
  rcases (show j=0 ∨ j=1 by omega) with rfl | rfl <;>
    rcases (show f=0 ∨ f=1 by omega) with rfl | rfl <;> omega

def ThreeSevenSevenNineEarlierAt (t n : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d n ∧ wordPrefix (columnSum d n) 3=[3,7,7] ∧
  6≤n ∧ 4≤t ∧ ∃ (r : Nat → Nat) (R a j f l c : Nat),
    (Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧
    5≤R ∧ 3≤t-1 ∧ R+1=n ∧ nextWidth (columnSum r R) R=n ∧
    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    carry (columnSum r R) R=1 ∧ a<2 ∧ j<2 ∧ f<2 ∧ l<2 ∧ c<2 ∧
    wordPrefix (columnSum r R) 3=[12,4+9*a,3+9*j] ∧
    carry (columnSum r R) 1=1 ∧ carry (columnSum r R) (R-1)=a ∧
    carry (columnSum r R) 2=a ∧ carry (columnSum r R) (R-2)=j ∧
    carry (columnSum r R) 3=j ∧ carry (columnSum r R) (R-3)=f ∧
    carry (columnSum r R) 4=l ∧ carry (columnSum r R) (R-4)=c ∧
    SevenColumn.carry (3+9*j) f=j ∧
    l=SevenColumn.carry (columnSum r R 3) j ∧
    SevenColumn.carry (columnSum r R 3) c=f ∧
    columnSum d n 3=(columnSum r R 3+j)%10+(3+9*j+f)%10 ∧
    actualState R (columnSum r R) 1=⟨1,1,a,Int.ofNat (2+a),true⟩ ∧
    actualState R (columnSum r R) 2=⟨1,a,j,Int.ofNat ((4+9*a+j)%10),true⟩ ∧
    actualState R (columnSum r R) 3=⟨1,j,f,Int.ofNat ((3+9*j+f)%10),true⟩ ∧
    actualState R (columnSum r R) 4=
      ⟨1,l,c,Int.ofNat ((columnSum r R 3+c)%10),true⟩ ∧
    OverflowTail [7,7,columnSum d n 3] (segment (columnSum r R) 1 3) 12 1 1 ∧
    (R=5 → j=1 ∧ f=a) ∧ (R=6 → f=j)) ∧
    columnSum r R 3=6+9*f ∧ l=f ∧ 7≤R ∧ 8≤n ∧
    (R=7 → f=0 ∧ c=j) ∧ (R=8 → c=f)

theorem refine_three_seven_seven_nine
    (t n : Nat) (d : Nat → Nat)
    (history : BSixFourteenFourteenReturn.ThreeSevenSevenEarlierAt t n d)
    (fourth : columnSum d n 3=9) :
    ThreeSevenSevenNineEarlierAt t n d := by
  obtain ⟨can,head,room,clock,r,R,a,j,f,l,c,body⟩ := history
  have kept := body
  rcases body with ⟨_canR,adR,roomR,_clockR,width,_next,_map,_one,
    abit,jbit,fbit,_lbit,cbit,source,_low1,_far1,_low2,_far2,low3,_far3,
    low4,far4,_back,forward,reverse,emission,_cut1,_cut2,_cut3,_cut4,
    _tail,_five,six⟩
  have bound := adR.2.2.1 3 (by omega)
  have out : 9=(columnSum r R 3+j)%10+(3+9*j+f)%10 := by
    rw [fourth] at emission
    exact emission
  obtain ⟨olderFourth,lowEq⟩ := selected_nine_scalar
    (columnSum r R 3) j f l c (by omega) jbit fbit cbit forward reverse out
  have wideR : 7≤R := by
    by_cases wide : 7≤R
    · exact wide
    · rcases (show R=5 ∨ R=6 by omega) with R5 | R6
      · have q1 : columnSum r R 1=4+9*a :=
          congrArg (fun xs : List Nat => xs.getD 1 0) source
        have reflected := adR.2.2.2.1 1 (by omega)
        rw [show R-1-1=3 by omega,q1,olderFourth] at reflected
        omega
      · have q2 : columnSum r R 2=3+9*j :=
          congrArg (fun xs : List Nat => xs.getD 2 0) source
        have reflected := adR.2.2.2.1 2 (by omega)
        rw [show R-1-2=3 by omega,q2,olderFourth] at reflected
        have fj := six R6
        omega
  have seven : R=7 → f=0 ∧ c=j := by
    intro R7
    have center := adR.2.2.2.2 3 (by omega) (by omega)
    rw [olderFourth] at center
    have reflectedCarry := far4
    rw [show R-4=3 by omega,low3] at reflectedCarry
    exact ⟨by omega,reflectedCarry.symm⟩
  have eight : R=8 → c=f := by
    intro R8
    have reflectedCarry := far4
    rw [show R-4=4 by omega,low4] at reflectedCarry
    exact reflectedCarry.symm.trans lowEq
  exact ⟨can,head,room,clock,r,R,a,j,f,l,c,kept,
    olderFourth,lowEq,wideR,by omega,seven,eight⟩

theorem previous_three_seven_seven_nine
    (t n : Nat) (d : Nat → Nat) (room : 5≤n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[3,7,7,9]) :
    ThreeSevenSevenNineEarlierAt t n d := by
  have h0 : columnSum d n 0=3 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) head
  have h1 : columnSum d n 1=7 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) head
  have h2 : columnSum d n 2=7 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) head
  have h3 : columnSum d n 3=9 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) head
  have head3 : wordPrefix (columnSum d n) 3=[3,7,7] := by
    rw [prefix_three,h0,h1,h2]
  exact refine_three_seven_seven_nine t n d
    (BSixFourteenFourteenReturn.previous_three_seven_seven t n d room can head3) h3

#print axioms Direct196Overflow.BThreeSevenSevenNineReturn.refine_three_seven_seven_nine
#print axioms Direct196Overflow.BThreeSevenSevenNineReturn.previous_three_seven_seven_nine
#print axioms Direct196Overflow.BThreeSevenSevenNineReturn.ThreeSevenSevenNineEarlierAt
end Direct196Overflow.BThreeSevenSevenNineReturn
