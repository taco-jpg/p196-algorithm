import Lean
import P196.Direct196Overflow.BSixFourteenFifteenFourth

/-! SOURCE_ONLY_UNCOMPILED. A reverse-carry refinement of the supplied
complete61415 history. The whole selected-row body remains literal.
The growing fourth is6,7 or8; current fourth9 therefore retains only the
SAME nongrowing377 row with source fourth9, low4=0 and far4=1.
The reviewed Fourth parent remains native-pending at this source freeze.
One official private alias consumes its existing377 bound; no proof copy.
-/
namespace Direct196Overflow.BSixFourteenFifteenFourthSelected
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open SevenColumn (NoOverflow OverflowTail)
open Agent107.FoldedTransducer
open Actual196FourteenSourceNineReturnSlice (prefix_three prefix_four)
open BSixFourteenFifteenReturn
open BSixFourteenFifteenFourth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

open Lean in
macro "selectedFourthThreeSevenBound" : term =>
  pure (mkIdent (mkPrivateNameCore
    `P196.Direct196Overflow.BSixFourteenFifteenFourth
    `Direct196Overflow.BSixFourteenFifteenFourth.three_seven_seven_fourth_le_thirteen))

private theorem selected_growing_fourth
    (E c f Y : Nat) (cbit : c<2) (_fbit : f<2)
    (choices : E=0 ∨ E=1 ∨ E=9)
    (reverse : (E+c)/10=f)
    (emission : Y=(E+1)%10+(16+f)%10) :
    Y=6 ∨ Y=7 ∨ Y=8 := by
  rcases choices with rfl | rfl | rfl
  · have small : (0+c)/10=0 := Nat.div_eq_of_lt (by omega)
    have f0 : f=0 := by omega
    rw [f0] at emission
    exact Or.inr (Or.inl (by simpa using emission))
  · have small : (1+c)/10=0 := Nat.div_eq_of_lt (by omega)
    have f0 : f=0 := by omega
    rw [f0] at emission
    exact Or.inr (Or.inr (by simpa using emission))
  · rcases (show c=0 ∨ c=1 by omega) with rfl | rfl
    · have f0 : f=0 := by simpa using reverse.symm
      rw [f0] at emission
      exact Or.inl (by simpa using emission)
    · have f1 : f=1 := by simpa using reverse.symm
      rw [f1] at emission
      exact Or.inr (Or.inl (by simpa using emission))

private theorem selected_nongrowing_nine
    (E l c : Nat) (bound : E≤13) (cbit : c<2)
    (forward : l=E/10) (reverse : (E+c)/10=1)
    (emission : 9=E%10+(E+c)%10) :
    E=9 ∧ l=0 ∧ c=1 := by
  have lower : 9≤E := by omega
  by_cases small : E<10
  · have E9 : E=9 := by omega
    have l0 : l=0 := by omega
    have c1 : c=1 := by omega
    exact ⟨E9,l0,c1⟩
  · have quotient : E/10=1 := by omega
    have rem : E%10=E-10 := by omega
    have rem' : (E+c)%10=E+c-10 := by omega
    omega


def SixFourteenFifteenFourthSelectedAt (t n : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d n ∧ wordPrefix (columnSum d n) 3=[6,14,15] ∧
  7≤n ∧ 5≤t ∧ ∃ (r : Nat → Nat) (R : Nat),
    (
    Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧
    7≤R ∧ 4≤t-1 ∧ nextWidth (columnSum r R) R=n ∧
    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    ((carry (columnSum r R) R=0 ∧ R=n ∧
      wordPrefix (columnSum r R) 3=[3,7,7] ∧
      ∃ l c : Nat,l<2 ∧ c<2 ∧
        carry (columnSum r R) 1=0 ∧ carry (columnSum r R) (R-1)=0 ∧
        carry (columnSum r R) 2=0 ∧ carry (columnSum r R) (R-2)=0 ∧
        carry (columnSum r R) 3=0 ∧ carry (columnSum r R) (R-3)=1 ∧
        carry (columnSum r R) 4=l ∧ carry (columnSum r R) (R-4)=c ∧
        l=SevenColumn.carry (columnSum r R 3) 0 ∧
        SevenColumn.carry (columnSum r R 3) c=1 ∧
        columnSum d n 3=(columnSum r R 3)%10+(columnSum r R 3+c)%10 ∧
        actualState R (columnSum r R) 1=⟨0,0,0,-1,true⟩ ∧
        actualState R (columnSum r R) 2=⟨0,0,0,-1,true⟩ ∧
        actualState R (columnSum r R) 3=⟨0,0,1,-1,true⟩ ∧
        actualState R (columnSum r R) 4=⟨0,l,c,-1,true⟩ ∧
        NoOverflow [6,14,15,columnSum d n 3] (wordPrefix (columnSum r R) 4) 0 0 ∧
        BSixFourteenFourteenReturn.ThreeSevenSevenEarlierAt (t-1) R r) ∨
     (carry (columnSum r R) R=1 ∧ R+1=n ∧
      wordPrefix (columnSum r R) 3=[15,8,16] ∧ 5≤t-1 ∧
      ∃ f l c : Nat,f<2 ∧ l<2 ∧ c<2 ∧
        carry (columnSum r R) 1=1 ∧ carry (columnSum r R) (R-1)=0 ∧
        carry (columnSum r R) 2=0 ∧ carry (columnSum r R) (R-2)=1 ∧
        carry (columnSum r R) 3=1 ∧ carry (columnSum r R) (R-3)=f ∧
        carry (columnSum r R) 4=l ∧ carry (columnSum r R) (R-4)=c ∧
        SevenColumn.carry 16 f=1 ∧
        l=SevenColumn.carry (columnSum r R 3) 1 ∧
        SevenColumn.carry (columnSum r R 3) c=f ∧
        columnSum d n 3=(columnSum r R 3+1)%10+(16+f)%10 ∧
        actualState R (columnSum r R) 1=⟨1,1,0,5,true⟩ ∧
        actualState R (columnSum r R) 2=⟨1,0,1,9,true⟩ ∧
        actualState R (columnSum r R) 3=⟨1,1,f,Int.ofNat ((16+f)%10),true⟩ ∧
        actualState R (columnSum r R) 4=
          ⟨1,l,c,Int.ofNat ((columnSum r R 3+c)%10),true⟩ ∧
        OverflowTail [14,15,columnSum d n 3] (segment (columnSum r R) 1 3) 15 1 1 ∧
        FifteenEightSevenFamilyEarlierAt (t-1) R 0 1 r))
    ) ∧
    (carry (columnSum r R) R=1 →
      FifteenEightSevenFourthAt (t-1) R 0 1 r ∧
      (columnSum d n 3=6 ∨ columnSum d n 3=7 ∨ columnSum d n 3=8)) ∧
    (columnSum d n 3=9 →
      carry (columnSum r R) R=0 ∧ R=n ∧ 9≤R ∧ 9≤n ∧
      wordPrefix (columnSum r R) 4=[3,7,7,9] ∧
      carry (columnSum r R) 4=0 ∧ carry (columnSum r R) (R-4)=1)


/-- Refine the supplied61415 history on its identical selected r/R.
The forward and reverse fourth equations are used together. -/
theorem refine_six_fourteen_fifteen_fourth_selected
    (t n : Nat) (d : Nat → Nat)
    (history : SixFourteenFifteenEarlierAt t n d) :
    SixFourteenFifteenFourthSelectedAt t n d := by
  rcases history with ⟨can,head,room,clock,r,R,body⟩
  have kept := body
  rcases body with ⟨_canR,adR,roomR,_clockR,_next,_mapR,modes⟩
  rcases modes with nongrowing | growing
  · refine ⟨can,head,room,clock,r,R,kept,?_,?_⟩
    · intro one
      have zero := nongrowing.1
      omega
    · intro nine
      rcases nongrowing with ⟨zero,width,source,l,c,_lbit,cbit,
        _low1,_far1,_low2,_far2,_low3,_far3,low4,far4,
        forward,reverse,emission,_cut1,_cut2,_cut3,_cut4,_trace,older⟩
      have bound := selectedFourthThreeSevenBound (t-1) R r older
      have forwardNat : l=(columnSum r R 3)/10 := by
        simpa only [SevenColumn.carry,Nat.add_zero] using forward
      have reverseNat : (columnSum r R 3+c)/10=1 := reverse
      have emitted : 9=(columnSum r R 3)%10+(columnSum r R 3+c)%10 := by
        simpa only [nine] using emission
      obtain ⟨E9,l0,c1⟩ := selected_nongrowing_nine
        (columnSum r R 3) l c bound cbit forwardNat reverseNat emitted
      have q0 : columnSum r R 0=3 :=
        congrArg (fun xs : List Nat => xs.getD 0 0) source
      have q1 : columnSum r R 1=7 :=
        congrArg (fun xs : List Nat => xs.getD 1 0) source
      have q2 : columnSum r R 2=7 :=
        congrArg (fun xs : List Nat => xs.getD 2 0) source
      have source4 : wordPrefix (columnSum r R) 4=[3,7,7,9] := by
        rw [prefix_four,q0,q1,q2,E9]
      have wideR : 9≤R := by
        by_cases yes : 9≤R
        · exact yes
        rcases (show R=7 ∨ R=8 by omega) with seven | eight
        · have center := adR.2.2.2.2 3 (by omega) (by omega)
          rw [E9] at center
          omega
        · have low := low4.trans l0
          have far := far4.trans c1
          rw [show R-4=4 by omega] at far
          omega
      exact ⟨zero,width,wideR,by omega,source4,low4.trans l0,far4.trans c1⟩
  · rcases growing with ⟨_oneSource,_width,_source,_priorClock,f,l,c,fbit,_lbit,cbit,
      _low1,_far1,_low2,_far2,_low3,_far3,_low4,_far4,
      _back,_forward,reverse,emission,_cut1,_cut2,_cut3,_cut4,_trace,older⟩
    have extended := refine_fifteen_eight_seven_fourth (t-1) R 0 1 r older
    have choices : columnSum r R 3=0 ∨ columnSum r R 3=1 ∨ columnSum r R 3=9 :=
      extended.2.1
    have reverseNat : (columnSum r R 3+c)/10=f := reverse
    have current := selected_growing_fourth (columnSum r R 3) c f
      (columnSum d n 3) cbit fbit choices reverseNat emission
    refine ⟨can,head,room,clock,r,R,kept,?_,?_⟩
    · intro _one
      exact ⟨extended,current⟩
    · intro nine
      rcases current with six | seven | eight <;> omega

/-- The original room-four/canonical/head-three entrance is unchanged.
Exactly one old61415 return is consumed. -/
theorem previous_six_fourteen_fifteen_fourth_selected
    (t n : Nat) (d : Nat → Nat) (room : 4≤n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[6,14,15]) :
    SixFourteenFifteenFourthSelectedAt t n d := by
  exact refine_six_fourteen_fifteen_fourth_selected t n d
    (BSixFourteenFifteenReturn.previous_six_fourteen_fifteen t n d room can head)

end Direct196Overflow.BSixFourteenFifteenFourthSelected

#print axioms Direct196Overflow.BSixFourteenFifteenFourthSelected.refine_six_fourteen_fifteen_fourth_selected
#print axioms Direct196Overflow.BSixFourteenFifteenFourthSelected.previous_six_fourteen_fifteen_fourth_selected
#print axioms Direct196Overflow.BSixFourteenFifteenFourthSelected.SixFourteenFifteenFourthSelectedAt
