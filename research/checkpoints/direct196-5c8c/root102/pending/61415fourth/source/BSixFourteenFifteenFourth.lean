import Lean
import P196.Actual196FourteenSourceEighteenBranch
import P196.Direct196Overflow.BFifteenEightSixteenSixteenReturn
import P196.Direct196Overflow.BSixFourteenFifteenReturn

/-! SOURCE_ONLY_UNCOMPILED.
A direct bit reduction in the supplied new7147 low-zero/far-one history.
The v=1 source would be the SAME actual [16,16,9,18] row, excluded by
the accepted1616 history and the accepted eighteen-cell inverse.
The surviving source is [16,16,0], with fourth9 or18 and all free
physical ports retained. The complete existing tuples are literal
conjuncts. No actual recurrence, occurrence or full61415 exclusion is claimed.
Two official private-name aliases consume accepted proofs with zero new
helper credit; no helper proof is copied. Native and provider replay are zero.
-/
namespace Direct196Overflow.BSixFourteenFifteenFourth
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open SevenColumn (NoOverflow OverflowTail lowDigit)
open Agent107.FoldedTransducer
open Actual196FourteenSourceNineReturnSlice (prefix_three prefix_four)
open _root_.Direct196Overflow.BSixteenSixteenReturn (SixteenSixteenEarlierAt)
open _root_.Direct196Overflow.BFifteenEightFamilyReturn (SevenFourteenSevenEarlierAt)
open _root_.Direct196Overflow.BFifteenEightSixteenSixteenReturn
  (SevenFourteenSevenSixteenAt)
open _root_.Direct196Overflow.BSixFourteenFifteenReturn
  (FifteenEightSevenFamilyEarlierAt SixFourteenFifteenEarlierAt)
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

open Lean in
macro "acceptedFourthEighteenSource" : term =>
  pure (mkIdent (mkPrivateNameCore
    `P196.Actual196FourteenSourceEighteenBranch
    `Actual196FourteenSourceEighteenBranch.nongrowing_eighteen_source))

open Lean in
macro "acceptedFourthSevenRefinement" : term =>
  pure (mkIdent (mkPrivateNameCore
    `P196.Direct196Overflow.BFifteenEightSixteenSixteenReturn
    `Direct196Overflow.BFifteenEightSixteenSixteenReturn.strengthen_seven_fourteen_seven))

/-- Consume the supplied complete1616 history. No row is selected again. -/
theorem sixteen_sixteen_nine_fourth_ne_eighteen_of_history
    (t n : Nat) (d : Nat → Nat)
    (h : SixteenSixteenEarlierAt t n 1 d) :
    columnSum d n 3≠18 := by
  intro fourth
  rcases h with ⟨_vbit,_can,_head,_room,_clock,_wide,r,R,l,c,
    _canR,adR,roomR,_clockR,_width,_next,_mapR,_zero,_source,
    _lbit,cbit,_low1,_far1,_low2,_far2,_low3,_far3,_low4,_far4,
    _forward,reverse,emission,_cut1,_cut2,_cut3,_cut4,_trace,_older⟩
  have bound := adR.2.2.1 3 (by omega)
  have emitted : 18=lowDigit (columnSum r R 3) 0+
      lowDigit (columnSum r R 3) c := by
    change 18=(columnSum r R 3+0)%10+(columnSum r R 3+c)%10
    simpa only [Nat.add_zero,fourth] using emission
  obtain ⟨impossible,_far,_nextLow⟩ := acceptedFourthEighteenSource
    (columnSum r R 3) 0 1 c (by omega) (by decide) cbit reverse emitted
  change columnSum r R 3=19 at impossible
  omega

/-- The own-width-four case is discharged by reflection.
The existing1616 return supplies the SAME incoming row in every wider case. -/
theorem actual_sixteen_sixteen_nine_eighteen_impossible
    (t n : Nat) (d : Nat → Nat) (room : 4≤n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[16,16,9,18]) : False := by
  have d0 : columnSum d n 0=16 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) head
  have d1 : columnSum d n 1=16 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) head
  have d2 : columnSum d n 2=9 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) head
  have d3 : columnSum d n 3=18 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) head
  have wide : 5≤n := by
    by_cases yes : 5≤n
    · exact yes
    have ad := canonical_admissible _ _ _ can
    have reflected := ad.2.2.2.1 1 (by omega)
    rw [show n-1-1=2 by omega,d1,d2] at reflected
    omega
  have head3 : wordPrefix (columnSum d n) 3=[16,16,9*1] := by
    rw [prefix_three,d0,d1,d2]
  have incoming :=
    _root_.Direct196Overflow.BSixteenSixteenReturn.previous_sixteen_sixteen_zero_or_nine
      t n 1 d (by decide) wide can head3
  exact sixteen_sixteen_nine_fourth_ne_eighteen_of_history t n d incoming d3

private theorem high_third_fourth_eighteen
    (E c D : Nat) (bound : E≤18) (cbit : c<2)
    (reverse : (E+c)/10=1) (emission : D=(E+1)%10)
    (lower : 9≤D) : E=18 := by
  have digitBound : (E+1)%10<10 := Nat.mod_lt _ (by decide)
  have D9 : D=9 := by omega
  have remainder : (E+1)%10=9 := by omega
  have choices : E=8 ∨ E=18 := by omega
  rcases choices with E8 | E18
  · have small : (E+c)/10=0 := Nat.div_eq_of_lt (by omega)
    omega
  · exact E18

private theorem selected_zero_third_fourth
    (E w l c D : Nat) (bound : E≤18) (wbit : w<2) (cbit : c<2)
    (forward : l=E/10) (reverse : (E+c)/10=w)
    (emission : D=E%10+w) (lower : 9≤D) :
    (D=9 ∨ D=10) ∧ (E=9 ∨ E=18) ∧
    ((D=9 ∧ E=9 ∧ w=0 ∧ l=0 ∧ c=0) ∨
     (D=9 ∧ E=18 ∧ w=1 ∧ l=1) ∨
     (D=10 ∧ E=9 ∧ w=1 ∧ l=0 ∧ c=1)) := by
  rcases (show w=0 ∨ w=1 by omega) with rfl | rfl
  · have small : E<10 := by omega
    have rem : E%10=E := Nat.mod_eq_of_lt small
    have E9 : E=9 := by omega
    have D9 : D=9 := by omega
    have c0 : c=0 := by omega
    have l0 : l=0 := by omega
    exact ⟨Or.inl D9,Or.inl E9,Or.inl ⟨D9,E9,rfl,l0,c0⟩⟩
  · by_cases small : E<10
    · have rem : E%10=E := Nat.mod_eq_of_lt small
      have E9 : E=9 := by omega
      have D10 : D=10 := by omega
      have c1 : c=1 := by omega
      have l0 : l=0 := by omega
      exact ⟨Or.inr D10,Or.inl E9,Or.inr (Or.inr ⟨D10,E9,rfl,l0,c1⟩)⟩
    · have quotient : E/10=1 := by omega
      have rem : E%10=E-10 := by omega
      have E18 : E=18 := by omega
      have D9 : D=9 := by omega
      have l1 : l=1 := by omega
      exact ⟨Or.inl D9,Or.inr E18,Or.inr (Or.inl ⟨D9,E18,rfl,l1⟩)⟩

/-- The whole accepted same-tuple refinement remains literal.
Only the high third-bit arm is removed; all three surviving fourth/port
cases are retained, including the free final bit in the source-fourth18 case. -/
def SevenFourteenSevenFourthAt (t n : Nat) (d : Nat → Nat) : Prop :=
  SevenFourteenSevenSixteenAt t n d ∧
  carry (columnSum d n) 3=0 ∧ carry (columnSum d n) (n-3)=1 ∧
  (columnSum d n 3=9 ∨ columnSum d n 3=10) ∧
  ∃ (r : Nat → Nat) (R u v w l c : Nat),
    (
    (Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧
    5≤R ∧ 3≤t-1 ∧ R+1=n ∧ nextWidth (columnSum r R) R=n ∧
    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    carry (columnSum r R) R=1 ∧
    u<2 ∧ v<2 ∧ w<2 ∧ l<2 ∧ c<2 ∧ v≤u ∧ v≤w ∧
    wordPrefix (columnSum r R) 3=[16,7+9*u,9*v] ∧
    carry (columnSum r R) 1=1 ∧ carry (columnSum r R) (R-1)=u ∧
    carry (columnSum r R) 2=u ∧ carry (columnSum r R) (R-2)=v ∧
    carry (columnSum r R) 3=v ∧ carry (columnSum r R) (R-3)=w ∧
    carry (columnSum r R) 4=l ∧ carry (columnSum r R) (R-4)=c ∧
    SevenColumn.carry (9*v) w=v ∧
    l=SevenColumn.carry (columnSum r R 3) v ∧
    SevenColumn.carry (columnSum r R 3) c=w ∧
    columnSum d n 3=(columnSum r R 3+v)%10+(9*v+w)%10 ∧
    actualState R (columnSum r R) 1=⟨1,1,u,Int.ofNat (6+u),true⟩ ∧
    actualState R (columnSum r R) 2=⟨1,u,v,Int.ofNat ((7+9*u+v)%10),true⟩ ∧
    actualState R (columnSum r R) 3=⟨1,v,w,Int.ofNat ((9*v+w)%10),true⟩ ∧
    actualState R (columnSum r R) 4=
      ⟨1,l,c,Int.ofNat ((columnSum r R 3+c)%10),true⟩ ∧
    OverflowTail [14,7,columnSum d n 3] (segment (columnSum r R) 1 3) 16 1 1 ∧
    (R=5 → v=0 ∧ w=u ∧ columnSum r R 3=7+9*u) ∧
    (R=6 → w=v ∧ columnSum r R 3=9*v)) ∧
    u=1 ∧ SixteenSixteenEarlierAt (t-1) R v r ∧ (v=1 → 7≤n)
    ) ∧ v=0 ∧ (columnSum r R 3=9 ∨ columnSum r R 3=18) ∧
    ((columnSum d n 3=9 ∧ columnSum r R 3=9 ∧ w=0 ∧ l=0 ∧ c=0) ∨
     (columnSum d n 3=9 ∧ columnSum r R 3=18 ∧ w=1 ∧ l=1) ∨
     (columnSum d n 3=10 ∧ columnSum r R 3=9 ∧ w=1 ∧ l=0 ∧ c=1))

/-- Refine the supplied7147 history. The accepted private strengthening
is consumed once, and its SAME r/R/u/v/w/l/c tuple remains literal. -/
theorem refine_seven_fourteen_seven_far_one
    (t n : Nat) (d : Nat → Nat)
    (h : SevenFourteenSevenEarlierAt t n d)
    (lowZero : carry (columnSum d n) 3=0)
    (farOne : carry (columnSum d n) (n-3)=1) :
    SevenFourteenSevenFourthAt t n d := by
  have extended : SevenFourteenSevenSixteenAt t n d :=
    acceptedFourthSevenRefinement t n d h
  refine ⟨extended,lowZero,farOne,?_⟩
  rcases extended with ⟨old,_clock,r,R,u,v,w,l,c,body,uOne,incoming,highWidth⟩
  have kept := body
  rcases body with ⟨_canR,adR,roomR,_clockR,_width,_next,_mapR,_one,
    _ubit,vbit,wbit,_lbit,cbit,_order,backOrder,_source,
    _low1,_far1,_low2,_far2,_low3,_far3,_low4,_far4,
    _back,forward,reverse,emission,_cut1,_cut2,_cut3,_cut4,_trace,
    _fiveCorner,_sixCorner⟩
  have can := old.1
  have room := old.2.2.1
  have ad : Admissible n (columnSum d n) := canonical_admissible _ _ _ can
  have cNowBound := carry_bounded (columnSum d n) n ad.2.2.1
    (n-4) (Nat.sub_le n 4)
  have reverseNow := (folded_carry_transition (columnSum d n) n 3
    (by omega) ad.2.2.2.1).2
  rw [show n-1-3=n-4 by omega,farOne] at reverseNow
  have lower : 9≤columnSum d n 3 := by
    simp only [SevenColumn.carry] at reverseNow
    omega
  have bound := adR.2.2.1 3 (by omega)
  have vZero : v=0 := by
    by_cases yes : v=0
    · exact yes
    have vOne : v=1 := by omega
    have wOne : w=1 := by omega
    have emitted : columnSum d n 3=(columnSum r R 3+1)%10 := by
      have hEmission := emission
      rw [vOne,wOne] at hEmission
      simpa only [Nat.add_zero] using hEmission
    have reverseOne : (columnSum r R 3+c)/10=1 := by
      simpa only [SevenColumn.carry,wOne] using reverse
    have fourth := high_third_fourth_eighteen
      (columnSum r R 3) c (columnSum d n 3) bound cbit
      reverseOne emitted lower
    have oneHistory : SixteenSixteenEarlierAt (t-1) R 1 r := by
      simpa only [vOne] using incoming
    exact False.elim
      (sixteen_sixteen_nine_fourth_ne_eighteen_of_history
        (t-1) R r oneHistory fourth)
  have emitted : columnSum d n 3=(columnSum r R 3)%10+w := by
    have wmod : w%10=w := Nat.mod_eq_of_lt (by omega)
    simpa only [vZero,Nat.mul_zero,Nat.add_zero,Nat.zero_add,wmod] using emission
  have forwardZero : l=(columnSum r R 3)/10 := by
    simpa only [SevenColumn.carry,vZero,Nat.add_zero] using forward
  have reverseZero : (columnSum r R 3+c)/10=w := reverse
  obtain ⟨current,sourceFourth,caseProfile⟩ := selected_zero_third_fourth
    (columnSum r R 3) w l c (columnSum d n 3) bound wbit cbit
    forwardZero reverseZero emitted lower
  exact ⟨current,r,R,u,v,w,l,c,
    ⟨kept,uOne,incoming,highWidth⟩,vZero,sourceFourth,caseProfile⟩

private theorem nongrowing_nine_ten_fourth
    (D c Y : Nat) (cbit : c<2) (choices : D=9 ∨ D=10)
    (reverse : (D+c)/10=1)
    (emission : Y=D%10+(D+c)%10) :
    Y=0 ∨ Y=1 ∨ Y=9 := by
  rcases choices with D9 | D10
  · have c1 : c=1 := by omega
    exact Or.inr (Or.inr (by omega))
  · have cSmall : c<10 := by omega
    have rem : (D+c)%10=c := by omega
    have zero : D%10=0 := by omega
    have Yc : Y=c := by omega
    rcases (show c=0 ∨ c=1 by omega) with c0 | c1
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl (by omega))

/-- The original new15816 history remains literal on the SAME7147 row.
The current fourth is0,1 or9 and the selected source-bit restriction is appended. -/
def FifteenEightSevenFourthAt
    (t n a j : Nat) (d : Nat → Nat) : Prop :=
  FifteenEightSevenFamilyEarlierAt t n a j d ∧
  (columnSum d n 3=0 ∨ columnSum d n 3=1 ∨ columnSum d n 3=9) ∧
  ∃ (r : Nat → Nat) (R l c : Nat),
    (
    Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧
    7≤R ∧ 4≤t-1 ∧ R=n ∧ nextWidth (columnSum r R) R=n ∧
    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    carry (columnSum r R) R=0 ∧
    wordPrefix (columnSum r R) 3=[7,14,7] ∧ l<2 ∧ c<2 ∧
    carry (columnSum r R) 1=0 ∧ carry (columnSum r R) (R-1)=1 ∧
    carry (columnSum r R) 2=1 ∧ carry (columnSum r R) (R-2)=0 ∧
    carry (columnSum r R) 3=0 ∧ carry (columnSum r R) (R-3)=1 ∧
    carry (columnSum r R) 4=l ∧ carry (columnSum r R) (R-4)=c ∧
    l=SevenColumn.carry (columnSum r R 3) 0 ∧
    SevenColumn.carry (columnSum r R 3) c=1 ∧
    columnSum d n 3=(columnSum r R 3)%10+(columnSum r R 3+c)%10 ∧
    actualState R (columnSum r R) 1=⟨0,0,1,-1,true⟩ ∧
    actualState R (columnSum r R) 2=⟨0,1,0,-1,true⟩ ∧
    actualState R (columnSum r R) 3=⟨0,0,1,-1,true⟩ ∧
    actualState R (columnSum r R) 4=⟨0,l,c,-1,true⟩ ∧
    NoOverflow [15,8,16,columnSum d n 3] (wordPrefix (columnSum r R) 4) 0 0 ∧
    BFifteenEightFamilyReturn.SevenFourteenSevenEarlierAt (t-1) R r
    ) ∧ SevenFourteenSevenFourthAt (t-1) R r

/-- The original fifteen-eight-seven-family tuple is retained on the SAME
7147 row. Its exact low-zero/far-one ports select the new bit reduction. -/
theorem refine_fifteen_eight_seven_fourth
    (t n a j : Nat) (d : Nat → Nat)
    (h : FifteenEightSevenFamilyEarlierAt t n a j d) :
    FifteenEightSevenFourthAt t n a j d := by
  refine ⟨h,?_⟩
  rcases h with ⟨_abit,_jbit,_can,_head,_a0,_j1,_room,_clock,
    r,R,l,c,canR,adR,roomR,clockR,width,next,mapR,zero,source,lbit,cbit,
    low1,far1,low2,far2,low3,far3,low4,far4,forward,reverse,emission,
    cut1,cut2,cut3,cut4,trace,older⟩
  have extended := refine_seven_fourteen_seven_far_one
    (t-1) R r older low3 far3
  have choices : columnSum r R 3=9 ∨ columnSum r R 3=10 :=
    extended.2.2.2.1
  have reverseNat : (columnSum r R 3+c)/10=1 := reverse
  have current := nongrowing_nine_ten_fourth
    (columnSum r R 3) c (columnSum d n 3) cbit choices reverseNat emission
  exact ⟨current,r,R,l,c,
    ⟨canR,adR,roomR,clockR,width,next,mapR,zero,source,lbit,cbit,
      low1,far1,low2,far2,low3,far3,low4,far4,forward,reverse,emission,
      cut1,cut2,cut3,cut4,trace,older⟩,extended⟩

private theorem three_middle_remainder_bound
    (j f : Nat) (jbit : j<2) (fbit : f<2) :
    (3+9*j+f)%10≤4 := by
  rcases (show j=0 ∨ j=1 by omega) with rfl | rfl <;> omega

private theorem three_seven_seven_fourth_le_thirteen
    (t n : Nat) (d : Nat → Nat)
    (h : BSixFourteenFourteenReturn.ThreeSevenSevenEarlierAt t n d) :
    columnSum d n 3≤13 := by
  rcases h with ⟨_can,_head,_room,_clock,r,R,a,j,f,l,c,
    _canR,_adR,_roomR,_clockR,_width,_next,_mapR,_one,
    _abit,jbit,fbit,_lbit,_cbit,_source,
    _low1,_far1,_low2,_far2,_low3,_far3,_low4,_far4,
    _back,_forward,_reverse,emission,_cut1,_cut2,_cut3,_cut4,
    _trace,_fiveCorner,_sixCorner⟩
  have left : (columnSum r R 3+j)%10<10 := Nat.mod_lt _ (by decide)
  have right := three_middle_remainder_bound j f jbit fbit
  omega

private theorem nongrowing_fourth_le_nine
    (D c Y : Nat) (cbit : c<2) (bound : D≤13)
    (reverse : (D+c)/10=1)
    (emission : Y=D%10+(D+c)%10) : Y≤9 := by
  by_cases small : D<10
  · have D9 : D=9 := by omega
    have c1 : c=1 := by omega
    omega
  · have quotient : D/10=1 := by omega
    have quotient' : (D+c)/10=1 := reverse
    have remainder : D%10=D-10 := by omega
    have remainder' : (D+c)%10=D+c-10 := by omega
    omega

/-- The supplied complete61415 history implies a fourth-column bound.
This consumes its retained377 or new15816/7147 witness; no history is reselected. -/
theorem six_fourteen_fifteen_fourth_le_nine_of_history
    (t n : Nat) (d : Nat → Nat)
    (h : SixFourteenFifteenEarlierAt t n d) :
    columnSum d n 3≤9 := by
  rcases h with ⟨_can,_head,_room,_clock,r,R,_canR,_adR,_roomR,_clockR,
    _next,_mapR,modes⟩
  rcases modes with nongrowing | growing
  · rcases nongrowing with ⟨_zero,_width,_source,l,c,_lbit,cbit,
      _low1,_far1,_low2,_far2,_low3,_far3,_low4,_far4,
      _forward,reverse,emission,_cut1,_cut2,_cut3,_cut4,_trace,older⟩
    have bound := three_seven_seven_fourth_le_thirteen (t-1) R r older
    have reverseNat : (columnSum r R 3+c)/10=1 := reverse
    exact nongrowing_fourth_le_nine
      (columnSum r R 3) c (columnSum d n 3) cbit bound reverseNat emission
  · rcases growing with ⟨_one,_width,_source,_priorClock,f,l,c,fbit,_lbit,_cbit,
      _low1,_far1,_low2,_far2,_low3,_far3,_low4,_far4,
      _back,_forward,_reverse,emission,_cut1,_cut2,_cut3,_cut4,_trace,older⟩
    have extended := refine_fifteen_eight_seven_fourth (t-1) R 0 1 r older
    have choices : columnSum r R 3=0 ∨ columnSum r R 3=1 ∨ columnSum r R 3=9 :=
      extended.2.1
    have left : (columnSum r R 3+1)%10≤2 := by
      rcases choices with zero | one | nine <;> omega
    have right : (16+f)%10=6+f := by omega
    omega

/-- Original room-four, canonical-row and head-three entrance.
The complete old return is kept as a conjunct of the new bound. -/
theorem previous_six_fourteen_fifteen_fourth
    (t n : Nat) (d : Nat → Nat) (room : 4≤n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[6,14,15]) :
    SixFourteenFifteenEarlierAt t n d ∧ columnSum d n 3≤9 := by
  have h := _root_.Direct196Overflow.BSixFourteenFifteenReturn.previous_six_fourteen_fifteen
    t n d room can head
  exact ⟨h,six_fourteen_fifteen_fourth_le_nine_of_history t n d h⟩

end Direct196Overflow.BSixFourteenFifteenFourth

#print axioms Direct196Overflow.BSixFourteenFifteenFourth.sixteen_sixteen_nine_fourth_ne_eighteen_of_history
#print axioms Direct196Overflow.BSixFourteenFifteenFourth.actual_sixteen_sixteen_nine_eighteen_impossible
#print axioms Direct196Overflow.BSixFourteenFifteenFourth.refine_seven_fourteen_seven_far_one
#print axioms Direct196Overflow.BSixFourteenFifteenFourth.refine_fifteen_eight_seven_fourth
#print axioms Direct196Overflow.BSixFourteenFifteenFourth.six_fourteen_fifteen_fourth_le_nine_of_history
#print axioms Direct196Overflow.BSixFourteenFifteenFourth.previous_six_fourteen_fifteen_fourth
#print axioms Direct196Overflow.BSixFourteenFifteenFourth.SevenFourteenSevenFourthAt
#print axioms Direct196Overflow.BSixFourteenFifteenFourth.FifteenEightSevenFourthAt
