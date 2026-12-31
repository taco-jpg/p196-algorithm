import P196.Direct196Overflow.BSixFourteenFifteenReturn

/-!
SOURCE_ONLY successor to the frozen61415 return. This module consumes complete
retained histories and the exact supplied rows. It selects no predecessor.
The width7 and width8 contradictions use reflection and actual physical ports.
Accepted numeric196 width bounds provide the new clock bounds directly.
No native/checker, transition query, provider replay or restoration is claimed.
-/
namespace Direct196Overflow.BSixFourteenFifteenBoundary
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge CarryHistory
open SevenColumnProjection Direct196Overflow
open SevenColumn (NoOverflow OverflowTail)
open Agent107.FoldedTransducer
open BSixFourteenFifteenReturn (FifteenEightSevenFamilyEarlierAt)
open Actual196FourteenSourceNineReturnSlice (prefix_three)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

private theorem seven_middle_lt_ten
    (E v w : Nat) (bound : E≤18) (vbit : v<2) (wbit : w<2)
    (order : v≤w) (quotient : w=(E+v)/10) :
    (E+v)%10+(9*v+w)%10<10 := by
  rcases (show v=0 ∨ v=1 by omega) with rfl | rfl
  · rcases (show w=0 ∨ w=1 by omega) with rfl | rfl
    · simpa using (Nat.mod_lt E (by decide : 0<10))
    · have quotient1 : E/10=1 := by
        simpa only [Nat.add_zero] using quotient.symm
      have lowBound : E%10≤8 := by omega
      simpa using (show E%10+1<10 by omega)
  · have w1 : w=1 := by omega
    simpa [w1] using (Nat.mod_lt (E+1) (by decide : 0<10))

/-- Complete accepted377 history on the supplied row excludes width7 when
that row's third low/far ports are0/1. No ancestor is selected again. -/
theorem three_seven_seven_zero_one_width
    (t n : Nat) (d : Nat → Nat)
    (history : BSixFourteenFourteenReturn.ThreeSevenSevenEarlierAt t n d)
    (room : 7≤n) (low : carry (columnSum d n) 3=0)
    (far : carry (columnSum d n) (n-3)=1) : 8≤n := by
  by_cases wide : 8≤n
  · exact wide
  · have n7 : n=7 := by omega
    rcases history with ⟨_can,_head,_room,_clock,s,K,a,j,f,l,c,
      _canS,adS,_roomS,_clockS,width,_next,_map,_one,abit,jbit,fbit,
      _lbit,_cbit,source,_low1,_far1,_low2,_far2,_low3,_far3,
      _low4,_far4,_back,_forward,_reverse,emission,
      _cut1,_cut2,_cut3,_cut4,_tail,_five,six⟩
    have K6 : K=6 := by omega
    have q2 : columnSum s K 2=3+9*j :=
      congrArg (fun xs : List Nat => xs.getD 2 0) source
    have reflected := adS.2.2.2.1 2 (by omega)
    rw [show K-1-2=3 by omega,q2] at reflected
    have q3 : columnSum s K 3=3+9*j := reflected.symm
    have fj : f=j := six K6
    have fourth : columnSum d n 3=6 := by
      rw [emission,q3,fj]
      rcases (show j=0 ∨ j=1 by omega) with rfl | rfl <;> decide
    have low4 : carry (columnSum d n) 4=0 := by
      change (columnSum d n 3+carry (columnSum d n) 3)/10=0
      rw [fourth,low]
    have clash := far
    rw [show n-3=4 by omega,low4] at clash
    omega

/-- Complete accepted7147 history on the supplied row excludes widths7
and8 under the third physical ports0/1. The width8 argument retains both
growing third bits and their final reflected carry. -/
theorem seven_fourteen_seven_zero_one_width
    (t n : Nat) (d : Nat → Nat)
    (history : BFifteenEightFamilyReturn.SevenFourteenSevenEarlierAt t n d)
    (room : 7≤n) (low : carry (columnSum d n) 3=0)
    (far : carry (columnSum d n) (n-3)=1) : 9≤n := by
  by_cases wide : 9≤n
  · exact wide
  · rcases history with ⟨can,_head,_room,_clock,s,K,u,v,w,l,c,
      _canS,adS,_roomS,_clockS,width,_next,_map,_one,
      _ubit,vbit,wbit,_lbit,_cbit,_order,backOrder,_source,
      _low1,_far1,_low2,_far2,_low3,far3,low4,_far4,
      _back,forward,_reverse,emission,_cut1,_cut2,_cut3,_cut4,_tail,_five,six⟩
    have ad : Admissible n (columnSum d n) := canonical_admissible _ _ _ can
    rcases (show n=7 ∨ n=8 by omega) with n7 | n8
    · have K6 : K=6 := by omega
      obtain ⟨wv,q3⟩ := six K6
      have fourth : columnSum d n 3=0 := by
        rw [emission,q3,wv]
        rcases (show v=0 ∨ v=1 by omega) with rfl | rfl <;> decide
      have ownLow4 : carry (columnSum d n) 4=0 := by
        change (columnSum d n 3+carry (columnSum d n) 3)/10=0
        rw [fourth,low]
      have clash := far
      rw [show n-3=4 by omega,ownLow4] at clash
      omega
    · have K7 : K=7 := by omega
      have atFour : carry (columnSum s K) 4=w := by
        simpa only [show K-3=4 by omega] using far3
      have quotient : w=(columnSum s K 3+v)/10 := by
        calc
          w=carry (columnSum s K) 4 := atFour.symm
          _=l := low4
          _=SevenColumn.carry (columnSum s K 3) v := forward
          _=(columnSum s K 3+v)/10 := rfl
      have small := seven_middle_lt_ten (columnSum s K 3) v w
        (adS.2.2.1 3 (by omega)) vbit wbit backOrder quotient
      have fourthSmall : columnSum d n 3<10 := by
        rw [emission]
        exact small
      have reflected := ad.2.2.2.1 3 (by omega)
      rw [show n-1-3=4 by omega] at reflected
      have ownLow4 : carry (columnSum d n) 4=0 := by
        change (columnSum d n 3+carry (columnSum d n) 3)/10=0
        rw [low,Nat.add_zero]
        exact Nat.div_eq_of_lt fourthSmall
      have ownLow5 : carry (columnSum d n) 5=0 := by
        change (columnSum d n 4+carry (columnSum d n) 4)/10=0
        rw [← reflected,ownLow4,Nat.add_zero]
        exact Nat.div_eq_of_lt fourthSmall
      have clash := far
      rw [show n-3=5 by omega,ownLow5] at clash
      omega

def FifteenEightSevenBoundaryAt (t n a j : Nat) (d : Nat → Nat) : Prop :=
  BSixFourteenFifteenReturn.FifteenEightSevenFamilyEarlierAt t n a j d ∧
  9≤n ∧ 12≤t ∧ 2*n≤t+6

/-- Width and clock refinement of the complete supplied15816-family
history. The whole original predicate remains one conjunct. -/
theorem refine_fifteen_eight_seven_history
    (t n a j : Nat) (d : Nat → Nat)
    (history : BSixFourteenFifteenReturn.FifteenEightSevenFamilyEarlierAt t n a j d) :
    FifteenEightSevenBoundaryAt t n a j d := by
  have details := history
  rcases details with ⟨_abit,_jbit,_can,_head,_a0,_j1,_room,clock,r,R,l,c,
    canR,_adR,roomR,_priorClock,width,_next,_map,_zero,_source,
    _lbit,_cbit,_low1,_far1,_low2,_far2,low3,far3,_low4,_far4,
    _forward,_reverse,_emission,_cut1,_cut2,_cut3,_cut4,_trace,older⟩
  have room9 := seven_fourteen_seven_zero_one_width (t-1) R r older roomR low3 far3
  obtain ⟨e,W,canW,_lower,upper⟩ := DecimalWidthGrowth.numeric196_width_bounds (t-1)
  have sameWidth : R=W :=
    (DecimalQuantitativeMass.decimalLength_of_canonical _ _ _ canR).symm.trans
      (DecimalQuantitativeMass.decimalLength_of_canonical _ _ _ canW)
  rw [← sameWidth] at upper
  exact ⟨history,by omega,by omega,by omega⟩

def SixFourteenFifteenBoundaryAt (t n : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d n ∧ wordPrefix (columnSum d n) 3=[6,14,15] ∧
  7≤n ∧ 5≤t ∧ 8≤n ∧ 10≤t ∧ ∃ (r : Nat → Nat) (R : Nat),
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
    ) ∧ 8≤R ∧
    (carry (columnSum r R) R=1 → 9≤R ∧ 10≤n ∧ 13≤t)

/-- The original selected predecessor and its entire mode tuple are
retained as one conjunct; only the width and clock consequences are appended. -/
theorem refine_six_fourteen_fifteen_history
    (t n : Nat) (d : Nat → Nat)
    (history : BSixFourteenFifteenReturn.SixFourteenFifteenEarlierAt t n d) :
    SixFourteenFifteenBoundaryAt t n d := by
  rcases history with ⟨can,head,room,clock,r,R,body⟩
  have details := body
  rcases details with ⟨canR,_adR,roomR,_priorClock,_next,_map,modes⟩
  have bounds : 8≤R ∧ 8≤n ∧ 10≤t ∧
      (carry (columnSum r R) R=1 → 9≤R ∧ 10≤n ∧ 13≤t) := by
    rcases modes with ng | gr
    · rcases ng with ⟨zero,width,_source,l,c,_lbit,_cbit,
        _low1,_far1,_low2,_far2,low3,far3,_low4,_far4,
        _forward,_reverse,_emission,_cut1,_cut2,_cut3,_cut4,_trace,older⟩
      have room8 := three_seven_seven_zero_one_width (t-1) R r older roomR low3 far3
      obtain ⟨e,W,canW,_lower,upper⟩ := DecimalWidthGrowth.numeric196_width_bounds (t-1)
      have sameWidth : R=W :=
        (DecimalQuantitativeMass.decimalLength_of_canonical _ _ _ canR).symm.trans
          (DecimalQuantitativeMass.decimalLength_of_canonical _ _ _ canW)
      rw [← sameWidth] at upper
      refine ⟨room8,by omega,by omega,?_⟩
      intro one
      omega
    · rcases gr with ⟨_one,width,_source,_age,f,l,c,_fbit,_lbit,_cbit,
        _low1,_far1,_low2,_far2,_low3,_far3,_low4,_far4,
        _back,_forward,_reverse,_emission,_cut1,_cut2,_cut3,_cut4,_tail,older⟩
      have refined := refine_fifteen_eight_seven_history (t-1) R 0 1 r older
      have room9 : 9≤R := refined.2.1
      have age12 : 12≤t-1 := refined.2.2.1
      refine ⟨by omega,by omega,by omega,?_⟩
      intro _one
      exact ⟨room9,by omega,by omega⟩
  exact ⟨can,head,room,clock,bounds.2.1,bounds.2.2.1,r,R,
    body,bounds.1,bounds.2.2.2⟩

/-- Original entry hypotheses; the previous return is called once. -/
theorem previous_six_fourteen_fifteen_boundary
    (t n : Nat) (d : Nat → Nat) (room : 4≤n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[6,14,15]) :
    SixFourteenFifteenBoundaryAt t n d := by
  exact refine_six_fourteen_fifteen_history t n d
    (BSixFourteenFifteenReturn.previous_six_fourteen_fifteen t n d room can head)

end Direct196Overflow.BSixFourteenFifteenBoundary

#print axioms Direct196Overflow.BSixFourteenFifteenBoundary.three_seven_seven_zero_one_width
#print axioms Direct196Overflow.BSixFourteenFifteenBoundary.seven_fourteen_seven_zero_one_width
#print axioms Direct196Overflow.BSixFourteenFifteenBoundary.refine_fifteen_eight_seven_history
#print axioms Direct196Overflow.BSixFourteenFifteenBoundary.refine_six_fourteen_fifteen_history
#print axioms Direct196Overflow.BSixFourteenFifteenBoundary.previous_six_fourteen_fifteen_boundary
#print axioms Direct196Overflow.BSixFourteenFifteenBoundary.FifteenEightSevenBoundaryAt
#print axioms Direct196Overflow.BSixFourteenFifteenBoundary.SixFourteenFifteenBoundaryAt
