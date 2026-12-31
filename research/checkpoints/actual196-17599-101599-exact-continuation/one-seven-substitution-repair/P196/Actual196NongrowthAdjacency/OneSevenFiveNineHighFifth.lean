import P196.Actual196NongrowthAdjacency.TwoFourteenElevenNineHighFifth

/-! Exact continuation of the SAME actual1759917/18 predecessors.
No finite orbit computation and no inverse table. Native verification pending. -/
namespace P196.Actual196NongrowthAdjacency.OneSevenFiveNineHighFifth
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneLowReturnObstruction
open Actual196BSecondNongrowingRootOneLowFourStepMode
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem one_seven_five_nine_growing_tail
    (s : List Nat) (tail : OverflowTail [7,5,9] s 10 1 1) : s=[15,9,9] := by
  obtain ⟨A,B,C,p,q,r,n,hs,hA,hB,hC,hp,hq,hr,hn,
    hy0,hv0,hy1,hv1,hy2,hv2,hy3⟩ := overflow_three_view 7 5 9 10 s tail
  obtain ⟨eqA,lowA⟩ := growing_source_balance 1 6 1 A p q
    (by decide) (by decide) (by decide) hA hp hq hy0 hv0 hy1
  rw [lowA,eqA] at hv1
  rw [eqA] at hy1
  obtain ⟨p1,q0,B9,lowB⟩ := growing_minus_one_balance 6 p B q
    (by decide) hp hB hq hy1 hv1
  have A15 : A=15 := by simpa only [p1] using eqA
  have r0 : r=0 := by
    have upper : SevenColumn.carry 9 r=0 := by
      simpa only [B9,q0] using hy2
    simp only [SevenColumn.carry] at upper
    omega
  have terminal : 9=lowDigit C 1+lowDigit 9 0 := by
    simpa only [A15,B9,r0] using hv2
  have C9 : C=9 := by
    simp only [SevenColumn.lowDigit] at terminal
    omega
  simpa only [A15,B9,C9] using hs

private theorem fifth_choice (X V n : Nat) (hV : V≤18) (hn : n≤1)
    (back : (V+n)/10=0) (emit : X=(V+1)%10+9)
    (choice : X=17 ∨ X=18) :
    (X=17 ∧ V=7) ∨ (X=18 ∧ V=8) := by omega

def GrowingHistory (t L X : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d L ∧
  wordPrefix (columnSum d L) 5=[1,7,5,9,X] ∧
  ∃ e K,
    Canonical (orbit 196 (t-1)) e K ∧ K+1=L ∧ 5≤K ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K=1 ∧
    OverflowTail [7,5,9] (segment (columnSum e K) 1 3) 10 1 1 ∧
    DecimalDigits.carry (columnSum e K) 4=1 ∧
    DecimalDigits.carry (columnSum e K) (K-4)=0 ∧
    (((X=17 ∧ wordPrefix (columnSum e K) 5=[10,15,9,9,7]) ∨
      (X=18 ∧ wordPrefix (columnSum e K) 5=[10,15,9,9,8])))

theorem actual_one_seven_five_nine_high_fifth_growing_predecessor
    (t L X : Nat) (d : Nat → Nat) (hL : 5≤L)
    (can : Canonical (orbit 196 t) d L)
    (word : wordPrefix (columnSum d L) 5=[1,7,5,9,X])
    (choice : X=17 ∨ X=18) : GrowingHistory t L X d := by
  have four := congrArg (List.take 4) word
  change wordPrefix (columnSum d L) 4=[1,7,5,9] at four
  have head := congrArg (fun s : List Nat => s.getD 0 0) word
  have fifth := congrArg (fun s : List Nat => s.getD 4 0) word
  change columnSum d L 0=1 at head
  change columnSum d L 4=X at fifth
  have ht := actual_width_four_positive t L d (by omega) can
  obtain ⟨e,K,oldCan,next,map,mode⟩ :=
    actual_head_one_growing_predecessor t L d ht (by omega) can head
  let q := columnSum e K
  have ad : Admissible K q := canonical_admissible _ _ _ oldCan
  change nextWidth q K=L at next
  change DecimalDigits.carry q K=1 at mode
  have join : K+1=L := by simpa [nextWidth,mode] using next
  have room : 4≤K := by omega
  have image := (image_four q K L d (by omega) map).trans four
  obtain ⟨q0,tail⟩ := growing_four_frame 1 7 5 9
    (by decide) (by decide) q K ad room mode image
  change q 0=10 at q0
  have selected := one_seven_five_nine_growing_tail _ tail
  have q1 := congrArg (fun s : List Nat => s.getD 0 0) selected
  have q2 := congrArg (fun s : List Nat => s.getD 1 0) selected
  have q3 := congrArg (fun s : List Nat => s.getD 2 0) selected
  change q 1=15 at q1
  change q 2=9 at q2
  change q 3=9 at q3
  have wide : 5≤K := by
    by_cases enough : 5≤K
    · exact enough
    · have mirror := ad.2.2.2.1 0 (by omega)
      rw [show K-1-0=3 by omega,q0,q3] at mirror
      omega
  have low3 : DecimalDigits.carry q 3=1 := by
    change (q 2+(q 1+(q 0+0)/10)/10)/10=1
    rw [q0,q1,q2]
  have low4 : DecimalDigits.carry q 4=1 := by
    change (q 3+DecimalDigits.carry q 3)/10=1
    rw [q3,low3]
  have bit3 := DecimalDigits.carry_bounded q K ad.2.2.1 (K-3) (by omega)
  have em3 := folded_emission_overflow q K 3 (by omega) mode
  have del2 := folded_delay_update q K 2 (by omega) ad.2.2.2.1
  rw [show K-1-2=K-3 by omega,q2] at del2
  have out3 := congrArg (fun s : List Nat => s.getD 3 0) word
  change columnSum d L 3=9 at out3
  rw [map 3 (by omega),out3,low3,del2,q3] at em3
  have upper3 : DecimalDigits.carry q (K-3)=0 := by
    change 9=(9+1)%10+(9+DecimalDigits.carry q (K-3))%10 at em3
    omega
  have rev3 := (folded_carry_transition q K 3 (by omega) ad.2.2.2.1).2
  rw [show K-1-3=K-4 by omega,upper3,q3] at rev3
  have upper4 : DecimalDigits.carry q (K-4)=0 := by omega
  have rev4 := (folded_carry_transition q K 4 (by omega) ad.2.2.2.1).2
  rw [show K-1-4=K-5 by omega,upper4] at rev4
  have del3 := folded_delay_update q K 3 (by omega) ad.2.2.2.1
  rw [show K-1-3=K-4 by omega,upper4,q3] at del3
  have em4 := folded_emission_overflow q K 4 (by omega) mode
  rw [map 4 (by omega),fifth,low4,del3] at em4
  change X=(q 4+1)%10+9 at em4
  have bit5 := DecimalDigits.carry_bounded q K ad.2.2.1 (K-5) (by omega)
  have selectedFifth := fifth_choice X (q 4) (DecimalDigits.carry q (K-5))
    (ad.2.2.1 4 (by omega)) bit5 rev4.symm em4 choice
  refine ⟨can,word,e,K,oldCan,join,wide,next,map,mode,tail,low4,upper4,?_⟩
  rcases selectedFifth with ⟨x,v⟩ | ⟨x,v⟩
  · refine Or.inl ⟨x,?_⟩
    change [q 0,q 1,q 2,q 3,q 4]=[10,15,9,9,7]
    rw [q0,q1,q2,q3,v]
  · refine Or.inr ⟨x,?_⟩
    change [q 0,q 1,q 2,q 3,q 4]=[10,15,9,9,8]
    rw [q0,q1,q2,q3,v]

#print axioms one_seven_five_nine_growing_tail
#print axioms actual_one_seven_five_nine_high_fifth_growing_predecessor
end P196.Actual196NongrowthAdjacency.OneSevenFiveNineHighFifth

