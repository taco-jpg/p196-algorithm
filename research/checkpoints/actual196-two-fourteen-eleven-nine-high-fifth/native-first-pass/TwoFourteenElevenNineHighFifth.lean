import P196.Actual196TwoFourteenOuterFirstRows

/-! Targeted continuation of the two verified nongrowing H5940 sources.
Only original canonical predecessors, column maps and carry relations.
Source-only until its native source/audit/kernel receipt passes. -/
namespace P196.Actual196NongrowthAdjacency.TwoFourteenElevenNineHighFifth
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneLowFourStepMode
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem first_175 (A p q : Nat) (hA : A<19) (hp : p<2) (hq : q<2)
    (back : (A+q)/10=p) (emit : 7=(A+1)%10+(10+p)%10) :
    (A=6 ∧ p=0) ∨ (A=15 ∧ p=1) := by
  rcases (show p=0 ∨ p=1 by omega) with rfl | rfl <;> omega

private theorem second_175 (B q r : Nat) (hB : B<19) (hq : q<2) (hr : r<2)
    (back : (B+r)/10=q) (emit : 5=(B+1)%10+(15+q)%10) :
    B=9 ∧ q=0 ∧ r=0 := by
  rcases (show q=0 ∨ q=1 by omega) with rfl | rfl <;> omega

private theorem growing_17514_tail
    (s : List Nat) (tail : OverflowTail [7,5,14] s 10 1 1) : s=[15,9,4] := by
  obtain ⟨A,B,C,p,q,r,n,hs,hA,hB,hC,hp,hq,hr,hn,
    _hy0,hv0,hy1,hv1,hy2,hv2,hy3⟩ := overflow_three_view 7 5 14 10 s tail
  have first := first_175 A p q hA hp hq hy1 hv0
  rcases first with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · change 5=lowDigit B 0+lowDigit 6 q at hv1
    simp only [SevenColumn.lowDigit] at hv1
    omega
  · change 5=lowDigit B 1+lowDigit 15 q at hv1
    obtain ⟨rfl,rfl,rfl⟩ := second_175 B q r hB hq hr hy2 hv1
    change 14=lowDigit C 1+lowDigit 9 0 at hv2
    have last : C=4 := by
      simp only [SevenColumn.lowDigit,SevenColumn.carry] at hv2 hy3
      omega
    subst C
    exact hs

private theorem entries_four (q : Nat → Nat) (a b c v : Nat)
    (word : wordPrefix q 4=[a,b,c,v]) :
    q 0=a ∧ q 1=b ∧ q 2=c ∧ q 3=v := by
  exact ⟨congrArg (fun s : List Nat => s.getD 0 0) word,
    congrArg (fun s : List Nat => s.getD 1 0) word,
    congrArg (fun s : List Nat => s.getD 2 0) word,
    congrArg (fun s : List Nat => s.getD 3 0) word⟩

theorem actual_one_seven_five_fourteen_fifth_le_fourteen
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (can : Canonical (orbit 196 t) d L)
    (word : wordPrefix (columnSum d L) 4=[1,7,5,14]) :
    columnSum d L 4≤14 := by
  have ht := actual_width_four_positive t L d (by omega) can
  have head := (entries_four (columnSum d L) 1 7 5 14 word).1
  obtain ⟨e,K,oldCan,next,map,mode⟩ :=
    actual_head_one_growing_predecessor t L d ht (by omega) can head
  let q := columnSum e K
  have ad : Admissible K q := canonical_admissible _ _ _ oldCan
  change nextWidth q K=L at next
  change DecimalDigits.carry q K=1 at mode
  have join : K+1=L := by simpa [nextWidth,mode] using next
  have room : 4≤K := by omega
  have image := (image_four q K L d (by omega) map).trans word
  obtain ⟨first,tail⟩ := growing_four_frame 1 7 5 14
    (by decide) (by decide) q K ad room mode image
  change q 0=10 at first
  have selected := growing_17514_tail _ tail
  have q1 := congrArg (fun s : List Nat => s.getD 0 0) selected
  have q2 := congrArg (fun s : List Nat => s.getD 1 0) selected
  have q3 := congrArg (fun s : List Nat => s.getD 2 0) selected
  change q 1=15 at q1
  change q 2=9 at q2
  change q 3=4 at q3
  have wide : 5≤K := by
    by_cases enough : 5≤K
    · exact enough
    · have mirror := ad.2.2.2.1 0 (by omega)
      rw [show K-1-0=3 by omega,first,q3] at mirror
      omega
  have low4 : DecimalDigits.carry q 4=0 := by
    change (q 3+(q 2+(q 1+(q 0+0)/10)/10)/10)/10=0
    rw [first,q1,q2,q3]
  have bit := DecimalDigits.carry_bounded q K ad.2.2.1 (K-4) (by omega)
  have delay := folded_delay_update q K 3 (by omega) ad.2.2.2.1
  rw [show K-1-3=K-4 by omega,q3] at delay
  have emission := folded_emission_overflow q K 4 (by omega) mode
  rw [map 4 (by omega),low4,delay] at emission
  have remainder := Nat.mod_lt (q 4) (by decide : 0<10)
  change columnSum d L 4=q 4%10+(4+DecimalDigits.carry q (K-4))%10 at emission
  rw [Nat.mod_eq_of_lt (show 4+DecimalDigits.carry q (K-4)<10 by omega)] at emission
  omega

theorem nongrowing_two_fourteen_eleven_nine_source
    (s : List Nat) (h : NoOverflow [2,14,11,9] s 0 0) :
    s=[1,7,5,9] ∨ s=[1,7,5,14] := by
  obtain ⟨A,B,C,D,p,q,j,n,hs,hA,hB,hC,hD,hp,hq,hj,hn,
    hy0,hv0,hy1,hv1,hy2,hv2,hy3,hv3⟩ := nongrowing_four_view 2 14 11 9 s h
  obtain ⟨eqA,eqp,_⟩ := nongrowing_inverse_unique 2 A 0 0 p
    (by decide) (by decide) (by decide) hA (by decide) hp hy0 hv0
  have A1 : A=1 := by simpa using eqA
  have p0 : p=0 := by simpa using eqp
  rcases A1 with rfl
  rcases p0 with rfl
  change 14=lowDigit B 0+lowDigit B q at hv1
  obtain ⟨eqB,eqq,_⟩ := nongrowing_inverse_unique 14 B 0 0 q
    (by decide) (by decide) (by decide) hB (by decide) hq hy1 hv1
  have B7 : B=7 := by simpa using eqB
  have q0 : q=0 := by simpa using eqq
  rcases B7 with rfl
  rcases q0 with rfl
  change 11=lowDigit C 0+lowDigit C j at hv2
  obtain ⟨eqC,eqj,_⟩ := nongrowing_inverse_unique 11 C 0 0 j
    (by decide) (by decide) (by decide) hC (by decide) hj hy2 hv2
  have C5 : C=5 := by simpa using eqC
  have j1 : j=1 := by simpa using eqj
  rcases C5 with rfl
  rcases j1 with rfl
  change 9=lowDigit D 0+lowDigit D n at hv3
  have last : D=9 ∨ D=14 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3
    omega
  rcases last with rfl | rfl
  · exact Or.inl hs
  · exact Or.inr hs

private theorem growing_two_fourteen_impossible (s : List Nat)
    (tail : OverflowTail [14,11,9] s 11 1 1) : False := by
  obtain ⟨a,z,_s,_shape,_bound,bit,back,emit,_tail⟩ := overflow_uncons tail
  have bound := growing_output_bounds 2 1 14 a z (by decide) bit back emit
  omega

private theorem upper_four_choice (v n : Nat) (hv : v=9 ∨ v=14) (hn : n<2)
    (emit : 9=v%10+(v+n)%10) : n=1 := by
  rcases hv with rfl | rfl <;> omega

private theorem fifth_nine_choice (X Y n : Nat) (hY : Y≤18) (hn : n<2)
    (back : (Y+n)/10=1) (emit : X=Y%10+(Y+n)%10)
    (target : X=14 ∨ X=16) :
    ((X=14 ∧ Y=17) ∨ (X=16 ∧ Y=18)) ∧ n=0 := by omega

private theorem fifth_fourteen_high (X Y n : Nat) (hY : Y≤18) (hn : n<2)
    (back : (Y+n)/10=1) (emit : X=(Y+1)%10+(Y+n)%10)
    (target : X=14 ∨ X=16) : 15<Y := by omega

def IncomingHistory (t L X : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d L ∧
  wordPrefix (columnSum d L) 5=[2,14,11,9,X] ∧
  ∃ e K,
    SameNongrowingFourStep t L d e K [2,14,11,9] [1,7,5,9] ∧
    ((X=14 ∧ wordPrefix (columnSum e K) 5=[1,7,5,9,17]) ∨
     (X=16 ∧ wordPrefix (columnSum e K) 5=[1,7,5,9,18])) ∧
    DecimalDigits.carry (columnSum e K) (K-5)=0

theorem actual_two_fourteen_eleven_nine_high_fifth_predecessor
    (t L X : Nat) (d : Nat → Nat) (hL : 5≤L)
    (can : Canonical (orbit 196 t) d L)
    (word : wordPrefix (columnSum d L) 5=[2,14,11,9,X])
    (choice : X=14 ∨ X=16) : IncomingHistory t L X d := by
  have four := congrArg (List.take 4) word
  change wordPrefix (columnSum d L) 4=[2,14,11,9] at four
  have fifth := congrArg (fun s : List Nat => s.getD 4 0) word
  change columnSum d L 4=X at fifth
  obtain ⟨e,K,oldCan,join,next,map,mode,relation⟩ :=
    actual_nongrowing_four_relation t L 2 14 11 9 d hL can four
      (by
        intro q K ad room image
        exact short_forward_nongrowing 2 [14,11,9] (by decide) (by decide)
          growing_two_fourteen_impossible q K ad room image)
  let q := columnSum e K
  have ad : Admissible K q := canonical_admissible _ _ _ oldCan
  have source := nongrowing_two_fourteen_eleven_nine_source _ relation
  have bit4 := DecimalDigits.carry_bounded q K ad.2.2.1 (K-4) (by omega)
  have bit5 := DecimalDigits.carry_bounded q K ad.2.2.1 (K-5) (by omega)
  have out3 := (entries_four (columnSum d L) 2 14 11 9 four).2.2.2
  rcases source with nine | fourteen
  · obtain ⟨q0,q1,q2,q3⟩ := entries_four q 1 7 5 9 nine
    have low3 : DecimalDigits.carry q 3=0 := by
      change (q 2+(q 1+(q 0+0)/10)/10)/10=0
      rw [q0,q1,q2]
    have low4 : DecimalDigits.carry q 4=0 := by
      change (q 3+DecimalDigits.carry q 3)/10=0
      rw [q3,low3]
    have em3 := folded_emission_no_overflow q K 3 (by omega) ad.2.2.2.1 mode
    rw [show K-1-3=K-4 by omega,map 3 (by omega),out3,q3,low3] at em3
    have upper4 := upper_four_choice 9 (DecimalDigits.carry q (K-4))
      (Or.inl rfl) (by omega) em3
    have reverse := (folded_carry_transition q K 4 (by omega) ad.2.2.2.1).2
    rw [show K-1-4=K-5 by omega,upper4] at reverse
    have em4 := folded_emission_no_overflow q K 4 (by omega) ad.2.2.2.1 mode
    rw [show K-1-4=K-5 by omega,map 4 (by omega),fifth,low4] at em4
    have selected := fifth_nine_choice X (q 4) (DecimalDigits.carry q (K-5))
      (ad.2.2.1 4 (by omega)) (by omega) reverse.symm em4 choice
    refine ⟨can,word,e,K,⟨oldCan,join,next,map,mode,four,nine,relation⟩,?_,selected.2⟩
    rcases selected.1 with ⟨x,y⟩ | ⟨x,y⟩
    · refine Or.inl ⟨x,?_⟩
      change [q 0,q 1,q 2,q 3,q 4]=[1,7,5,9,17]
      rw [q0,q1,q2,q3,y]
    · refine Or.inr ⟨x,?_⟩
      change [q 0,q 1,q 2,q 3,q 4]=[1,7,5,9,18]
      rw [q0,q1,q2,q3,y]
  · obtain ⟨q0,q1,q2,q3⟩ := entries_four q 1 7 5 14 fourteen
    have low3 : DecimalDigits.carry q 3=0 := by
      change (q 2+(q 1+(q 0+0)/10)/10)/10=0
      rw [q0,q1,q2]
    have low4 : DecimalDigits.carry q 4=1 := by
      change (q 3+DecimalDigits.carry q 3)/10=1
      rw [q3,low3]
    have em3 := folded_emission_no_overflow q K 3 (by omega) ad.2.2.2.1 mode
    rw [show K-1-3=K-4 by omega,map 3 (by omega),out3,q3,low3] at em3
    have upper4 := upper_four_choice 14 (DecimalDigits.carry q (K-4))
      (Or.inr rfl) (by omega) em3
    have reverse := (folded_carry_transition q K 4 (by omega) ad.2.2.2.1).2
    rw [show K-1-4=K-5 by omega,upper4] at reverse
    have em4 := folded_emission_no_overflow q K 4 (by omega) ad.2.2.2.1 mode
    rw [show K-1-4=K-5 by omega,map 4 (by omega),fifth,low4] at em4
    have high := fifth_fourteen_high X (q 4) (DecimalDigits.carry q (K-5))
      (ad.2.2.1 4 (by omega)) (by omega) reverse.symm em4 choice
    have bound := actual_one_seven_five_fourteen_fifth_le_fourteen
      (t-1) K e (by omega) oldCan fourteen
    change 15<columnSum e K 4 at high
    exact False.elim (by omega)

#print axioms actual_one_seven_five_fourteen_fifth_le_fourteen
#print axioms nongrowing_two_fourteen_eleven_nine_source
#print axioms actual_two_fourteen_eleven_nine_high_fifth_predecessor
end P196.Actual196NongrowthAdjacency.TwoFourteenElevenNineHighFifth
