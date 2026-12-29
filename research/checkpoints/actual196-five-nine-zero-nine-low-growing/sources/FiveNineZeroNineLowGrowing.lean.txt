import P196.Actual196NongrowthAdjacency.FiveNineZeroStrongFourth
import P196.Actual196NongrowthAdjacency.FiveThirteenFifteenUpperExclusion

/-! SOURCE_ONLY_UNCOMPILED. Complete accepted590 history on the SAME rows.
Fourth9 selects a low growing third using the accepted actual11712 theorem. -/
namespace P196.Actual196NongrowthAdjacency.FiveNineZeroNineLowGrowing
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection
open Agent107.FoldedTransducer
open Direct196Overflow.BTenEighteenZeroNineReturn
open Actual196FourteenSourceNineReturnSlice
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 400000

private theorem eighteen_emission_select
    (a c : Nat) (hc : c<2) (emitted : 18=2*a+c) :
    a=9 ∧ c=0 := by omega

private theorem nine_emission_select
    (a f l : Nat) (ha : a≤9) (hf : f≤1)
    (low : l=(a+1)/10) (emitted : 9+10*l=2*a+1+f) :
    f=0 ∧ (a=4 ∨ a=9) := by omega

private theorem source_room_six
    (J R : Nat) (hJR : J+1=R) (hR : 7≤R) : 6≤J := by omega

private theorem low_fourth_source
    (a c e v : Nat) (ha : a≤18) (hc : c≤1) (he : e≤1)
    (reverse : c=(a+e)/10) (emitted : v=a%10+(3+c)%10)
    (selected : v=4 ∨ v=9) :
    (v=4 ∧ a=1+9*c) ∨ (v=9 ∧ a=6+9*c) := by
  have bits : c=0 ∨ c=1 := by omega
  rcases selected with four | nine
  · refine Or.inl ⟨four,?_⟩
    rcases bits with rfl | rfl <;>
      simp only [Nat.reduceAdd,Nat.reduceMul,Nat.reduceMod] at * <;> omega
  · refine Or.inr ⟨nine,?_⟩
    rcases bits with rfl | rfl <;>
      simp only [Nat.reduceAdd,Nat.reduceMul,Nat.reduceMod] at * <;> omega

private theorem actual_low_growing_bit
    (t J b c e v : Nat) (s : Nat → Nat)
    (hJ : 6≤J) (hb : b≤1) (he : e≤1)
    (canS : Canonical (orbit 196 t) s J)
    (prefixS : wordPrefix (columnSum s J) 3=[11,7,3+9*b])
    (reverse : c=(columnSum s J 3+e)/10)
    (emitted : v=(columnSum s J 3+b)%10+(3+9*b+c)%10)
    (selected : v=4 ∨ v=9) : b=0 := by
  by_cases zero : b=0
  · exact zero
  · have one : b=1 := by omega
    have highPrefix : wordPrefix (columnSum s J) 3=[11,7,12] := by
      simpa only [one,Nat.reduceMul,Nat.reduceAdd] using prefixS
    have fourthZero :=
      P196.Actual196NongrowthAdjacency.FiveThirteenFifteenUpperExclusion.actual196_eleven_seven_twelve_fourth_zero
        t J s hJ canS highPrefix
    have cZero : c=0 := by
      rw [fourthZero,Nat.zero_add] at reverse
      exact reverse.trans (Nat.div_eq_of_lt (Nat.lt_of_le_of_lt he (by decide)))
    have three : v=3 := by
      simpa only [fourthZero,one,cZero,Nat.reduceAdd,Nat.reduceMul,Nat.reduceMod]
        using emitted
    rcases selected with four | nine
    · exact False.elim ((by decide : ¬(4 : Nat)=3) (four.symm.trans three))
    · exact False.elim ((by decide : ¬(9 : Nat)=3) (nine.symm.trans three))


theorem actual196_five_nine_zero_nine_low_growing_history
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 4=[5,9,0,9]) :
    FiveNineEarlierAt k W 0 d ∧ 5 ≤ k ∧ 7 ≤ W ∧ 7 ≤ columnSum d W 3 ∧
    ∃ (q : Nat → Nat) (R : Nat),
      Canonical (orbit 196 (k-1)) q R ∧ Admissible R (columnSum q R) ∧
      R=W ∧ 7 ≤ R ∧ nextWidth (columnSum q R) R=W ∧
      (∀ i, i<W → nextColumns (columnSum q R) R i=columnSum d W i) ∧
      carry (columnSum q R) R=0 ∧ wordPrefix (columnSum q R) 3=[2,9,10] ∧
      [carry (columnSum q R) 0,carry (columnSum q R) 1,
       carry (columnSum q R) 2,carry (columnSum q R) 3]=[0,0,0,1] ∧
      [carry (columnSum q R) R,carry (columnSum q R) (R-1),
       carry (columnSum q R) (R-2),carry (columnSum q R) (R-3)]=[0,1,1,0] ∧
      actualState R (columnSum q R) 1=⟨0,0,1,-1,true⟩ ∧
      actualState R (columnSum q R) 2=⟨0,0,1,-1,true⟩ ∧
      actualState R (columnSum q R) 3=⟨0,1,0,-1,true⟩ ∧
      (R=5 ∨ 7≤R) ∧
      (4 ≤ (k-1) ∧ 6 ≤ R ∧ 3 ≤ columnSum q R 3 ∧
    ∃ (s : Nat → Nat) (J : Nat),
      Canonical (orbit 196 ((k-1)-1)) s J ∧
      Admissible J (columnSum s J) ∧
      J+1 = R ∧ 5 ≤ J ∧ 3 ≤ (k-1)-1 ∧
      nextWidth (columnSum s J) J = R ∧
      (∀ i, i < R → nextColumns (columnSum s J) J i = columnSum q R i) ∧
      carry (columnSum s J) J = 1 ∧
      ∃ (b c e : Nat), b ≤ 1 ∧ c ≤ 1 ∧ e ≤ 1 ∧
        wordPrefix (columnSum s J) 3 = [11,7,3+9*b] ∧
        carry (columnSum s J) 0 = 0 ∧
        carry (columnSum s J) 1 = 1 ∧
        carry (columnSum s J) 2 = 0 ∧
        carry (columnSum s J) 3 = b ∧
        carry (columnSum s J) (J-1) = 0 ∧
        carry (columnSum s J) (J-2) = b ∧
        carry (columnSum s J) (J-3) = c ∧
        carry (columnSum s J) (J-4) = e ∧
        carry (columnSum s J) 4 = (columnSum s J 3+b)/10 ∧
        c = (columnSum s J 3+e)/10 ∧
        columnSum q R 3 =
          (columnSum s J 3+b)%10+(3+9*b+c)%10 ∧
        (R=6 → b=1 ∧ columnSum s J 3=7 ∧ c=0 ∧ columnSum q R 3=10) ∧
        6≤J ∧ b=0 ∧ wordPrefix (columnSum s J) 3=[11,7,3] ∧
        ((columnSum q R 3=4 ∧ columnSum s J 3=1+9*c) ∨
         (columnSum q R 3=9 ∧ columnSum s J 3=6+9*c))) ∧
      ∃ f : Nat, f≤1 ∧ f=carry (columnSum q R) (R-4) ∧
        carry (columnSum q R) 4=(columnSum q R 3+1)/10 ∧
        0=(columnSum q R 3+f)/10 ∧
        columnSum d W 3+10*carry (columnSum q R) 4=2*columnSum q R 3+1+f ∧
        3≤columnSum q R 3 ∧ columnSum q R 3≤9 ∧
        (columnSum q R 3=9 → f=0 ∧ columnSum d W 3=9) ∧
        f=0 ∧ (columnSum q R 3=4 ∨ columnSum q R 3=9) := by
  have h0 := congrArg (fun xs : List Nat => xs.getD 0 0) hprefix
  have h1 := congrArg (fun xs : List Nat => xs.getD 1 0) hprefix
  have h2 := congrArg (fun xs : List Nat => xs.getD 2 0) hprefix
  have h3 := congrArg (fun xs : List Nat => xs.getD 3 0) hprefix
  change columnSum d W 0=5 at h0
  change columnSum d W 1=9 at h1
  change columnSum d W 2=0 at h2
  change columnSum d W 3=9 at h3
  have prefix3 : wordPrefix (columnSum d W) 3=[5,9,0] := by
    rw [prefix_three,h0,h1,h2]
  obtain ⟨earlier,k5,W7,currentLower,q,R,canQ,adQ,RW,R7,nextQ,joinQ,zeroQ,
    prefixQ,lowQ,highQ,state1,state2,state3,sizes,deeper,
    f,fbit,fport,low4,reverseQ,emittedQ,qLower,qUpper,exception⟩ :=
    P196.Actual196NongrowthAdjacency.FiveNineZeroStrongFourth.actual196_five_nine_zero_fourth_lower_history
      k W d hcanon prefix3
  have eqNine : 9+10*carry (columnSum q R) 4=2*columnSum q R 3+1+f := by
    simpa only [h3] using emittedQ
  obtain ⟨fZero,qChoice⟩ := nine_emission_select
    (columnSum q R 3) f (carry (columnSum q R) 4) qUpper fbit low4 eqNine
  obtain ⟨k4,R6,growingLower,s,J,canS,adS,JR,J5,clockS,nextS,joinS,growing,
    b,c,e,bbit,cbit,ebit,prefixS,lower0,lower1,lower2,lower3,
    upper1,upper2,upper3,upper4,lower4,reverseS,emittedS,small⟩ := deeper
  have J6 := source_room_six J R JR R7
  have bZero := actual_low_growing_bit ((k-1)-1) J b c e
    (columnSum q R 3) s J6 bbit ebit canS prefixS reverseS emittedS qChoice
  have lowPrefix : wordPrefix (columnSum s J) 3=[11,7,3] := by
    simpa only [bZero,Nat.mul_zero,Nat.add_zero] using prefixS
  have lowEmitted : columnSum q R 3=columnSum s J 3%10+(3+c)%10 := by
    simpa only [bZero,Nat.mul_zero,Nat.add_zero] using emittedS
  have sBound : columnSum s J 3≤18 :=
    adS.2.2.1 3 (Nat.lt_of_lt_of_le (by decide : 3<6) J6)
  have sourceChoice := low_fourth_source (columnSum s J 3) c e
    (columnSum q R 3) sBound cbit ebit reverseS lowEmitted qChoice
  refine ⟨earlier,k5,W7,currentLower,q,R,canQ,adQ,RW,R7,nextQ,joinQ,zeroQ,
    prefixQ,lowQ,highQ,state1,state2,state3,sizes,?_,
    f,fbit,fport,low4,reverseQ,emittedQ,qLower,qUpper,exception,fZero,qChoice⟩
  exact ⟨k4,R6,growingLower,s,J,canS,adS,JR,J5,clockS,nextS,joinS,growing,
    b,c,e,bbit,cbit,ebit,prefixS,lower0,lower1,lower2,lower3,
    upper1,upper2,upper3,upper4,lower4,reverseS,emittedS,small,
    J6,bZero,lowPrefix,sourceChoice⟩

theorem actual196_ten_eighteen_zero_eighteen_low_growing_history
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 4=[10,18,0,18]) :
    TenEighteenEarlierAt k W 0 d ∧ 6 ≤ k ∧ 7 ≤ W ∧ 14 ≤ columnSum d W 3 ∧
    ∃ (p : Nat → Nat) (L : Nat),
      Canonical (orbit 196 (k-1)) p L ∧ Admissible L (columnSum p L) ∧
      L=W ∧ 7≤L ∧ nextWidth (columnSum p L) L=W ∧
      (∀ i, i<W → nextColumns (columnSum p L) L i=columnSum d W i) ∧
      carry (columnSum p L) L=0 ∧ wordPrefix (columnSum p L) 3=[5,9,0] ∧
      [carry (columnSum p L) 0,carry (columnSum p L) 1,
       carry (columnSum p L) 2,carry (columnSum p L) 3]=[0,0,0,0] ∧
      [carry (columnSum p L) L,carry (columnSum p L) (L-1),
       carry (columnSum p L) (L-2),carry (columnSum p L) (L-3)]=[0,0,0,0] ∧
      actualState L (columnSum p L) 1=⟨0,0,0,-1,true⟩ ∧
      actualState L (columnSum p L) 2=⟨0,0,0,-1,true⟩ ∧
      actualState L (columnSum p L) 3=⟨0,0,0,-1,true⟩ ∧
      SevenColumn.NoOverflow [10,18,0,columnSum d W 3]
        (wordPrefix (columnSum p L) 4) 0 0 ∧
      (FiveNineEarlierAt (k-1) L 0 p ∧ 5 ≤ (k-1) ∧ 7 ≤ L ∧ 7 ≤ columnSum p L 3 ∧
    ∃ (q : Nat → Nat) (R : Nat),
      Canonical (orbit 196 ((k-1)-1)) q R ∧ Admissible R (columnSum q R) ∧
      R=L ∧ 7 ≤ R ∧ nextWidth (columnSum q R) R=L ∧
      (∀ i, i<L → nextColumns (columnSum q R) R i=columnSum p L i) ∧
      carry (columnSum q R) R=0 ∧ wordPrefix (columnSum q R) 3=[2,9,10] ∧
      [carry (columnSum q R) 0,carry (columnSum q R) 1,
       carry (columnSum q R) 2,carry (columnSum q R) 3]=[0,0,0,1] ∧
      [carry (columnSum q R) R,carry (columnSum q R) (R-1),
       carry (columnSum q R) (R-2),carry (columnSum q R) (R-3)]=[0,1,1,0] ∧
      actualState R (columnSum q R) 1=⟨0,0,1,-1,true⟩ ∧
      actualState R (columnSum q R) 2=⟨0,0,1,-1,true⟩ ∧
      actualState R (columnSum q R) 3=⟨0,1,0,-1,true⟩ ∧
      (R=5 ∨ 7≤R) ∧
      (4 ≤ ((k-1)-1) ∧ 6 ≤ R ∧ 3 ≤ columnSum q R 3 ∧
    ∃ (s : Nat → Nat) (J : Nat),
      Canonical (orbit 196 (((k-1)-1)-1)) s J ∧
      Admissible J (columnSum s J) ∧
      J+1 = R ∧ 5 ≤ J ∧ 3 ≤ ((k-1)-1)-1 ∧
      nextWidth (columnSum s J) J = R ∧
      (∀ i, i < R → nextColumns (columnSum s J) J i = columnSum q R i) ∧
      carry (columnSum s J) J = 1 ∧
      ∃ (b c e : Nat), b ≤ 1 ∧ c ≤ 1 ∧ e ≤ 1 ∧
        wordPrefix (columnSum s J) 3 = [11,7,3+9*b] ∧
        carry (columnSum s J) 0 = 0 ∧
        carry (columnSum s J) 1 = 1 ∧
        carry (columnSum s J) 2 = 0 ∧
        carry (columnSum s J) 3 = b ∧
        carry (columnSum s J) (J-1) = 0 ∧
        carry (columnSum s J) (J-2) = b ∧
        carry (columnSum s J) (J-3) = c ∧
        carry (columnSum s J) (J-4) = e ∧
        carry (columnSum s J) 4 = (columnSum s J 3+b)/10 ∧
        c = (columnSum s J 3+e)/10 ∧
        columnSum q R 3 =
          (columnSum s J 3+b)%10+(3+9*b+c)%10 ∧
        (R=6 → b=1 ∧ columnSum s J 3=7 ∧ c=0 ∧ columnSum q R 3=10) ∧
        6≤J ∧ b=0 ∧ wordPrefix (columnSum s J) 3=[11,7,3] ∧
        ((columnSum q R 3=4 ∧ columnSum s J 3=1+9*c) ∨
         (columnSum q R 3=9 ∧ columnSum s J 3=6+9*c))) ∧
      ∃ f : Nat, f≤1 ∧ f=carry (columnSum q R) (R-4) ∧
        carry (columnSum q R) 4=(columnSum q R 3+1)/10 ∧
        0=(columnSum q R 3+f)/10 ∧
        columnSum p L 3+10*carry (columnSum q R) 4=2*columnSum q R 3+1+f ∧
        3≤columnSum q R 3 ∧ columnSum q R 3≤9 ∧
        (columnSum q R 3=9 → f=0 ∧ columnSum p L 3=9) ∧
        f=0 ∧ (columnSum q R 3=4 ∨ columnSum q R 3=9)) ∧
      ∃ c : Nat, c<2 ∧ carry (columnSum p L) (L-4)=c ∧
        (columnSum p L 3+c)/10=0 ∧
        columnSum d W 3=columnSum p L 3%10+(columnSum p L 3+c)%10 ∧
        actualState L (columnSum p L) 4=⟨0,columnSum p L 3/10,c,-1,true⟩ ∧
        columnSum p L 3≤9 ∧ columnSum d W 3=2*columnSum p L 3+c ∧
        (columnSum p L 3=9 → c=0 ∧ columnSum d W 3=18) ∧
        columnSum p L 3=9 ∧ c=0 := by
  have h0 := congrArg (fun xs : List Nat => xs.getD 0 0) hprefix
  have h1 := congrArg (fun xs : List Nat => xs.getD 1 0) hprefix
  have h2 := congrArg (fun xs : List Nat => xs.getD 2 0) hprefix
  have h3 := congrArg (fun xs : List Nat => xs.getD 3 0) hprefix
  change columnSum d W 0=10 at h0
  change columnSum d W 1=18 at h1
  change columnSum d W 2=0 at h2
  change columnSum d W 3=18 at h3
  have prefix3 : wordPrefix (columnSum d W) 3=[10,18,0] := by
    rw [prefix_three,h0,h1,h2]
  obtain ⟨earlier,k6,W7,currentLower,p,L,canP,adP,LW,L7,nextP,joinP,zeroP,
    prefixP,lowP,highP,state1,state2,state3,rawNG,_oldDeeper,
    c,cbit,cport,reverseP,emittedP,state4,pUpper,linear,exception⟩ :=
    P196.Actual196NongrowthAdjacency.FiveNineZeroStrongFourth.actual196_ten_eighteen_zero_fourth_lower_history
      k W d hcanon prefix3
  have eqEighteen : 18=2*columnSum p L 3+c := by
    simpa only [h3] using linear
  obtain ⟨pNine,cZero⟩ := eighteen_emission_select (columnSum p L 3) c cbit eqEighteen
  have p0 := congrArg (fun xs : List Nat => xs.getD 0 0) prefixP
  have p1 := congrArg (fun xs : List Nat => xs.getD 1 0) prefixP
  have p2 := congrArg (fun xs : List Nat => xs.getD 2 0) prefixP
  change columnSum p L 0=5 at p0
  change columnSum p L 1=9 at p1
  change columnSum p L 2=0 at p2
  have prefixP4 : wordPrefix (columnSum p L) 4=[5,9,0,9] := by
    rw [prefix_four,p0,p1,p2,pNine]
  have stronger := actual196_five_nine_zero_nine_low_growing_history
    (k-1) L p canP prefixP4
  exact ⟨earlier,k6,W7,currentLower,p,L,canP,adP,LW,L7,nextP,joinP,zeroP,
    prefixP,lowP,highP,state1,state2,state3,rawNG,stronger,
    c,cbit,cport,reverseP,emittedP,state4,pUpper,linear,exception,pNine,cZero⟩

end P196.Actual196NongrowthAdjacency.FiveNineZeroNineLowGrowing

#print axioms P196.Actual196NongrowthAdjacency.FiveNineZeroNineLowGrowing.actual196_five_nine_zero_nine_low_growing_history
#print axioms P196.Actual196NongrowthAdjacency.FiveNineZeroNineLowGrowing.actual196_ten_eighteen_zero_eighteen_low_growing_history
