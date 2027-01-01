import Lean.PrivateName
import P196.Actual196NongrowthAdjacency.NineFourteenTenThreeReturnFrontier

/-! SOURCE_ONLY_UNCOMPILED. The actual zero-sixth fourth-three family.
The prior full first-four frontier is reused on its SAME witnesses.
The extra fifth cell excludes its third growing arm. No occurrence,
whole-family exclusion, closed cycle, or P196 resolution is asserted. -/
namespace P196.Actual196NongrowthAdjacency.NineFourteenTenThreeSixthHistory
open Lychrel196 DecimalDigits FoldedDecimal
open P196.Actual196NongrowthAdjacency.NineFourteenTenThreeReturnFrontier
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "threePrior[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.NineFourteenTenThreeReturnFrontier
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (supplier ++ n.getId))).raw⟩

private theorem first_pair
    (u A B L5 H5 L6 H6 : Nat) (hu : u<2)
    (c4 : threePrior[NgCell] A 1 1 (10-u) L5 H5)
    (c5 : threePrior[NgCell] B L5 H5 (9+u) L6 H6) :
    A=14 ∧ B=14-10*u ∧ L5=1 ∧ H5=1-u ∧ L6=1-u ∧ H6=u := by
  obtain ⟨aBound,l5Bound,h5Bound,aLow,aHigh,aEmit⟩ := c4
  obtain ⟨bBound,l6Bound,h6Bound,bLow,bHigh,bEmit⟩ := c5
  rcases (show u=0 ∨ u=1 by omega) with rfl | rfl <;> omega

private theorem second_pair
    (u A B L5 H5 L6 H6 : Nat) (hu : u<2)
    (c4 : threePrior[NgCell] A 0 0 14 L5 H5)
    (c5 : threePrior[NgCell] B L5 H5 (14-10*u) L6 H6) :
    A=7 ∧ B=7-5*u ∧ L5=0 ∧ H5=0 ∧ L6=0 ∧ H6=0 := by
  obtain ⟨aBound,l5Bound,h5Bound,aLow,aHigh,aEmit⟩ := c4
  obtain ⟨bBound,l6Bound,h6Bound,bLow,bHigh,bEmit⟩ := c5
  rcases (show u=0 ∨ u=1 by omega) with rfl | rfl <;> omega

private theorem third_pair
    (u A B L5 H5 L6 H6 : Nat) (hu : u<2)
    (c4 : threePrior[NgCell] A 0 1 7 L5 H5)
    (c5 : threePrior[NgCell] B L5 H5 (7-5*u) L6 H6) :
    A=13 ∧ B=13-3*u ∧ L5=1 ∧ H5=1 ∧ L6=1 ∧ H6=u := by
  obtain ⟨aBound,l5Bound,h5Bound,aLow,aHigh,aEmit⟩ := c4
  obtain ⟨bBound,l6Bound,h6Bound,bLow,bHigh,bEmit⟩ := c5
  rcases (show u=0 ∨ u=1 by omega) with rfl | rfl <;> omega

private theorem final_growing_pair
    (u A B H5 H6 : Nat) (hu : u<2)
    (_aBound : A≤18) (bBound : B≤18) (h5Bound : H5≤1) (h6Bound : H6≤1)
    (reverse4 : 0=(A+H5)/10)
    (emission4 : 13=(A+1)%10+9)
    (reverse5 : H5=(B+H6)/10)
    (emission5 : 13-3*u=(B+(A+1)/10)%10+(A+H5)%10) :
    ∃ v, v≤1 ∧ v≤u ∧ A=3 ∧ B=9-2*u+9*v ∧
      B/10=v ∧ H5=1-u+v ∧ (u=0 → H6=1) := by
  have aThree : A=3 := by omega
  rw [aThree] at emission5
  change 13-3*u=B%10+(3+H5)%10 at emission5
  rcases (show u=0 ∨ u=1 by omega) with uZero | uOne
  · have selected : B=9 ∧ H5=1 ∧ H6=1 := by
      rw [uZero] at emission5
      rcases (show H5=0 ∨ H5=1 by omega) with hZero | hOne
      · rw [hZero] at emission5
        omega
      · rw [hOne] at emission5 reverse5
        omega
    refine ⟨0,by decide,by omega,aThree,?_,?_,?_,?_⟩
    all_goals omega
  · have selected : B=7+9*H5 := by
      rw [uOne] at emission5
      rcases (show H5=0 ∨ H5=1 by omega) with hZero | hOne <;> omega
    refine ⟨H5,h5Bound,by omega,aThree,?_,?_,?_,?_⟩
    all_goals omega

def OriginalThreeHistory (k W : Nat) (d : Nat → Nat) : Prop :=
    14 ≤ k ∧ 10 ≤ W ∧
      ∃ p q r : Nat → Nat, ∃ N : Nat,
        Canonical (orbit 196 (k-1)) p W ∧
        Canonical (orbit 196 (k-2)) q W ∧
        Canonical (orbit 196 (k-3)) r N ∧
        Admissible W (columnSum p W) ∧
        Admissible W (columnSum q W) ∧
        Admissible N (columnSum r N) ∧ 9 ≤ N ∧
        carry (columnSum p W) W = 0 ∧
        carry (columnSum q W) W = 0 ∧
        nextWidth (columnSum p W) W = W ∧
        nextWidth (columnSum q W) W = W ∧
        nextWidth (columnSum r N) N = W ∧
        (∀ i : Nat, i < W →
          nextColumns (columnSum p W) W i = columnSum d W i) ∧
        (∀ i : Nat, i < W →
          nextColumns (columnSum q W) W i = columnSum p W i) ∧
        (∀ i : Nat, i < W →
          nextColumns (columnSum r N) N i = columnSum q W i) ∧
        [columnSum p W 0,columnSum p W 1,columnSum p W 2,columnSum p W 3] =
          [4,17,4,11] ∧
        [carry (columnSum p W) 0,carry (columnSum p W) 1,
          carry (columnSum p W) 2,carry (columnSum p W) 3,carry (columnSum p W) 4] =
          [0,0,1,0,1] ∧
        [carry (columnSum p W) W,carry (columnSum p W) (W-1),
          carry (columnSum p W) (W-2),carry (columnSum p W) (W-3),carry (columnSum p W) (W-4)] =
          [0,1,0,1,1] ∧
        [columnSum q W 0,columnSum q W 1,columnSum q W 2,columnSum q W 3] =
          [2,8,12,5] ∧
        [carry (columnSum q W) 0,carry (columnSum q W) 1,
          carry (columnSum q W) 2,carry (columnSum q W) 3,carry (columnSum q W) 4] =
          [0,0,0,1,0] ∧
        [carry (columnSum q W) W,carry (columnSum q W) (W-1),
          carry (columnSum q W) (W-2),carry (columnSum q W) (W-3),carry (columnSum q W) (W-4)] =
          [0,0,1,0,0] ∧
        ((carry (columnSum r N) N = 0 ∧ N = W ∧ 16 ≤ k ∧
          [columnSum r N 0,columnSum r N 1,columnSum r N 2,columnSum r N 3] =
            [1,4,6,2] ∧
          [carry (columnSum r N) 0,carry (columnSum r N) 1,
            carry (columnSum r N) 2,carry (columnSum r N) 3,carry (columnSum r N) 4] =
            [0,0,0,0,0] ∧
          [carry (columnSum r N) N,carry (columnSum r N) (N-1),
            carry (columnSum r N) (N-2),carry (columnSum r N) (N-3),carry (columnSum r N) (N-4)] =
            [0,0,0,0,1] ∧
          ∃ s : Nat → Nat, ∃ M : Nat,
            Canonical (orbit 196 (k-4)) s M ∧ Admissible M (columnSum s M) ∧
            9 ≤ M ∧ M+1 = N ∧ carry (columnSum s M) M = 1 ∧
            nextWidth (columnSum s M) M = N ∧
            (∀ i : Nat, i < N →
              nextColumns (columnSum s M) M i = columnSum r N i) ∧
            ∃ b : Nat, b ≤ 1 ∧
              [columnSum s M 0,columnSum s M 1,columnSum s M 2,columnSum s M 3] =
                [10,3+9*b,12,9] ∧
              [carry (columnSum s M) 0,carry (columnSum s M) 1,
                carry (columnSum s M) 2,carry (columnSum s M) 3,carry (columnSum s M) 4] =
                [0,1,b,1,1] ∧
              [carry (columnSum s M) M,carry (columnSum s M) (M-1),
                carry (columnSum s M) (M-2),carry (columnSum s M) (M-3),carry (columnSum s M) (M-4)] =
                [1,b,1,0,0]) ∨
         (carry (columnSum r N) N = 1 ∧ N+1 = W ∧
          ∃ z : Nat, z ≤ 1 ∧ z = carry (columnSum r N) (N-1) ∧
            [columnSum r N 0,columnSum r N 1,columnSum r N 2,columnSum r N 3] =
              [11,6+9*z,15,9] ∧
            [carry (columnSum r N) 0,carry (columnSum r N) 1,
              carry (columnSum r N) 2,carry (columnSum r N) 3,carry (columnSum r N) 4] =
              [0,1,z,1,1] ∧
            [carry (columnSum r N) N,carry (columnSum r N) (N-1),
              carry (columnSum r N) (N-2),carry (columnSum r N) (N-3),carry (columnSum r N) (N-4)] =
              [1,z,1,0,0]))

def ThreeSixthEarlierHistory (t W u : Nat) (d : Nat → Nat) : Prop :=
  OriginalThreeHistory t W d ∧
    Canonical (orbit 196 t) d W ∧ 6≤W ∧ u<2 ∧
    [columnSum d W 0,columnSum d W 1,columnSum d W 2,
      columnSum d W 3,columnSum d W 4,columnSum d W 5]=[9,14,10,3,10-u,9+u] ∧
    16≤t ∧ 10≤W ∧
    ∃ p q r s : Nat → Nat, ∃ M b v n : Nat,
      Canonical (orbit 196 (t-1)) p W ∧
      Canonical (orbit 196 (t-2)) q W ∧
      Canonical (orbit 196 (t-3)) r W ∧
      Canonical (orbit 196 (t-4)) s M ∧
      Admissible W (columnSum p W) ∧ Admissible W (columnSum q W) ∧
      Admissible W (columnSum r W) ∧ Admissible M (columnSum s M) ∧
      9≤M ∧ M+1=W ∧ b≤1 ∧ v≤1 ∧ v≤u ∧ n≤1 ∧ (u=0 → n=1) ∧
      carry (columnSum p W) W=0 ∧ carry (columnSum q W) W=0 ∧
      carry (columnSum r W) W=0 ∧ carry (columnSum s M) M=1 ∧
      nextWidth (columnSum p W) W=W ∧ nextWidth (columnSum q W) W=W ∧
      nextWidth (columnSum r W) W=W ∧ nextWidth (columnSum s M) M=W ∧
      (∀ i, i<W → nextColumns (columnSum p W) W i=columnSum d W i) ∧
      (∀ i, i<W → nextColumns (columnSum q W) W i=columnSum p W i) ∧
      (∀ i, i<W → nextColumns (columnSum r W) W i=columnSum q W i) ∧
      (∀ i, i<W → nextColumns (columnSum s M) M i=columnSum r W i) ∧
      [columnSum p W 0,columnSum p W 1,columnSum p W 2,
        columnSum p W 3,columnSum p W 4,columnSum p W 5]=[4,17,4,11,14,14-10*u] ∧
      [columnSum q W 0,columnSum q W 1,columnSum q W 2,
        columnSum q W 3,columnSum q W 4,columnSum q W 5]=[2,8,12,5,7,7-5*u] ∧
      [columnSum r W 0,columnSum r W 1,columnSum r W 2,
        columnSum r W 3,columnSum r W 4,columnSum r W 5]=[1,4,6,2,13,13-3*u] ∧
      [columnSum s M 0,columnSum s M 1,columnSum s M 2,
        columnSum s M 3,columnSum s M 4,columnSum s M 5]=[10,3+9*b,12,9,3,9-2*u+9*v] ∧
      [carry (columnSum p W) 0,carry (columnSum p W) 1,carry (columnSum p W) 2,
        carry (columnSum p W) 3,carry (columnSum p W) 4,carry (columnSum p W) 5,
        carry (columnSum p W) 6]=[0,0,1,0,1,1,1-u] ∧
      [carry (columnSum p W) W,carry (columnSum p W) (W-1),carry (columnSum p W) (W-2),
        carry (columnSum p W) (W-3),carry (columnSum p W) (W-4),
        carry (columnSum p W) (W-5),carry (columnSum p W) (W-6)]=[0,1,0,1,1,1-u,u] ∧
      [carry (columnSum q W) 0,carry (columnSum q W) 1,carry (columnSum q W) 2,
        carry (columnSum q W) 3,carry (columnSum q W) 4,carry (columnSum q W) 5,
        carry (columnSum q W) 6]=[0,0,0,1,0,0,0] ∧
      [carry (columnSum q W) W,carry (columnSum q W) (W-1),carry (columnSum q W) (W-2),
        carry (columnSum q W) (W-3),carry (columnSum q W) (W-4),
        carry (columnSum q W) (W-5),carry (columnSum q W) (W-6)]=[0,0,1,0,0,0,0] ∧
      [carry (columnSum r W) 0,carry (columnSum r W) 1,carry (columnSum r W) 2,
        carry (columnSum r W) 3,carry (columnSum r W) 4,carry (columnSum r W) 5,
        carry (columnSum r W) 6]=[0,0,0,0,0,1,1] ∧
      [carry (columnSum r W) W,carry (columnSum r W) (W-1),carry (columnSum r W) (W-2),
        carry (columnSum r W) (W-3),carry (columnSum r W) (W-4),
        carry (columnSum r W) (W-5),carry (columnSum r W) (W-6)]=[0,0,0,0,1,1,u] ∧
      [carry (columnSum s M) 0,carry (columnSum s M) 1,carry (columnSum s M) 2,
        carry (columnSum s M) 3,carry (columnSum s M) 4,carry (columnSum s M) 5,
        carry (columnSum s M) 6]=[0,1,b,1,1,0,v] ∧
      [carry (columnSum s M) M,carry (columnSum s M) (M-1),carry (columnSum s M) (M-2),
        carry (columnSum s M) (M-3),carry (columnSum s M) (M-4),
        carry (columnSum s M) (M-5),carry (columnSum s M) (M-6)]=[1,b,1,0,0,1-u+v,n]

theorem actual_nine_fourteen_ten_three_sixth_history
    (t W u : Nat) (d : Nat → Nat) (room : 6≤W) (hu : u<2)
    (can : Canonical (orbit 196 t) d W)
    (word : [columnSum d W 0,columnSum d W 1,columnSum d W 2,
      columnSum d W 3,columnSum d W 4,columnSum d W 5]=[9,14,10,3,10-u,9+u]) :
    ThreeSixthEarlierHistory t W u d := by
  have d0 : columnSum d W 0=9 := congrArg (fun xs : List Nat => xs.getD 0 0) word
  have d1 : columnSum d W 1=14 := congrArg (fun xs : List Nat => xs.getD 1 0) word
  have d2 : columnSum d W 2=10 := congrArg (fun xs : List Nat => xs.getD 2 0) word
  have d3 : columnSum d W 3=3 := congrArg (fun xs : List Nat => xs.getD 3 0) word
  have d4 : columnSum d W 4=10-u := congrArg (fun xs : List Nat => xs.getD 4 0) word
  have d5 : columnSum d W 5=9+u := congrArg (fun xs : List Nat => xs.getD 5 0) word
  have history := actual196_nine_fourteen_ten_three_return_frontier
    t W d can (by omega) d0 d1 d2 d3
  have retained : OriginalThreeHistory t W d := history
  obtain ⟨_clock,wide,p,q,r,N,canP,canQ,canR,adP,adQ,adR,roomN,
    modeP,modeQ,widthP,widthQ,widthR,mapP,mapQ,mapR,
    wordP,lowP,highP,wordQ,lowQ,highQ,branches⟩ := history
  have pLow4 : carry (columnSum p W) 4=1 :=
    congrArg (fun xs : List Nat => xs.getD 4 0) lowP
  have pHigh4 : carry (columnSum p W) (W-4)=1 :=
    congrArg (fun xs : List Nat => xs.getD 4 0) highP
  have pCell4 := threePrior[ng_cell] (columnSum p W) W 4 1 1 (10-u)
    adP (by omega) modeP pLow4 pHigh4 ((mapP 4 (by omega)).trans d4)
  have pCell5 := threePrior[ng_cell] (columnSum p W) W 5
    (carry (columnSum p W) 5) (carry (columnSum p W) (W-5)) (9+u)
    adP (by omega) modeP rfl rfl ((mapP 5 (by omega)).trans d5)
  obtain ⟨p4,p5,pL5,pH5,pL6,pH6⟩ :=
    first_pair u _ _ _ _ _ _ hu pCell4 pCell5
  have qLow4 : carry (columnSum q W) 4=0 :=
    congrArg (fun xs : List Nat => xs.getD 4 0) lowQ
  have qHigh4 : carry (columnSum q W) (W-4)=0 :=
    congrArg (fun xs : List Nat => xs.getD 4 0) highQ
  have qCell4 := threePrior[ng_cell] (columnSum q W) W 4 0 0 14
    adQ (by omega) modeQ qLow4 qHigh4 ((mapQ 4 (by omega)).trans p4)
  have qCell5 := threePrior[ng_cell] (columnSum q W) W 5
    (carry (columnSum q W) 5) (carry (columnSum q W) (W-5)) (14-10*u)
    adQ (by omega) modeQ rfl rfl ((mapQ 5 (by omega)).trans p5)
  obtain ⟨q4,q5,qL5,qH5,qL6,qH6⟩ :=
    second_pair u _ _ _ _ _ _ hu qCell4 qCell5
  rcases branches with nongrowing | growing
  · obtain ⟨modeR,sameN,clock16,wordR,lowR,highR,
      s,M,canS,adS,roomM,sameM,modeS,widthS,mapS,
      b,bBound,wordS,lowS,highS⟩ := nongrowing
    subst N
    have rLow4 : carry (columnSum r W) 4=0 :=
      congrArg (fun xs : List Nat => xs.getD 4 0) lowR
    have rHigh4 : carry (columnSum r W) (W-4)=1 :=
      congrArg (fun xs : List Nat => xs.getD 4 0) highR
    have rCell4 := threePrior[ng_cell] (columnSum r W) W 4 0 1 7
      adR (by omega) modeR rLow4 rHigh4 ((mapR 4 (by omega)).trans q4)
    have rCell5 := threePrior[ng_cell] (columnSum r W) W 5
      (carry (columnSum r W) 5) (carry (columnSum r W) (W-5)) (7-5*u)
      adR (by omega) modeR rfl rfl ((mapR 5 (by omega)).trans q5)
    obtain ⟨r4,r5,rL5,rH5,rL6,rH6⟩ :=
      third_pair u _ _ _ _ _ _ hu rCell4 rCell5
    have s3 : columnSum s M 3=9 :=
      congrArg (fun xs : List Nat => xs.getD 3 0) wordS
    have sLow4 : carry (columnSum s M) 4=1 :=
      congrArg (fun xs : List Nat => xs.getD 4 0) lowS
    have sHigh4 : carry (columnSum s M) (M-4)=0 :=
      congrArg (fun xs : List Nat => xs.getD 4 0) highS
    have sLow5def : carry (columnSum s M) 5=(columnSum s M 4+1)/10 := by
      change (columnSum s M 4+carry (columnSum s M) 4)/10=_
      rw [sLow4]
    have reverse4 := threePrior[high_transition]
      (columnSum s M) M 4 adS (by omega)
    change carry (columnSum s M) (M-4)=
      (columnSum s M 4+carry (columnSum s M) (M-5))/10 at reverse4
    rw [sHigh4] at reverse4
    have emission4 := threePrior[growing_emission]
      (columnSum s M) M 4 adS (by decide) (by omega) modeS
    change nextColumns (columnSum s M) M 4=
      (columnSum s M 4+carry (columnSum s M) 4)%10+
      (columnSum s M 3+carry (columnSum s M) (M-4))%10 at emission4
    have sOut4 := (mapS 4 (by omega)).trans r4
    rw [sOut4,sLow4,s3,sHigh4] at emission4
    change 13=(columnSum s M 4+1)%10+9 at emission4
    let n := carry (columnSum s M) (M-6)
    have nBound : n≤1 :=
      carry_bounded (columnSum s M) M adS.2.2.1 (M-6) (Nat.sub_le _ _)
    have reverse5 := threePrior[high_transition]
      (columnSum s M) M 5 adS (by omega)
    change carry (columnSum s M) (M-5)=(columnSum s M 5+n)/10 at reverse5
    have emission5 := threePrior[growing_emission]
      (columnSum s M) M 5 adS (by decide) (by omega) modeS
    change nextColumns (columnSum s M) M 5=
      (columnSum s M 5+carry (columnSum s M) 5)%10+
      (columnSum s M 4+carry (columnSum s M) (M-5))%10 at emission5
    have sOut5 := (mapS 5 (by omega)).trans r5
    rw [sOut5,sLow5def] at emission5
    obtain ⟨v,vBound,vLe,s4,s5,lowDiv,sH5,zeroN⟩ :=
      final_growing_pair u (columnSum s M 4) (columnSum s M 5)
        (carry (columnSum s M) (M-5)) n hu
        (adS.2.2.1 4 (by omega)) (adS.2.2.1 5 (by omega))
        (carry_bounded (columnSum s M) M adS.2.2.1 (M-5) (Nat.sub_le _ _))
        nBound reverse4 emission4 reverse5 emission5
    have sL5 : carry (columnSum s M) 5=0 := by
      rw [sLow5def,s4] <;> decide
    have sL6 : carry (columnSum s M) 6=v := by
      change (columnSum s M 5+carry (columnSum s M) 5)/10=v
      rw [sL5]
      exact lowDiv
    refine ⟨retained,can,room,hu,word,clock16,wide,p,q,r,s,M,b,v,n,
      canP,canQ,canR,canS,adP,adQ,adR,adS,roomM,sameM,
      bBound,vBound,vLe,nBound,zeroN,modeP,modeQ,modeR,modeS,
      widthP,widthQ,widthR,widthS,mapP,mapQ,mapR,mapS,
      ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · simpa only [p4,p5] using
        congrArg (fun xs : List Nat => xs++[columnSum p W 4,columnSum p W 5]) wordP
    · simpa only [q4,q5] using
        congrArg (fun xs : List Nat => xs++[columnSum q W 4,columnSum q W 5]) wordQ
    · simpa only [r4,r5] using
        congrArg (fun xs : List Nat => xs++[columnSum r W 4,columnSum r W 5]) wordR
    · simpa only [s4,s5] using
        congrArg (fun xs : List Nat => xs++[columnSum s M 4,columnSum s M 5]) wordS
    · simpa only [pL5,pL6] using
        congrArg (fun xs : List Nat => xs++[carry (columnSum p W) 5,carry (columnSum p W) 6]) lowP
    · simpa only [pH5,pH6] using
        congrArg (fun xs : List Nat => xs++[carry (columnSum p W) (W-5),carry (columnSum p W) (W-6)]) highP
    · simpa only [qL5,qL6] using
        congrArg (fun xs : List Nat => xs++[carry (columnSum q W) 5,carry (columnSum q W) 6]) lowQ
    · simpa only [qH5,qH6] using
        congrArg (fun xs : List Nat => xs++[carry (columnSum q W) (W-5),carry (columnSum q W) (W-6)]) highQ
    · simpa only [rL5,rL6] using
        congrArg (fun xs : List Nat => xs++[carry (columnSum r W) 5,carry (columnSum r W) 6]) lowR
    · simpa only [rH5,rH6] using
        congrArg (fun xs : List Nat => xs++[carry (columnSum r W) (W-5),carry (columnSum r W) (W-6)]) highR
    · simpa only [sL5,sL6] using
        congrArg (fun xs : List Nat => xs++[carry (columnSum s M) 5,carry (columnSum s M) 6]) lowS
    · simpa only [sH5] using
        congrArg (fun xs : List Nat => xs++[carry (columnSum s M) (M-5),carry (columnSum s M) (M-6)]) highS
  · obtain ⟨modeR,_sameN,z,_zBound,_zIdentity,wordR,_lowR,highR⟩ := growing
    have r3 : columnSum r N 3=9 :=
      congrArg (fun xs : List Nat => xs.getD 3 0) wordR
    have rHigh4 : carry (columnSum r N) (N-4)=0 :=
      congrArg (fun xs : List Nat => xs.getD 4 0) highR
    have emission := threePrior[growing_emission]
      (columnSum r N) N 4 adR (by decide) (by omega) modeR
    change nextColumns (columnSum r N) N 4=
      (columnSum r N 4+carry (columnSum r N) 4)%10+
      (columnSum r N 3+carry (columnSum r N) (N-4))%10 at emission
    have out := (mapR 4 (by omega)).trans q4
    rw [out,r3,rHigh4] at emission
    exfalso
    omega

#print axioms actual_nine_fourteen_ten_three_sixth_history
end P196.Actual196NongrowthAdjacency.NineFourteenTenThreeSixthHistory
