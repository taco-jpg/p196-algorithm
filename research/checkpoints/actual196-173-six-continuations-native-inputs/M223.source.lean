import Lean
import P196.Actual196NongrowthAdjacency.TenEighteenNineTenIncoming
import P196.Actual196NongrowthAdjacency.TenEighteenNineHigherIncoming

/-! SOURCE_ONLY_UNCOMPILED. The complete arbitrary-fourth1018 classifier
is retained on its SAME predecessor. The new neutral11/12 entrance selects
fourth15/16 there. Both complete accepted deeper history contracts are reused;
their CP151 exclusions and CP152 ancestry are not reproved. -/
namespace P196.Actual196NongrowthAdjacency.TenEighteenNineElevenTwelveIncoming
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection
open Agent107.FoldedTransducer
open Direct196Overflow.BTenEighteenZeroNineReturn
open Actual196TwoFourteenOuterAncestry

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

macro "neutralElevenBase[" n:ident "]" : term =>
  pure <| Lean.mkIdent <| Lean.mkPrivateNameCore
    `P196.Direct196Overflow.BTenEighteenZeroNineReturn
    (`Direct196Overflow.BTenEighteenZeroNineReturn ++ n.getId)

macro "neutralElevenFifteen[" n:ident "]" : term =>
  pure <| Lean.mkIdent <| Lean.mkPrivateNameCore
    `P196.Actual196NongrowthAdjacency.TenEighteenNineTenIncoming
    (`P196.Actual196NongrowthAdjacency.TenEighteenNineTenIncoming ++ n.getId)

macro "neutralElevenHigh[" n:ident "]" : term =>
  pure <| Lean.mkIdent <| Lean.mkPrivateNameCore
    `P196.Actual196NongrowthAdjacency.TenEighteenNineHigherIncoming
    (`P196.Actual196NongrowthAdjacency.TenEighteenNineHigherIncoming ++ n.getId)

private abbrev prefix_three_four := neutralElevenBase[prefix_three_four]
private abbrev fifteen_history := neutralElevenFifteen[five_nine_four_fifteen_from_history]
private abbrev high_history := neutralElevenHigh[five_nine_four_high_from_history]

private theorem eleven_twelve_reverse_one_source
    (y x c : Nat) (hy : y=11 ∨ y=12) (hc : c<2)
    (reverse : (x+c)/10=1)
    (emission : y=x%10+(x+c)%10) :
    (y=11 ∧ x=15 ∧ c=1) ∨ (y=12 ∧ x=16 ∧ c=0) := by
  omega

def FifteenEarlierHistory (t n : Nat) (d : Nat → Nat) : Prop :=
    FiveNineEarlierAt t n 1 d ∧ 8 ≤ n ∧
    ∃ (q : Nat → Nat) (R : Nat),
      Canonical (orbit 196 (t-1)) q R ∧ Admissible R (columnSum q R) ∧
      R=n ∧ 8 ≤ R ∧ nextWidth (columnSum q R) R=n ∧
      (∀ i, i<n → nextColumns (columnSum q R) R i=columnSum d n i) ∧
      carry (columnSum q R) R=0 ∧
      wordPrefix (columnSum q R) 4=[2,14,11,17] ∧
      [carry (columnSum q R) 0,carry (columnSum q R) 1,
       carry (columnSum q R) 2,carry (columnSum q R) 3,
       carry (columnSum q R) 4]=[0,0,1,1,1] ∧
      [carry (columnSum q R) R,carry (columnSum q R) (R-1),
       carry (columnSum q R) (R-2),carry (columnSum q R) (R-3),
       carry (columnSum q R) (R-4)]=[0,1,1,1,0] ∧
      actualState R (columnSum q R) 1=⟨0,0,1,-1,true⟩ ∧
      actualState R (columnSum q R) 2=⟨0,1,1,-1,true⟩ ∧
      actualState R (columnSum q R) 3=⟨0,1,1,-1,true⟩ ∧
      actualState R (columnSum q R) 4=⟨0,1,0,-1,true⟩ ∧
      carry (columnSum q R) 4=(columnSum q R 3+1)/10 ∧
      1=(columnSum q R 3+carry (columnSum q R) (R-4))/10 ∧
      columnSum d n 3+10*(carry (columnSum q R) 4+1)=
        2*columnSum q R 3+1+carry (columnSum q R) (R-4) ∧
      TwoFourteenIncomingHistory (t-1) R q

def HighEarlierHistory (t n : Nat) (d : Nat → Nat) : Prop :=
    FiveNineEarlierAt t n 1 d ∧ 8≤n ∧
    ∃ (q : Nat → Nat) (R : Nat),
      Canonical (orbit 196 (t-1)) q R ∧ Admissible R (columnSum q R) ∧
      R=n ∧ 8≤R ∧ nextWidth (columnSum q R) R=n ∧
      (∀ i, i<n → nextColumns (columnSum q R) R i=columnSum d n i) ∧
      carry (columnSum q R) R=0 ∧
      ((columnSum d n 3=16 ∧
        wordPrefix (columnSum q R) 4=[2,14,11,17] ∧
        [carry (columnSum q R) 0,carry (columnSum q R) 1,
         carry (columnSum q R) 2,carry (columnSum q R) 3,
         carry (columnSum q R) 4]=[0,0,1,1,1] ∧
        [carry (columnSum q R) R,carry (columnSum q R) (R-1),
         carry (columnSum q R) (R-2),carry (columnSum q R) (R-3),
         carry (columnSum q R) (R-4)]=[0,1,1,1,1] ∧
        actualState R (columnSum q R) 1=⟨0,0,1,-1,true⟩ ∧
        actualState R (columnSum q R) 2=⟨0,1,1,-1,true⟩ ∧
        actualState R (columnSum q R) 3=⟨0,1,1,-1,true⟩ ∧
        actualState R (columnSum q R) 4=⟨0,1,1,-1,true⟩ ∧
        carry (columnSum q R) 4=(columnSum q R 3+1)/10 ∧
        1=(columnSum q R 3+carry (columnSum q R) (R-4))/10 ∧
        columnSum d n 3+10*(carry (columnSum q R) 4+1)=
          2*columnSum q R 3+1+carry (columnSum q R) (R-4) ∧
        TwoFourteenIncomingHistory (t-1) R q) ∨
       (columnSum d n 3=17 ∧
        wordPrefix (columnSum q R) 4=[2,9,12,8] ∧
        [carry (columnSum q R) 0,carry (columnSum q R) 1,
         carry (columnSum q R) 2,carry (columnSum q R) 3,
         carry (columnSum q R) 4]=[0,0,0,1,0] ∧
        [carry (columnSum q R) R,carry (columnSum q R) (R-1),
         carry (columnSum q R) (R-2),carry (columnSum q R) (R-3),
         carry (columnSum q R) (R-4)]=[0,1,1,0,0] ∧
        actualState R (columnSum q R) 1=⟨0,0,1,-1,true⟩ ∧
        actualState R (columnSum q R) 2=⟨0,0,1,-1,true⟩ ∧
        actualState R (columnSum q R) 3=⟨0,1,0,-1,true⟩ ∧
        actualState R (columnSum q R) 4=⟨0,0,0,-1,true⟩ ∧
        carry (columnSum q R) 4=(columnSum q R 3+1)/10 ∧
        0=(columnSum q R 3+carry (columnSum q R) (R-4))/10 ∧
        columnSum d n 3+10*(carry (columnSum q R) 4+0)=
          2*columnSum q R 3+1+carry (columnSum q R) (R-4)))

def SelectedEarlierHistory (t n z : Nat) (d : Nat → Nat) : Prop :=
    FiveNineEarlierAt t n 1 d ∧ 8 ≤ n ∧
    ∃ (q : Nat → Nat) (R : Nat),
      Canonical (orbit 196 (t-1)) q R ∧ Admissible R (columnSum q R) ∧
      R=n ∧ 8 ≤ R ∧ nextWidth (columnSum q R) R=n ∧
      (∀ i, i<n → nextColumns (columnSum q R) R i=columnSum d n i) ∧
      carry (columnSum q R) R=0 ∧
      wordPrefix (columnSum q R) 4=[2,14,11,17] ∧
      [carry (columnSum q R) 0,carry (columnSum q R) 1,
       carry (columnSum q R) 2,carry (columnSum q R) 3,
       carry (columnSum q R) 4]=[0,0,1,1,1] ∧
      [carry (columnSum q R) R,carry (columnSum q R) (R-1),
       carry (columnSum q R) (R-2),carry (columnSum q R) (R-3),
       carry (columnSum q R) (R-4)]=[0,1,1,1,z] ∧
      actualState R (columnSum q R) 1=⟨0,0,1,-1,true⟩ ∧
      actualState R (columnSum q R) 2=⟨0,1,1,-1,true⟩ ∧
      actualState R (columnSum q R) 3=⟨0,1,1,-1,true⟩ ∧
      actualState R (columnSum q R) 4=⟨0,1,z,-1,true⟩ ∧
      carry (columnSum q R) 4=(columnSum q R 3+1)/10 ∧
      1=(columnSum q R 3+carry (columnSum q R) (R-4))/10 ∧
      columnSum d n 3+10*(carry (columnSum q R) 4+1)=
        2*columnSum q R 3+1+carry (columnSum q R) (R-4) ∧
      TwoFourteenIncomingHistory (t-1) R q

def ElevenTwelveHistory (t n : Nat) (d : Nat → Nat) : Prop :=
  5≤n ∧ 5≤t ∧ (1=1 → 6≤n) ∧ ∃ (r : Nat → Nat) (R : Nat),
    Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧
    R=n ∧ 5≤R ∧ nextWidth (columnSum r R) R=n ∧
    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    carry (columnSum r R) R=0 ∧ wordPrefix (columnSum r R) 3=[5,9,4*1] ∧
    carry (columnSum r R) 1=0 ∧ carry (columnSum r R) (R-1)=0 ∧
    carry (columnSum r R) 2=0 ∧ carry (columnSum r R) (R-2)=0 ∧
    carry (columnSum r R) 3=0 ∧ carry (columnSum r R) (R-3)=1 ∧
    actualState R (columnSum r R) 1=⟨0,0,0,-1,true⟩ ∧
    actualState R (columnSum r R) 2=⟨0,0,0,-1,true⟩ ∧
    actualState R (columnSum r R) 3=⟨0,0,1,-1,true⟩ ∧
    SevenColumn.NoOverflow [10,18,9*1,columnSum d n 3]
      (wordPrefix (columnSum r R) 4) 0 0 ∧
    FiveNineEarlierAt (t-1) R 1 r ∧
    ∃ c : Nat,c<2 ∧ carry (columnSum r R) (R-4)=c ∧
      SevenColumn.carry (columnSum r R 3) c=1 ∧
      columnSum d n 3=columnSum r R 3%10+(columnSum r R 3+c)%10 ∧
      actualState R (columnSum r R) 4=⟨0,columnSum r R 3/10,c,-1,true⟩ ∧
    8 ≤ n ∧ 8 ≤ R ∧ carry (columnSum r R) 4 = 1 ∧
    ∃ z : Nat, z < 2 ∧ Canonical (orbit 196 t) d n ∧
      columnSum d n 3 = 11+z ∧ columnSum r R 3 = 15+z ∧ c = 1-z ∧
      wordPrefix (columnSum d n) 4 = [10,18,9,11+z] ∧
      wordPrefix (columnSum r R) 4 = [5,9,4,15+z] ∧
      [carry (columnSum r R) 0,carry (columnSum r R) 1,
       carry (columnSum r R) 2,carry (columnSum r R) 3,
       carry (columnSum r R) 4] = [0,0,0,0,1] ∧
      [carry (columnSum r R) R,carry (columnSum r R) (R-1),
       carry (columnSum r R) (R-2),carry (columnSum r R) (R-3),
       carry (columnSum r R) (R-4)] = [0,0,0,1,1-z] ∧
      actualState R (columnSum r R) 4 = ⟨0,1,1-z,-1,true⟩ ∧
      (z = 0 → FifteenEarlierHistory (t-1) R r) ∧
      (z = 1 → HighEarlierHistory (t-1) R r) ∧
      SelectedEarlierHistory (t-1) R z r

private theorem selected_sixteen_history
    (t n : Nat) (d : Nat → Nat)
    (fourth : columnSum d n 3=16) (history : HighEarlierHistory t n d) :
    SelectedEarlierHistory t n 1 d := by
  unfold HighEarlierHistory at history
  rcases history with
    ⟨original,room,q,R,canQ,adQ,widthQ,roomQ,nextQ,joinQ,zeroQ,alternatives⟩
  rcases alternatives with left | right
  · rcases left with
      ⟨_sixteen,headQ,lowQ,highQ,state1,state2,state3,state4,
        lowerEquation,upperEquation,emission,older⟩
    exact ⟨original,room,q,R,canQ,adQ,widthQ,roomQ,nextQ,joinQ,zeroQ,
      headQ,lowQ,highQ,state1,state2,state3,state4,
      lowerEquation,upperEquation,emission,older⟩
  · have seventeen := right.1
    omega


theorem actual196_ten_eighteen_nine_eleven_twelve_incoming_history
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 3=[10,18,9])
    (hfourth : columnSum d W 3=11 ∨ columnSum d W 3=12) :
    ElevenTwelveHistory k W d := by
  have outer := previous_ten_eighteen_zero_or_nine k W 1 d
    (by decide) hcanon (by simpa only [Nat.mul_one] using hprefix)
  unfold TenEighteenEarlierAt at outer
  rcases outer with
    ⟨W5,clock,W6,p,L,canP,adP,widthP,
      roomP,nextP,joinP,zeroP,headP,lowP1,farP1,lowP2,
      farP2,lowP3,farP3,stateP1,stateP2,stateP3,rawP,older,
      c,cbit,farP4,reverseP,emittedP,stateP4⟩
  have room6 : 6≤W := W6 rfl
  have reverse : (columnSum p L 3+c)/10=1 := reverseP
  have profile := eleven_twelve_reverse_one_source
    (columnSum d W 3) (columnSum p L 3) c hfourth cbit reverse emittedP
  have finish
      (z : Nat) (zbit : z<2)
      (current : columnSum d W 3=11+z)
      (source : columnSum p L 3=15+z) (cut : c=1-z)
      (room8 : 8≤L)
      (fifteen : z=0 → FifteenEarlierHistory (k-1) L p)
      (sixteen : z=1 → HighEarlierHistory (k-1) L p)
      (selected : SelectedEarlierHistory (k-1) L z p) :
      ElevenTwelveHistory k W d := by
    have sourceDiv : columnSum p L 3/10=1 := by omega
    have lowP4 : carry (columnSum p L) 4=1 := by
      change (columnSum p L 3+carry (columnSum p L) 3)/10=1
      rw [lowP3]
      omega
    have currentPrefix4 : wordPrefix (columnSum d W) 4=[10,18,9,11+z] := by
      simpa only [current] using
        prefix_three_four (columnSum d W) 10 18 9 hprefix
    have pPrefix3 : wordPrefix (columnSum p L) 3=[5,9,4] := by
      simpa only [Nat.mul_one] using headP
    have pPrefix4 : wordPrefix (columnSum p L) 4=[5,9,4,15+z] := by
      simpa only [source] using
        prefix_three_four (columnSum p L) 5 9 4 pPrefix3
    have lowVector :
        [carry (columnSum p L) 0,carry (columnSum p L) 1,
         carry (columnSum p L) 2,carry (columnSum p L) 3,
         carry (columnSum p L) 4]=[0,0,0,0,1] := by
      rw [show carry (columnSum p L) 0=0 from rfl,lowP1,lowP2,lowP3,lowP4]
    have highVector :
        [carry (columnSum p L) L,carry (columnSum p L) (L-1),
         carry (columnSum p L) (L-2),carry (columnSum p L) (L-3),
         carry (columnSum p L) (L-4)]=[0,0,0,1,1-z] := by
      rw [zeroP,farP1,farP2,farP3,farP4,cut]
    have selectedState : actualState L (columnSum p L) 4=⟨0,1,1-z,-1,true⟩ := by
      simpa only [sourceDiv,cut] using stateP4
    exact ⟨W5,clock,W6,p,L,canP,adP,widthP,
      roomP,nextP,joinP,zeroP,headP,lowP1,farP1,lowP2,
      farP2,lowP3,farP3,stateP1,stateP2,stateP3,rawP,older,
      c,cbit,farP4,reverseP,emittedP,stateP4,
      by omega,room8,lowP4,z,zbit,hcanon,current,source,cut,
      currentPrefix4,pPrefix4,lowVector,highVector,selectedState,
      fifteen,sixteen,selected⟩
  rcases profile with ⟨current11,source15,cut1⟩ | ⟨current12,source16,cut0⟩
  · have deeper : FifteenEarlierHistory (k-1) L p :=
      fifteen_history (k-1) L p older (by omega) source15
    have room8 : 8≤L := deeper.2.1
    have selected : SelectedEarlierHistory (k-1) L 0 p := by
      simpa only [SelectedEarlierHistory,FifteenEarlierHistory] using deeper
    apply finish 0 (by decide) (by simpa only [Nat.add_zero] using current11)
      (by simpa only [Nat.add_zero] using source15)
      (by simpa only [Nat.sub_zero] using cut1) room8
    · intro _zero
      exact deeper
    · intro impossible
      omega
    · exact selected
  · have deeper : HighEarlierHistory (k-1) L p :=
      high_history (k-1) L p canP older (by omega) (Or.inl source16)
    have room8 : 8≤L := deeper.2.1
    have selected := selected_sixteen_history (k-1) L p source16 deeper
    apply finish 1 (by decide) (by simpa only [Nat.reduceAdd] using current12)
      (by simpa only [Nat.reduceAdd] using source16)
      (by simpa only [Nat.reduceSub] using cut0) room8
    · intro impossible
      omega
    · intro _one
      exact deeper
    · exact selected

end P196.Actual196NongrowthAdjacency.TenEighteenNineElevenTwelveIncoming

#print axioms P196.Actual196NongrowthAdjacency.TenEighteenNineElevenTwelveIncoming.actual196_ten_eighteen_nine_eleven_twelve_incoming_history
