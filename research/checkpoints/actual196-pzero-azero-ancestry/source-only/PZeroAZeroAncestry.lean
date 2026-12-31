import Lean
import P196.Actual196TwoFourteenPZeroAOneObstruction

/-! SOURCE_ONLY_UNCOMPILED. Complementary a=0 continuation.
The accepted private three-column transport is reused by exact module/name.
Both nongrowing modes are the existing public small_second_three_mode.
Only the two new inverse source-prefix deductions are proved here. -/
namespace P196.Actual196NongrowthAdjacency.PZeroAZeroAncestry
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196FourteenSourceEighteenZeroReturn
open Actual196TwoFourteenOuterDescent Actual196TwoFourteenPZeroPrehistory
open Actual196TwoFourteenPZeroAOne
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "rP0Accepted[" n:ident "]" : term => do
  let supplier := `P196.Actual196TwoFourteenPZeroAOneObstruction
  let owner := `Actual196TwoFourteenPZeroAOne
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

private theorem six_three_middle_source
    (z b : Nat) (hz : z<2) (hb : b<2)
    (s : List Nat) (h : NoOverflow [6,3,12+z+4*b] s 0 0) :
    s=[3,1,16+2*b] := by
  obtain ⟨A,B,C,x,y,n,hs,hA,hB,hC,hx,hy,hn,hy0,hv0,hy1,hv1,hy2,hv2⟩ :=
    rP0Accepted[nongrowing_three_view] 6 3 (12+z+4*b) s h
  obtain ⟨aEq,xEq,_aCarry⟩ := nongrowing_inverse_unique 6 A 0 0 x
    (by decide) (by decide) (by decide) hA (by decide) hx hy0 hv0
  have aThree : A=3 := by simpa using aEq
  have xZero : x=0 := by simpa using xEq
  rcases aThree with rfl
  rcases xZero with rfl
  change 3=lowDigit B 0+lowDigit B y at hv1
  obtain ⟨bEq,yEq,_bCarry⟩ := nongrowing_inverse_unique 3 B 0 0 y
    (by decide) (by decide) (by decide) hB (by decide) hy hy1 hv1
  have bOne : B=1 := by simpa using bEq
  have yOne : y=1 := by simpa using yEq
  rcases bOne with rfl
  rcases yOne with rfl
  change 12+z+4*b=lowDigit C 0+lowDigit C n at hv2
  obtain ⟨cEq,_nEq,_cCarry⟩ := nongrowing_inverse_unique (12+z+4*b) C 0 1 n
    (by omega) (by omega) (by omega) hC (by decide) hn hy2 hv2
  have cExact : C=16+2*b := by omega
  simpa only [cExact] using hs

private theorem three_one_middle_source
    (b : Nat) (hb : b<2) (s : List Nat)
    (h : NoOverflow [3,1,16+2*b] s 0 0) :
    s=[1,10,17+b] := by
  obtain ⟨A,B,C,x,y,n,hs,hA,hB,hC,hx,hy,hn,hy0,hv0,hy1,hv1,hy2,hv2⟩ :=
    rP0Accepted[nongrowing_three_view] 3 1 (16+2*b) s h
  obtain ⟨aEq,xEq,_aCarry⟩ := nongrowing_inverse_unique 3 A 0 0 x
    (by decide) (by decide) (by decide) hA (by decide) hx hy0 hv0
  have aOne : A=1 := by simpa using aEq
  have xOne : x=1 := by simpa using xEq
  rcases aOne with rfl
  rcases xOne with rfl
  change 1=lowDigit B 0+lowDigit B y at hv1
  obtain ⟨bEq,yEq,_bCarry⟩ := nongrowing_inverse_unique 1 B 0 1 y
    (by decide) (by decide) (by decide) hB (by decide) hy hy1 hv1
  have bTen : B=10 := by simpa using bEq
  have yOne : y=1 := by simpa using yEq
  rcases bTen with rfl
  rcases yOne with rfl
  change 16+2*b=lowDigit C 1+lowDigit C n at hv2
  have cExact : C=17+b := by
    have choices : b=0 ∨ b=1 := by omega
    rcases choices with rfl | rfl
    · obtain ⟨cEq,_nEq,_cCarry⟩ := nongrowing_inverse_unique 16 C 1 1 n
        (by decide) (by decide) (by decide) hC (by decide) hn hy2 hv2
      simpa using cEq
    · simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2
      omega
  simpa only [cExact] using hs

def AZeroThreeNongrowingHistory
    (t L z r b c : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K=L ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K=0 ∧
    NoOverflow [12,7,4+2*z+9*b,2+3*z+2*r+9*c]
      (wordPrefix (columnSum e K) 4) 0 0 ∧
    wordPrefix (columnSum e K) 4=
      [6,3,12+z+4*b,10*b+(1+3*z+2*r+9*c)/2] ∧
    ∃ f H, Canonical (orbit 196 (t-2)) f H ∧ H=K ∧
      nextWidth (columnSum f H) H=K ∧
      (∀ i, i<K → nextColumns (columnSum f H) H i=columnSum e K i) ∧
      DecimalDigits.carry (columnSum f H) H=0 ∧
      wordPrefix (columnSum f H) 3=[3,1,16+2*b] ∧
      ∃ g N, Canonical (orbit 196 (t-3)) g N ∧ N=H ∧
        nextWidth (columnSum g N) N=H ∧
        (∀ i, i<H → nextColumns (columnSum g N) N i=columnSum f H i) ∧
        DecimalDigits.carry (columnSum g N) N=0 ∧
        wordPrefix (columnSum g N) 3=[1,10,17+b]

theorem azero_history_preserves_previous
    (t L z r b c : Nat) (d : Nat → Nat)
    (history : AZeroThreeNongrowingHistory t L z r b c d) :
    PZeroPrevious t L z r 0 b c d := by
  obtain ⟨e,K,eCan,eJoin,eWidth,eMap,eMode,eNo,eWord,_next⟩ := history
  exact ⟨e,K,eCan,eJoin,eWidth,eMap,eMode,eNo,eWord⟩

theorem refine_azero_previous
    (t L z r b c : Nat) (d : Nat → Nat)
    (hL : 4≤L) (hz : z<2) (hb : b<2)
    (parent : PZeroPrevious t L z r 0 b c d) :
    PZeroPrevious t L z r 0 b c d ∧ AZeroThreeNongrowingHistory t L z r b c d := by
  have original := parent
  obtain ⟨e,K,eCan,eJoin,eWidth,eMap,eMode,eNo,eWord⟩ := parent
  change wordPrefix (columnSum e K) 4=
    [6,3,12+z+4*b,10*b+(1+3*z+2*r+9*c)/2] at eWord
  have eThree : wordPrefix (columnSum e K) 3=[6,3,12+z+4*b] := by
    have taken := congrArg (List.take 3) eWord
    change wordPrefix (columnSum e K) 3=[6,3,12+z+4*b] at taken
    exact taken
  obtain ⟨f,H,fCan,fJoin,fWidth,fMap,fMode,fWord⟩ :=
    rP0Accepted[actual_nongrowing_three] (t-1) K 6 3 (12+z+4*b)
      3 1 (16+2*b) e (by omega) eCan eThree
      (small_second_three_mode 6 3 (12+z+4*b)
        (by decide) (by decide) (by decide))
      (six_three_middle_source z b hz hb)
  have fCan' : Canonical (orbit 196 (t-2)) f H := by
    simpa only [Nat.sub_sub] using fCan
  obtain ⟨g,N,gCan,gJoin,gWidth,gMap,gMode,gWord⟩ :=
    rP0Accepted[actual_nongrowing_three] (t-2) H 3 1 (16+2*b)
      1 10 (17+b) f (by omega) fCan' fWord
      (small_second_three_mode 3 1 (16+2*b)
        (by decide) (by decide) (by decide))
      (three_one_middle_source b hb)
  have gCan' : Canonical (orbit 196 (t-3)) g N := by
    simpa only [Nat.sub_sub] using gCan
  exact ⟨original,e,K,eCan,eJoin,eWidth,eMap,eMode,eNo,eWord,
    f,H,fCan',fJoin,fWidth,fMap,fMode,fWord,
    g,N,gCan',gJoin,gWidth,gMap,gMode,gWord⟩

theorem pzero_azero_three_predecessors
    (t L J7 z r b c n7 : Nat) (e7 : Nat → Nat)
    (source : PZeroActualSource t L J7 z r 0 b c n7 e7) :
    PZeroActualSource t L J7 z r 0 b c n7 e7 ∧
      AZeroThreeNongrowingHistory (t-7) J7 z r b c e7 := by
  have original := source
  have parent := (pzero_actual_source_refined t L J7 z r 0 b c n7 e7 source).2
  obtain ⟨_can,_join,wide,zBit,_rBit,ports,_low,_word⟩ := source
  have refined := refine_azero_previous (t-7) J7 z r b c e7
    (by omega) zBit ports.2.1 parent
  exact ⟨original,refined.2⟩

#print axioms azero_history_preserves_previous
#print axioms refine_azero_previous
#print axioms pzero_azero_three_predecessors
end P196.Actual196NongrowthAdjacency.PZeroAZeroAncestry
