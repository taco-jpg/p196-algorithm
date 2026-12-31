import Lean.PrivateName
import P196.Actual196NongrowthAdjacency.FiveSevenNineFourteenThirteenEarlierFifths
import P196.Actual196NongrowthAdjacency.PZeroAZeroFourthHistory

/-! SOURCE_ONLY_UNCOMPILED. Exact fifth propagation on the SAME supplied
p0/a0/z0/b0/r0/c1 three-row history. The imported fifth inverse is reused. -/
namespace P196.Actual196NongrowthAdjacency.ZeroFourElevenFifths
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn
open Actual196TwoFourteenOuterDescent
open P196.Actual196NongrowthAdjacency.PZeroAZeroFourthHistory
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "earlierFifthPrivate[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.FiveSevenNineFourteenThirteenEarlierFifths
  let declaration := `P196.Actual196NongrowthAdjacency.FiveSevenNineFourteenThirteenEarlierFifths ++ n.getId
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier declaration)).raw⟩

private theorem lower_carries_of_four
    (q : Nat → Nat) (a b c v : Nat)
    (word : wordPrefix q 4=[a,b,c,v]) :
    DecimalDigits.carry q 3 =
      SevenColumn.carry c (SevenColumn.carry b (SevenColumn.carry a 0)) ∧
    DecimalDigits.carry q 4 =
      SevenColumn.carry v
        (SevenColumn.carry c (SevenColumn.carry b (SevenColumn.carry a 0))) := by
  have q0 := congrArg (fun xs : List Nat => xs.getD 0 0) word
  have q1 := congrArg (fun xs : List Nat => xs.getD 1 0) word
  have q2 := congrArg (fun xs : List Nat => xs.getD 2 0) word
  have q3 := congrArg (fun xs : List Nat => xs.getD 3 0) word
  change q 0=a at q0
  change q 1=b at q1
  change q 2=c at q2
  change q 3=v at q3
  constructor
  · change SevenColumn.carry (q 2) (SevenColumn.carry (q 1) (SevenColumn.carry (q 0) 0)) =
      SevenColumn.carry c (SevenColumn.carry b (SevenColumn.carry a 0))
    rw [q0,q1,q2]
  · change SevenColumn.carry (q 3)
      (SevenColumn.carry (q 2) (SevenColumn.carry (q 1) (SevenColumn.carry (q 0) 0))) =
      SevenColumn.carry v
        (SevenColumn.carry c (SevenColumn.carry b (SevenColumn.carry a 0)))
    rw [q0,q1,q2,q3]

private theorem fifth_arithmetic
    (m u : Nat) (hm : m<2) (hu : u<2) :
    (4+2*m+9*u)/2=2+m+4*u ∧ (4+2*m+9*u)%2=u ∧
    (2+m+4*u)/2=1+2*u ∧ (2+m+4*u)%2=m ∧
    (1+2*u-1)/2=u ∧ (1+2*u-1)%2=0 := by
  have mCases : m=0 ∨ m=1 := by omega
  have uCases : u=0 ∨ u=1 := by omega
  rcases mCases with rfl | rfl <;> rcases uCases with rfl | rfl <;> decide

private theorem tail_width_ten
    (N u : Nat) (d : Nat → Nat) (hN : 5≤N) (hu : u<2)
    (word : wordPrefix (columnSum d N) 4=[1,10,17,10])
    (fifth : columnSum d N 4=10+u)
    (lower3 : DecimalDigits.carry (columnSum d N) 3=1)
    (lower4 : DecimalDigits.carry (columnSum d N) 4=1)
    (upper5 : DecimalDigits.carry (columnSum d N) (N-5)=0) : 10≤N := by
  have first := congrArg (fun xs : List Nat => xs.getD 0 0) word
  have third := congrArg (fun xs : List Nat => xs.getD 2 0) word
  have fourth := congrArg (fun xs : List Nat => xs.getD 3 0) word
  change columnSum d N 0=1 at first
  change columnSum d N 2=17 at third
  change columnSum d N 3=10 at fourth
  by_cases wide : 10≤N
  · exact wide
  · have small : N=5 ∨ N=6 ∨ N=7 ∨ N=8 ∨ N=9 := by omega
    rcases small with rfl | rfl | rfl | rfl | rfl
    · have reflection := columnSum_symmetric d 5 0 (by decide)
      change columnSum d 5 0=columnSum d 5 4 at reflection
      omega
    · have reflection := columnSum_symmetric d 6 2 (by decide)
      change columnSum d 6 2=columnSum d 6 3 at reflection
      omega
    · have reflection := columnSum_symmetric d 7 2 (by decide)
      change columnSum d 7 2=columnSum d 7 4 at reflection
      omega
    · change DecimalDigits.carry (columnSum d 8) 3=0 at upper5
      omega
    · change DecimalDigits.carry (columnSum d 9) 4=0 at upper5
      omega

def FifthHistory (s W m u : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K f H w g N v,
    SuppliedAZeroHistory (s+7) (W+3) W 0 0 0 1 u K H N w v d e f g ∧
    AZeroFourthPorts 0 0 0 1 K H N v e f g ∧
    columnSum e K 4=2+m+4*u ∧
    DecimalDigits.carry (columnSum e K) 5=0 ∧
    DecimalDigits.carry (columnSum e K) (K-5)=u ∧
    columnSum f H 4=1+2*u ∧
    DecimalDigits.carry (columnSum f H) 5=0 ∧
    DecimalDigits.carry (columnSum f H) (H-5)=m ∧
    columnSum g N 4=10+u ∧
    DecimalDigits.carry (columnSum g N) 5=1 ∧
    DecimalDigits.carry (columnSum g N) (N-5)=0 ∧
    w=2 ∧ v=10 ∧ 10≤W

theorem fifth_history_preserves_fourth_history
    (s W m u : Nat) (d : Nat → Nat) (history : FifthHistory s W m u d) :
    AZeroFourthHistory (s+7) (W+3) W 0 0 0 1 u d := by
  obtain ⟨e,K,f,H,w,g,N,v,parent,ports,_tail⟩ := history
  exact ⟨e,K,f,H,w,g,N,v,parent,ports⟩

theorem refine_supplied_zero_four_eleven_fifths
    (s W m u : Nat) (d : Nat → Nat) (hm : m<2)
    (word : wordPrefix (columnSum d W) 5=[12,7,4,11,4+2*m+9*u])
    (history : AZeroFourthHistory (s+7) (W+3) W 0 0 0 1 u d) :
    AZeroFourthHistory (s+7) (W+3) W 0 0 0 1 u d ∧ FifthHistory s W m u d := by
  refine ⟨history,?_⟩
  obtain ⟨e,K,f,H,w,g,N,v,parent,ports⟩ := history
  have copyParent := parent
  obtain ⟨packed,step1,step2,step3⟩ := copyParent
  have copyPacked := packed
  obtain ⟨_can,_outer,hW,_hz,_hr,sourcePorts,_sourceLow,_sourceWord⟩ := copyPacked
  have hu : u<2 := sourcePorts.2.2.2.1
  have copyPorts := ports
  obtain ⟨_positive,vEq,gUpper4,fUpper4,eUpper4⟩ := copyPorts
  change v=10 at vEq
  change DecimalDigits.carry (columnSum g N) (N-4)=1 at gUpper4
  change DecimalDigits.carry (columnSum f H) (H-4)=0 at fUpper4
  change DecimalDigits.carry (columnSum e K) (K-4)=0 at eUpper4
  obtain ⟨eCan,eJoin,_eWidth,eMap,eMode,_eOut,eWord,_eNo⟩ := step1
  obtain ⟨fCan,fJoin,_fWidth,fMap,fMode,_fOut,fWord,_fNo⟩ := step2
  obtain ⟨gCan,gJoin,_gWidth,gMap,gMode,_gOut,gWord,_gNo⟩ := step3
  change wordPrefix (columnSum e K) 4=[6,3,12,5] at eWord
  change wordPrefix (columnSum f H) 4=[3,1,16,w] at fWord
  have gWordTen : wordPrefix (columnSum g N) 4=[1,10,17,10] := by
    simpa only [vEq,Nat.add_zero] using gWord
  have hK : 5≤K := by omega
  have hH : 5≤H := by omega
  have hN : 5≤N := by omega
  have eAd := canonical_admissible _ _ _ eCan
  have fAd := canonical_admissible _ _ _ fCan
  have gAd := canonical_admissible _ _ _ gCan
  have gLows := lower_carries_of_four (columnSum g N) 1 10 17 10 gWordTen
  have gLower3 : DecimalDigits.carry (columnSum g N) 3=1 := gLows.1
  have gLower4 : DecimalDigits.carry (columnSum g N) 4=1 := gLows.2
  have gFourth := congrArg (fun xs : List Nat => xs.getD 3 0) gWordTen
  have fFourth := congrArg (fun xs : List Nat => xs.getD 3 0) fWord
  change columnSum g N 3=10 at gFourth
  change columnSum f H 3=w at fFourth
  have emission := folded_emission_no_overflow (columnSum g N) N 3
    (by omega) gAd.2.2.2.1 gMode
  rw [gMap 3 (by omega),gLower3,show N-1-3=N-4 by omega,gUpper4] at emission
  change columnSum f H 3=
    SevenColumn.lowDigit (columnSum g N 3) 1+
    SevenColumn.lowDigit (columnSum g N 3) 1 at emission
  rw [fFourth,gFourth] at emission
  change w=2 at emission
  have fWordTwo : wordPrefix (columnSum f H) 4=[3,1,16,2] := by
    simpa only [emission] using fWord
  have eLower4 : DecimalDigits.carry (columnSum e K) 4=0 :=
    (lower_carries_of_four (columnSum e K) 6 3 12 5 eWord).2
  have fLower4 : DecimalDigits.carry (columnSum f H) 4=0 :=
    (lower_carries_of_four (columnSum f H) 3 1 16 2 fWordTwo).2
  obtain ⟨firstValue,firstUpper,secondValue,secondUpper,thirdValue,thirdUpper⟩ :=
    fifth_arithmetic m u hm hu
  have dFifth := congrArg (fun xs : List Nat => xs.getD 4 0) word
  change columnSum d W 4=4+2*m+9*u at dFifth
  have eOutput : nextColumns (columnSum e K) K 4=4+2*m+9*u :=
    (eMap 4 (by omega)).trans dFifth
  obtain ⟨eValue,eUpper5,eLower5⟩ :=
    earlierFifthPrivate[supplied_nongrowing_fifth]
      (columnSum e K) K (4+2*m+9*u) 0 0 eAd hK eMode eLower4 eUpper4 eOutput
      (by omega) (by omega) (by omega) (by decide)
  have eFifth : columnSum e K 4=2+m+4*u := by
    simpa only [Nat.mul_zero,Nat.zero_add,Nat.sub_zero,firstValue] using eValue
  have eUpper : DecimalDigits.carry (columnSum e K) (K-5)=u := by
    simpa only [Nat.sub_zero,firstUpper] using eUpper5
  have fOutput : nextColumns (columnSum f H) H 4=2+m+4*u :=
    (fMap 4 (by omega)).trans eFifth
  obtain ⟨fValue,fUpper5,fLower5⟩ :=
    earlierFifthPrivate[supplied_nongrowing_fifth]
      (columnSum f H) H (2+m+4*u) 0 0 fAd hH fMode fLower4 fUpper4 fOutput
      (by omega) (by omega) (by omega) (by decide)
  have fFifth : columnSum f H 4=1+2*u := by
    simpa only [Nat.mul_zero,Nat.zero_add,Nat.sub_zero,secondValue] using fValue
  have fUpper : DecimalDigits.carry (columnSum f H) (H-5)=m := by
    simpa only [Nat.sub_zero,secondUpper] using fUpper5
  have gOutput : nextColumns (columnSum g N) N 4=1+2*u :=
    (gMap 4 (by omega)).trans fFifth
  obtain ⟨gValue,gUpper5,gLower5⟩ :=
    earlierFifthPrivate[supplied_nongrowing_fifth]
      (columnSum g N) N (1+2*u) 1 1 gAd hN gMode gLower4 gUpper4 gOutput
      (by omega) (by omega) (by omega) (by decide)
  have gFifth : columnSum g N 4=10+u := by
    simpa only [Nat.mul_one,thirdValue] using gValue
  have gUpper : DecimalDigits.carry (columnSum g N) (N-5)=0 := by
    simpa only [thirdUpper] using gUpper5
  have wide := tail_width_ten N u g hN hu gWordTen gFifth gLower3 gLower4 gUpper
  exact ⟨e,K,f,H,w,g,N,v,parent,ports,eFifth,eLower5,eUpper,
    fFifth,fLower5,fUpper,gFifth,gLower5,gUpper,emission,vEq,by omega⟩

#print axioms fifth_history_preserves_fourth_history
#print axioms refine_supplied_zero_four_eleven_fifths
end P196.Actual196NongrowthAdjacency.ZeroFourElevenFifths
