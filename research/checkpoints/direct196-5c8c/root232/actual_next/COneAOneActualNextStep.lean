import P196.Direct196Overflow.COneAOneLiveParentActual
import P196.Direct196Overflow.COneAOneNextStep

/-!
SOURCE_ONLY_UNCOMPILED.
Actual-history next-step attachment for G head[10,15,1,16,16,7,11].
The complete earlier actual-four-nines conclusion is retained as a
conjunct on the SAME five canonical predecessors and supplied R/P/current.
The new fields concern the SAME J=b, H=a and G=d rows.
Existing width14 gives J width B>=13, so the uniform room7+4<B follows.
No new witness, caller guard, raw inverse table, or unbounded-return claim.
The consumer author also supplied the two private Nat snippets imported
through COneAOneNextStep; independent review belongs to Root.
-/
namespace Direct196Overflow.COneAOneActualNextStep
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection
open Direct196Overflow.COneAOneLiveParentFinite
open Direct196Overflow.COneAOneLiveParentActual
open Direct196Overflow.COneOnePairedNine
open Direct196Overflow.COneAOneNextStep
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

theorem actual_live_parent_next_step
    (t n : Nat) (d r p current : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 7=[10,15,1,16,16,7,11])
    (adR : Admissible (n+1) r) (adP : Admissible (n+1) p)
    (zeroR : carry r (n+1)=0) (zeroP : carry p (n+1)=0)
    (mapG : ∀ i,i<n+1 → nextColumns (columnSum d n) n i=r i)
    (mapR : ∀ i,i<n+1 → nextColumns r (n+1) i=p i)
    (mapP : ∀ i,i<n+1 → nextColumns p (n+1) i=current i)
    (cut : OneZeroCut (n+1) 7 r p) (nine : r 7=9) :
    14≤n ∧ 21≤t ∧ r 8=9 ∧ r 9=9 ∧ r 10=9 ∧
    p 7=9 ∧ p 8=9 ∧ p 9=9 ∧ p 10=9 ∧
    OneZeroCut (n+1) 11 r p ∧
    ∃ a A b B c C e E f F,
      (Canonical (orbit 196 (t-1)) a A ∧
      Canonical (orbit 196 (t-2)) b B ∧
      Canonical (orbit 196 (t-3)) c C ∧
      Canonical (orbit 196 (t-4)) e E ∧
      Canonical (orbit 196 (t-5)) f F ∧
      nextWidth (columnSum a A) A=n ∧
      nextWidth (columnSum b B) B=A ∧
      nextWidth (columnSum c C) C=B ∧
      nextWidth (columnSum e E) E=C ∧
      nextWidth (columnSum f F) F=E ∧
      (∀ i,i<n → nextColumns (columnSum a A) A i=columnSum d n i) ∧
      (∀ i,i<A → nextColumns (columnSum b B) B i=columnSum a A i) ∧
      (∀ i,i<B → nextColumns (columnSum c C) C i=columnSum b B i) ∧
      (∀ i,i<C → nextColumns (columnSum e E) E i=columnSum c C i) ∧
      (∀ i,i<E → nextColumns (columnSum f F) F i=columnSum e E i) ∧
      wordPrefix (columnSum a A) 7=[5,7,10,17,17,13,5] ∧
      wordPrefix (columnSum b B) 7 ∈ LiveParentHeads ∧
      carry (columnSum a A) A=0 ∧ A=n ∧
      carry (columnSum b B) B=1 ∧ B+1=A ∧
      carry (columnSum a A) 7=0 ∧ carry (columnSum a A) (A-7)=0 ∧
      columnSum a A 7=3 ∧ columnSum a A 8=11 ∧
      7≤columnSum a A 9 ∧ columnSum a A 9≤9 ∧
      carry (columnSum a A) 9=1 ∧ carry (columnSum a A) (A-9)=0 ∧
      columnSum d n 7=7 ∧ columnSum d n 8=2 ∧
      (columnSum b B 7=3 ∨ columnSum b B 7=12) ∧
      (columnSum b B 8=8 ∨ columnSum b B 8=17)) ∧
      (columnSum b B 8=17 ∧ columnSum b B 9=9 ∧
       columnSum a A 9=7 ∧ columnSum d n 9=16 ∧
       carry (columnSum b B) 9=1 ∧
       carry (columnSum b B) (B-9)=0 ∧
       carry (columnSum b B) (B-10)=0 ∧
       carry (columnSum a A) (A-10)=1) ∧
      ((columnSum b B 10=1 ∧ columnSum a A 10=11 ∧ columnSum d n 10=2 ∧
        carry (columnSum a A) (A-11)=0 ∧ carry (columnSum d n) (n-10)=0) ∨
       (columnSum b B 10=5 ∧ columnSum a A 10=15 ∧ columnSum d n 10=11 ∧
        carry (columnSum a A) (A-11)=1 ∧ carry (columnSum d n) (n-10)=1)) ∧
      carry (columnSum b B) 11=0 ∧ carry (columnSum a A) 11=1 ∧
      1≤r 11 ∧ (r 11≤4 ∨ r 11=9) ∧
      (columnSum b B 10=1 → r 11=3 ∨ r 11=4 ∨ r 11=9) ∧
      ((r 11=1 ∨ r 11=2) → columnSum b B 10=5) := by
  obtain ⟨room,clock,a,A,b,B,c,C,e,E,f,F,
    canA,canB,canC,canE,canF,nextA,nextB,nextC,nextE,nextF,
    mapA,mapB,mapC,mapE,mapF,headA,live,zeroA,exactA,oneB,exactB,lowA,farA⟩ :=
    actual_ten_fifteen_one_live_parents t n d can head
  have widthG : B+1=n := by omega
  have widthR : B+2=n+1 := by omega
  have previousB : columnSum b B 6=0 := by
    have alternatives := live
    simp only [LiveParentHeads,List.mem_cons,List.mem_singleton] at alternatives
    rcases alternatives with choice | choice | choice
    all_goals exact congrArg (fun w : List Nat => w.getD 6 0) choice
  have firstG : columnSum d n 0=10 :=
    congrArg (fun w : List Nat => w.getD 0 0) head
  have previousG : columnSum d n 6=11 :=
    congrArg (fun w : List Nat => w.getD 6 0) head
  have adG := canonical_admissible _ _ _ can
  have adA := canonical_admissible _ _ _ canA
  have adB := canonical_admissible _ _ _ canB
  have growingG := OverflowNormalizationNine.outer_large_overflow
    (columnSum d n) n adG (by omega)
  have mapsB : ∀ i,i<B+1 →
      nextColumns (columnSum b B) B i=columnSum a A i := by
    intro i inside
    exact mapB i (by omega)
  have mapsA : ∀ i,i<B+1 →
      nextColumns (columnSum a A) (B+1) i=columnSum d n i := by
    intro i inside
    simpa only [exactB] using mapA i (by omega)
  have mapsG : ∀ i,i<B+2 →
      nextColumns (columnSum d n) (B+1) i=r i := by
    intro i inside
    simpa only [widthG] using mapG i (by omega)
  have mapsR : ∀ i,i<B+2 → nextColumns r (B+2) i=p i := by
    intro i inside
    simpa only [widthR] using mapR i (by omega)
  have mapsP : ∀ i,i<B+2 → nextColumns p (B+2) i=current i := by
    intro i inside
    simpa only [widthR] using mapP i (by omega)
  have advanced := two_growth_next_step B 7
    (columnSum b B) (columnSum a A) (columnSum d n) r p current
    (by decide) (by omega) adB
    (by simpa only [exactB] using adA)
    (by simpa only [widthG] using adG)
    (by simpa only [widthR] using adR)
    (by simpa only [widthR] using adP)
    oneB (by simpa only [exactB] using zeroA)
    (by simpa only [widthG] using growingG)
    (by simpa only [widthR] using zeroR)
    (by simpa only [widthR] using zeroP)
    mapsB mapsA mapsG mapsR mapsP previousB lowA
    (by simpa only [exactB] using farA)
    previousG (by simpa only [widthR] using cut) nine
  rcases advanced with
    ⟨earlier,nextCases,jLowEleven,hLowEleven,rPositive,rCases,
      smallBranch,smallRequiresFive⟩
  rcases earlier with
    ⟨four,jSeventeen,jNine,hNine,gNine,jLowNine,jFarNine,jFarTen,hFarTen⟩
  rcases four with
    ⟨rEight,rNine,rTen,pSeven,pEight,pNine,pTen,cutEleven,
      hSeven,hEight,gSeven,gEight,hLower,hUpper,hLowNine,hFarNine,jSeven,jEight⟩
  refine ⟨room,clock,rEight,rNine,rTen,pSeven,pEight,pNine,pTen,?_,
    a,A,b,B,c,C,e,E,f,F,?_,?_,?_,
    jLowEleven,hLowEleven,rPositive,rCases,smallBranch,smallRequiresFive⟩
  · simpa only [widthR] using cutEleven
  · refine ⟨canA,canB,canC,canE,canF,nextA,nextB,nextC,nextE,nextF,
      mapA,mapB,mapC,mapE,mapF,headA,live,zeroA,exactA,oneB,exactB,lowA,farA,
      hSeven,hEight,hLower,hUpper,hLowNine,?_,gSeven,gEight,jSeven,jEight⟩
    simpa only [exactB] using hFarNine
  · refine ⟨jSeventeen,jNine,hNine,gNine,jLowNine,jFarNine,jFarTen,?_⟩
    simpa only [exactB] using hFarTen
  · rcases nextCases with firstCase | secondCase
    · refine Or.inl ⟨firstCase.1,firstCase.2.1,firstCase.2.2.1,?_,?_⟩
      · simpa only [exactB] using firstCase.2.2.2.1
      · simpa only [widthG] using firstCase.2.2.2.2
    · refine Or.inr ⟨secondCase.1,secondCase.2.1,secondCase.2.2.1,?_,?_⟩
      · simpa only [exactB] using secondCase.2.2.2.1
      · simpa only [widthG] using secondCase.2.2.2.2

#print axioms actual_live_parent_next_step
end Direct196Overflow.COneAOneActualNextStep
