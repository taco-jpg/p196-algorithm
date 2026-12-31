import P196.Direct196Overflow.COneAOneG47FirstKEighteen

/-!
SOURCE_ONLY_UNCOMPILED.
The SAME physical growing row rules out an upper-nine state without a
Profile premise: finite propagation reaches the source end, where the
target's leading carry contradicts its exact growing outer emission.
For R_i=1 this forces the next reflected R carry to1. The full actual
K18 history is retained before the resulting conditional restriction.
No inverse/pruning enumeration, new actual witness, attainment, or
exclusion of all R11 alternatives is asserted. Indices are zero-based.
-/
namespace Direct196Overflow.COneAOneG47FirstKOne
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection
open Direct196Overflow.COneOnePairedNine
open Direct196Overflow.COneAOneG47PairedHistory
open Direct196Overflow.COneAOneG47NextColumn
open Direct196Overflow.COneAOneG47FirstKNext
open Direct196Overflow.COneAOneG47FirstKEighteen
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

macro "reuseG47OneTail[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.COneAOneG47FirstKSeventeen
  let space := `Direct196Overflow.COneAOneG47FirstKSeventeen
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

private theorem one_source_nat
    (v x c low high nextHigh : Nat)
    (previous : v=2 ∨ v=11)
    (xBound : x≤18) (cBound : c≤1)
    (highBound : high≤1) (nextHighBound : nextHigh≤1)
    (before : low=(v+c)/10)
    (reflected : high=(x+nextHigh)/10)
    (emitted : 1=(x+low)%10+(v+high)%10) :
    v=11 ∧ x=9 ∧ low=1 ∧ high=0 ∧ nextHigh=0 ∧ (x+low)/10=1 := by
  rcases previous with two | eleven
  · have lowZero : low=0 := by omega
    rw [two,lowZero] at emitted
    simp only [Nat.add_zero] at emitted
    omega
  · have lowOne : low=1 := by omega
    rw [eleven,lowOne] at emitted
    have highZero : high=0 := by omega
    rw [highZero] at reflected emitted
    have sourceNine : x=9 := by omega
    have nextZero : nextHigh=0 := by omega
    exact ⟨eleven,sourceNine,lowOne,highZero,nextZero,by omega⟩


/-- The whole physical growing map excludes this four-carry state.
The proof reuses the saved private finite step; no Profile is assumed. -/
theorem growing_upper_nine_state_impossible
    (g r : Nat → Nat) (n start : Nat)
    (adG : Admissible n g) (adR : Admissible (n+1) r)
    (growing : carry g n=1)
    (mapG : ∀ j,j<n+1 → nextColumns g n j=r j)
    (positive : 0<start) (room : start≤n)
    (previous : g (start-1)=9) (low : carry g start=1)
    (far : carry g (n-start)=0)
    (targetFar : carry r (n+1-start)=0) : False := by
  have initial : reuseG47OneTail[NineState] g r n (n+1) start :=
    ⟨previous,low,far,targetFar⟩
  have advanced : ∀ k,start+k≤n →
      reuseG47OneTail[NineState] g r n (n+1) (start+k) := by
    intro k
    induction k with
    | zero =>
        intro within
        simpa only [Nat.add_zero] using initial
    | succ k ih =>
        intro within
        have prior := ih (by omega)
        have step := reuseG47OneTail[nine_state_step]
          g r n (n+1) rfl adG adR growing mapG
          (start+k) (by omega) (by omega) prior
        simpa only [Nat.add_succ,Nat.add_zero] using step
  have finalState := advanced (n-start) (by omega)
  rw [show start+(n-start)=n by omega] at finalState
  have lastNine : g (n-1)=9 := finalState.1
  have reflected := adG.2.2.2.1 0 (by omega)
  rw [show n-1-0=n-1 by omega] at reflected
  have sourceHead : g 0=9 := reflected.trans lastNine
  have targetLow : carry r 1=0 := by
    simpa only [show n+1-n=1 by omega] using finalState.2.2.2
  have emitted := folded_emission_overflow g n 0 (by omega) growing
  rw [mapG 0 (by omega)] at emitted
  have lowZero : carry g 0=0 := rfl
  simp only [lowZero,Nat.add_zero,Nat.sub_zero,extended,Nat.lt_irrefl,
    if_false,growing,sourceHead] at emitted
  have targetHead : r 0=10 := by omega
  have targetLowOne : carry r 1=1 := by
    change (r 0+carry r 0)/10=1
    rw [targetHead]
    rfl
  omega

def OneExitAt (n i : Nat) (g r p current : Nat → Nat) : Prop :=
  g (i-1)=11 ∧ g i=9 ∧ carry g i=1 ∧ carry g (n-i)=0 ∧
  carry g (i+1)=1 ∧ carry g (n-(i+1))=0 ∧
  carry r ((n+1)-(i+1))=1 ∧ p i=4 ∧
  carry r (i+1)=0 ∧ carry p (i+1)=0 ∧
  current i=9+carry p ((n+1)-(i+1)) ∧
  (current i=9 ∨ current i=10)

theorem growing_paired_one_exit
    (n i : Nat) (g r p current : Nat → Nat)
    (positive : 0<i) (inside : i<n)
    (adG : Admissible n g)
    (adR : Admissible (n+1) r) (adP : Admissible (n+1) p)
    (growing : carry g n=1)
    (zeroR : carry r (n+1)=0) (zeroP : carry p (n+1)=0)
    (mapG : ∀ j,j<n+1 → nextColumns g n j=r j)
    (mapR : ∀ j,j<n+1 → nextColumns r (n+1) j=p j)
    (mapP : ∀ j,j<n+1 → nextColumns p (n+1) j=current j)
    (cut : OneZeroCut (n+1) i r p)
    (previous : g (i-1)=2 ∨ g (i-1)=11)
    (one : r i=1) :
    OneExitAt n i g r p current := by
  have before := (folded_carry_transition g n (i-1)
    (by omega) adG.2.2.2.1).1
  rw [show i-1+1=i by omega] at before
  have reverseG := (folded_carry_transition g n i inside adG.2.2.2.1).2
  rw [show n-1-i=n-(i+1) by omega] at reverseG
  have emittedG := reusePairedNine[growing_emission]
    g n i adG positive inside growing
  rw [mapG i (by omega),one] at emittedG
  have oldLowBit := carry_bounded g n adG.2.2.1 (i-1) (by omega)
  have farBit := carry_bounded g n adG.2.2.1 (n-i) (by omega)
  have nextFarBit := carry_bounded g n adG.2.2.1 (n-(i+1)) (by omega)
  obtain ⟨gPrevious,gHere,lowG,farG,farGNext,lowGEquation⟩ :=
    one_source_nat (g (i-1)) (g i) (carry g (i-1)) (carry g i)
      (carry g (n-i)) (carry g (n-(i+1))) previous
      (adG.2.2.1 i inside) oldLowBit farBit nextFarBit
      before reverseG emittedG
  have ordinaryG := (folded_carry_transition g n i inside adG.2.2.2.1).1
  have lowGNext : carry g (i+1)=1 := ordinaryG.trans lowGEquation
  have farRBit := carry_bounded r (n+1) adR.2.2.1
    ((n+1)-(i+1)) (by omega)
  have farRNext : carry r ((n+1)-(i+1))=1 := by
    by_cases zero : carry r ((n+1)-(i+1))=0
    · apply False.elim
      apply growing_upper_nine_state_impossible g r n (i+1)
        adG adR growing mapG (by omega) (by omega)
      · simpa only [show i+1-1=i by omega] using gHere
      · exact lowGNext
      · exact farGNext
      · exact zero
    · omega
  rcases cut with ⟨lowR,farR,lowP,farP⟩
  have emittedR := folded_emission_no_overflow r (n+1) i
    (by omega) adR.2.2.2.1 zeroR
  rw [mapR i (by omega),one,lowR,
    show (n+1)-1-i=(n+1)-(i+1) by omega,farRNext] at emittedR
  have pFour : p i=4 := by omega
  have ordinaryR := (folded_carry_transition r (n+1) i
    (by omega) adR.2.2.2.1).1
  have ordinaryP := (folded_carry_transition p (n+1) i
    (by omega) adP.2.2.2.1).1
  rw [one,lowR] at ordinaryR
  rw [pFour,lowP] at ordinaryP
  have nextLowR : carry r (i+1)=0 := by omega
  have nextLowP : carry p (i+1)=0 := by omega
  have farPBit := carry_bounded p (n+1) adP.2.2.1
    ((n+1)-(i+1)) (by omega)
  have emittedP := folded_emission_no_overflow p (n+1) i
    (by omega) adP.2.2.2.1 zeroP
  rw [mapP i (by omega),pFour,lowP,
    show (n+1)-1-i=(n+1)-(i+1) by omega] at emittedP
  have currentEq : current i=9+carry p ((n+1)-(i+1)) := by omega
  have currentCases : current i=9 ∨ current i=10 := by omega
  exact ⟨gPrevious,gHere,lowG,farG,lowGNext,farGNext,farRNext,
    pFour,nextLowR,nextLowP,currentEq,currentCases⟩

theorem actual_first_k_eighteen_one_exit
    (t n H J : Nat) (d h j r p current : Nat → Nat)
    (canG : Canonical (orbit 196 t) d n)
    (canH : Canonical (orbit 196 (t-1)) h H)
    (canJ : Canonical (orbit 196 (t-2)) j J)
    (headG : wordPrefix (columnSum d n) 7=[10,15,1,16,16,16,11])
    (nextH : nextWidth (columnSum h H) H=n)
    (nextJ : nextWidth (columnSum j J) J=H)
    (mapH : ∀ k,k<n → nextColumns (columnSum h H) H k=columnSum d n k)
    (mapJ : ∀ k,k<H → nextColumns (columnSum j J) J k=columnSum h H k)
    (adR : Admissible (n+1) r) (adP : Admissible (n+1) p)
    (zeroR : carry r (n+1)=0) (zeroP : carry p (n+1)=0)
    (mapG : ∀ k,k<n+1 → nextColumns (columnSum d n) n k=r k)
    (mapR : ∀ k,k<n+1 → nextColumns r (n+1) k=p k)
    (mapP : ∀ k,k<n+1 → nextColumns p (n+1) k=current k)
    (cut : OneZeroCut (n+1) 7 r p) (nine : r 7=9)
    (K : Nat) (k : Nat → Nat)
    (canK : Canonical (orbit 196 (t-3)) k K)
    (headK : wordPrefix (columnSum k K) 7=[7,1,4,9,4,9,3])
    (nextK : nextWidth (columnSum k K) K=J)
    (mapK : ∀ i,i<J → nextColumns (columnSum k K) K i=columnSum j J i) :
    ((((G47PairedHistoryAt t n H J d h j ∧
    r 8=9 ∧ p 7=9 ∧ p 8=9 ∧ OneZeroCut (n+1) 9 r p ∧
    (r 9=3 ∨ r 9=4 ∨ r 9=9)) ∧
    NextColumnCases (columnSum j J 9) (columnSum h H 9)
      (columnSum d n 9) (r 9)
      (carry (columnSum h H) (H-10)) (carry (columnSum d n) (n-9)) ∧
    carry (columnSum j J) 10=1 ∧
    carry (columnSum h H) 10=0 ∧
    carry (columnSum d n) 10=carry (columnSum d n) (n-9)) ∧
    (columnSum k K 7=0 ∧ columnSum k K 8=9 ∧
    carry (columnSum k K) 7=0 ∧ carry (columnSum k K) (K-7)=0 ∧
    carry (columnSum k K) 8=0 ∧ carry (columnSum k K) (K-8)=1 ∧
    carry (columnSum k K) 9=0 ∧ carry (columnSum k K) (K-9)=1) ∧
    FirstKNextCases (columnSum k K 9) (columnSum j J 9)
      (columnSum h H 9) (columnSum d n 9) (r 9)
      (carry (columnSum k K) (K-10)) (carry (columnSum h H) (H-10))
      (carry (columnSum d n) (n-9)) ∧
    carry (columnSum k K) 10=1 ∧
    carry (columnSum d n) (n-9)=1 ∧ carry (columnSum d n) 10=1) ∧
    columnSum k K 9=18 ∧ columnSum j J 9=17 ∧
    columnSum h H 9=7 ∧ columnSum d n 9=16 ∧ r 9=9 ∧
    r 10=9 ∧ p 9=9 ∧ p 10=9 ∧ OneZeroCut (n+1) 11 r p ∧
    (1≤r 11 ∧ (r 11≤4 ∨ r 11=9)) ∧
    13≤K ∧ 19≤t-3 ∧
    ∃ (l m : Nat → Nat) (L M : Nat),
      Canonical (orbit 196 (t-4)) l L ∧
      Canonical (orbit 196 (t-5)) m M ∧
      nextWidth (columnSum l L) L=K ∧
      nextWidth (columnSum m M) M=L ∧
      (∀ i,i<K → nextColumns (columnSum l L) L i=columnSum k K i) ∧
      (∀ i,i<L → nextColumns (columnSum m M) M i=columnSum l L i) ∧
      L=K ∧ M+1=L ∧
      wordPrefix (columnSum l L) 7=[3,10,11,14,1,9,11] ∧
      wordPrefix (columnSum m M) 7 ∈ fastPrefixPredecessors [3,10,11,14,1,9,11] ∧
      columnSum m M 0=12 ∧ (columnSum m M 6=4 ∨ columnSum m M 6=13) ∧
      carry (columnSum l L) L=0 ∧ carry (columnSum m M) M=1 ∧
      columnSum l L 7=9 ∧ columnSum l L 8=14 ∧ columnSum l L 9=8 ∧
      carry (columnSum l L) 9=1 ∧ carry (columnSum l L) (L-9)=0 ∧
      ((columnSum m M 7=5 ∧ carry (columnSum m M) 8=0) ∨
       (columnSum m M 7=14 ∧ carry (columnSum m M) 8=1)) ∧
      columnSum m M 8=18 ∧ columnSum m M 9=9 ∧
      carry (columnSum m M) (M-8)=1 ∧
      carry (columnSum m M) (M-9)=0 ∧ carry (columnSum m M) (M-10)=0 ∧
      carry (columnSum m M) 9=1 ∧ carry (columnSum m M) 10=1 ∧
      carry (columnSum l L) (L-10)=1 ∧ carry (columnSum l L) 10=0 ∧
      EighteenNextCases (columnSum m M 10) (columnSum l L 10)
        (columnSum k K 10) (columnSum j J 10) (columnSum h H 10)
        (columnSum d n 10) (carry (columnSum k K) (K-11))
        (carry (columnSum j J) (J-10)) (carry (columnSum h H) (H-11))
        (carry (columnSum d n) (n-10)) ∧
      carry (columnSum l L) (L-11)=1 ∧
      carry (columnSum m M) 11=0 ∧ carry (columnSum l L) 11=1 ∧
      carry (columnSum k K) 11=1 ∧ carry (columnSum h H) 11=1 ∧
      carry (columnSum j J) 11=carry (columnSum j J) (J-10) ∧
      carry (columnSum d n) 11=carry (columnSum d n) (n-10)) ∧
    (r 11=1 → OneExitAt n 11 (columnSum d n) r p current) := by
  have retained := actual_first_k_eighteen_next_cases
    t n H J d h j r p current canG canH canJ headG nextH nextJ mapH mapJ
    adR adP zeroR zeroP mapG mapR mapP cut nine K k canK headK nextK mapK
  refine ⟨retained,?_⟩
  intro one
  rcases retained with
    ⟨oldRoot,kEighteen,jSeventeen,hSeven,gSixteen,rNine,rTen,pNine,pTen,
      cutEleven,rBounds,roomK,clockK,older⟩
  rcases older with
    ⟨l,m,L,M,canL,canM,nextL,nextM,mapL,mapM,exactL,exactM,
      headL,memberM,mZero,mSix,zeroL,oneM,lSeven,lEight,lNine,
      lowL9,farL9,mSeven,mEight,mNine,farM8,farM9,farM10,lowM9,lowM10,
      farL10,lowL10,nextCases,farL11,lowM11,lowL11,lowK11,lowH11,
      lowJ11,lowG11⟩
  have gTen : columnSum d n 10=2 ∨ columnSum d n 10=11 := by
    unfold EighteenNextCases at nextCases
    omega
  have history := oldRoot.1.1.1
  rcases history with
    ⟨_canG,_canH,_canJ,_nextH,_nextJ,_mapH,_mapJ,_headG,room,historyTail⟩
  have adG := canonical_admissible _ _ _ canG
  have g0 : columnSum d n 0=10 :=
    congrArg (fun w : List Nat => w.getD 0 0) headG
  have growingG := OverflowNormalizationNine.outer_large_overflow
    (columnSum d n) n adG (by omega)
  exact growing_paired_one_exit n 11 (columnSum d n) r p current
    (by decide) (by omega) adG adR adP growingG zeroR zeroP
    mapG mapR mapP cutEleven gTen one

#print axioms growing_upper_nine_state_impossible
#print axioms OneExitAt
#print axioms growing_paired_one_exit
#print axioms actual_first_k_eighteen_one_exit
end Direct196Overflow.COneAOneG47FirstKOne
