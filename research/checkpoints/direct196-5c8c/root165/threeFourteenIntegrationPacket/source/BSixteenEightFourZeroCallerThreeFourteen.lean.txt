import P196.Direct196Overflow.BSixteenEightFourZeroCallerEightZero
import P196.Direct196Overflow.BSixteenEightFourZeroThreeFourteenSelected
import P196.Direct196Overflow.SelectedFourSeventhTailPhysical
import P196.Direct196Overflow.SelectedFourteenEighthPortPhysical

/-! SOURCE_ONLY_UNCOMPILED.
Retain the entire previous F/E witness body as one literal conjunct.
The supplied older D history is refined on the SAME actual D. Both new
tail restrictions are derived from these SAME D/E/F maps and the original
selected F reflected-fourth port. The public caller hypotheses and its
old109 guard remain unchanged; no unrestricted actual16840 claim is added.
-/
namespace Direct196Overflow.BSixteenEightFourZeroCallerThreeFourteen
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open Agent107.FoldedTransducer
open SevenColumn (NoOverflow lowDigit)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000

def FifteenElevenFiveNineThreeFourteenFutureAt
    (t n : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d n ∧
  wordPrefix (columnSum d n) 4=[15,11,5,9] ∧ 8≤n ∧ 4≤t ∧
  carry (columnSum d n) (n-4)=1 ∧
  ∃ (r : Nat → Nat) (R b : Nat),
    (
    (
    (
    (
    (Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧
    R=n ∧ 8≤R ∧ 3≤t-1 ∧ b<2 ∧
    (R=8 → b=0) ∧ (b=1 → 9≤R) ∧
    (R=9 → columnSum r R 4≤8 ∧ columnSum r R 4%2=0) ∧
    nextWidth (columnSum r R) R=n ∧
    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    carry (columnSum r R) R=0 ∧
    wordPrefix (columnSum r R) 4=[7,15,12,4+5*b] ∧
    NoOverflow [15,11,5,9] (wordPrefix (columnSum r R) 4) 0 0 ∧
    carry (columnSum r R) 1=0 ∧ carry (columnSum r R) (R-1)=1 ∧
    carry (columnSum r R) 2=1 ∧ carry (columnSum r R) (R-2)=1 ∧
    carry (columnSum r R) 3=1 ∧ carry (columnSum r R) (R-3)=0 ∧
    carry (columnSum r R) 4=b ∧ carry (columnSum r R) (R-4)=0 ∧
    SevenColumn.carry (4+5*b) 0=0 ∧
    9=lowDigit (4+5*b) 1+lowDigit (4+5*b) 0 ∧
    actualState R (columnSum r R) 1=⟨0,0,1,-1,true⟩ ∧
    actualState R (columnSum r R) 2=⟨0,1,1,-1,true⟩ ∧
    actualState R (columnSum r R) 3=⟨0,1,0,-1,true⟩ ∧
    actualState R (columnSum r R) 4=⟨0,b,0,-1,true⟩) ∧
    4≤columnSum r R 4 ∧ columnSum r R 4≤9 ∧
    columnSum d n 4 =
      (columnSum r R 4+b)%10 +
      (columnSum r R 4+carry (columnSum r R) (R-5))%10 ∧
    (b=0 → columnSum r R 4=4 →
      carry (columnSum r R) (R-5)=1 ∧
      columnSum d n 4=9 ∧ carry (columnSum d n) (n-5)=1) ∧
    ∀ (e : Nat → Nat) (K : Nat),
      Canonical (orbit 196 (t-2)) e K →
      5≤K → K+1=R →
      nextWidth (columnSum e K) K=R →
      (∀ i,i<R → nextColumns (columnSum e K) K i=columnSum r R i) →
      carry (columnSum e K) K=1 →
      wordPrefix (columnSum e K) 4=[16,8,4,0] →
      ((4≤columnSum e K 4 ∧ columnSum e K 4≤9) ∨
       (13≤columnSum e K 4 ∧ columnSum e K 4≤18)) ∧
      (columnSum e K 4=9 → carry (columnSum e K) (K-5)=0)
    ) ∧
    ∀ (e : Nat → Nat) (K : Nat),
      Canonical (orbit 196 (t-2)) e K →
      5≤K → K+1=R →
      nextWidth (columnSum e K) K=R →
      (∀ i,i<R → nextColumns (columnSum e K) K i=columnSum r R i) →
      carry (columnSum e K) K=1 →
      wordPrefix (columnSum e K) 4=[16,8,4,0] →
      columnSum e K 4=13 →
      (columnSum e K 5=5 ∨ columnSum e K 5=14) ∧
      columnSum r R 4=4 ∧ columnSum r R 5=9 ∧
      carry (columnSum r R) (R-5)=1 ∧ carry (columnSum r R) (R-6)=1 ∧
      columnSum d n 4=9 ∧ columnSum d n 5=9 ∧
      carry (columnSum d n) (n-5)=1 ∧ carry (columnSum d n) (n-6)=1
    ) ∧
    ∀ (e : Nat → Nat) (K : Nat),
      Canonical (orbit 196 (t-2)) e K →
      5≤K → K+1=R →
      nextWidth (columnSum e K) K=R →
      (∀ i,i<R → nextColumns (columnSum e K) K i=columnSum r R i) →
      carry (columnSum e K) K=1 →
      wordPrefix (columnSum e K) 4=[16,8,4,0] →
      109≤t-2 →
      _root_.Direct196Overflow.BSixteenEightFourZeroSelectedSevenPrefixes.LateSelectedSevenPrefixesAt (t-2) K e
    ) ∧
    ∀ (e : Nat → Nat) (K : Nat),
      Canonical (orbit 196 (t-2)) e K →
      5≤K → K+1=R →
      nextWidth (columnSum e K) K=R →
      (∀ i,i<R → nextColumns (columnSum e K) K i=columnSum r R i) →
      carry (columnSum e K) K=1 →
      wordPrefix (columnSum e K) 4=[16,8,4,0] →
      109≤t-2 →
      _root_.Direct196Overflow.BSixteenEightFourZeroEightZeroSelected.LateEightZeroSelectedAt (t-2) K e
    ) ∧
    ∀ (e : Nat → Nat) (K : Nat),
      Canonical (orbit 196 (t-2)) e K →
      5≤K → K+1=R →
      nextWidth (columnSum e K) K=R →
      (∀ i,i<R → nextColumns (columnSum e K) K i=columnSum r R i) →
      carry (columnSum e K) K=1 →
      wordPrefix (columnSum e K) 4=[16,8,4,0] →
      109≤t-2 →
      _root_.Direct196Overflow.BSixteenEightFourZeroThreeFourteenSelected.LateThreeFourteenSelectedAt (t-2) K e

theorem actual_fifteen_eleven_five_nine_three_fourteen_future
(t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[15,11,5,9])
    (selected : carry (columnSum d n) (n-4)=1) :
    FifteenElevenFiveNineThreeFourteenFutureAt t n d := by
  have original :=
    _root_.Direct196Overflow.BSixteenEightFourZeroCallerEightZero.actual_fifteen_eleven_five_nine_eight_zero_future
      t n d can head selected
  unfold _root_.Direct196Overflow.BSixteenEightFourZeroCallerEightZero.FifteenElevenFiveNineEightZeroFutureAt at original
  rcases original with ⟨originalCan,originalHead,room,clock,selectedF,
    r,R,b,wholeOldBody⟩
  have oldSelectedBody := wholeOldBody.1
  have oldThirteenBody := oldSelectedBody.1
  have oldFields := oldThirteenBody.1
  rcases oldFields with ⟨wholeEBody,_lowerE,_upperE,_fifthEmission,
    _neutralCorner,_oldUniversal⟩
  have eFields := wholeEBody
  rcases eFields with ⟨_canE,adE,widthE,roomR,_clockE,_bbit,
    _atEight,_larger,_atNine,_nextE,mapsE,zeroE,headE,_rawE,
    _lowE1,_farE1,_lowE2,_farE2,_lowE3,_farE3,
    lowE4,_farE4,_backE,_outE,_cutE1,_cutE2,_cutE3,_cutE4⟩
  have oldSelectedHistory := wholeOldBody.2
  refine ⟨originalCan,originalHead,room,clock,selectedF,r,R,b,wholeOldBody,?_⟩
  intro e K canK roomK widthK nextK mapsK oneK headK lateK
  have retainedHistory :=
    oldSelectedHistory e K canK roomK widthK nextK mapsK oneK headK lateK
  have roomHistory := retainedHistory
  unfold _root_.Direct196Overflow.BSixteenEightFourZeroEightZeroSelected.LateEightZeroSelectedAt at roomHistory
  rcases roomHistory with ⟨_p7,_domain,_neutral,_p13,_prior,
    _u,_v,_w,R0,J0,_b,_h,
    _canU,_historyU,_farU,_canV,_historyV,widthV0,
    _nextV,_oneV,_mapsV,_canW,_adW,roomJ0,widthW0,_remaining⟩
  have roomNine : 9≤K := by omega
  have adK : Admissible K (columnSum e K) :=
    canonical_admissible _ _ _ canK
  have adF : Admissible n (columnSum d n) :=
    canonical_admissible _ _ _ originalCan
  have d0 : columnSum e K 0=16 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) headK
  have d1 : columnSum e K 1=8 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) headK
  have d2 : columnSum e K 2=4 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) headK
  have d3 : columnSum e K 3=0 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) headK
  have lowD3 : carry (columnSum e K) 3=0 := by
    simp only [carry,d0,d1,d2,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv]
  have lowD4 : carry (columnSum e K) 4=0 := by
    change (columnSum e K 3+carry (columnSum e K) 3)/10=0
    rw [d3,lowD3] <;> decide
  have farD4bit : carry (columnSum e K) (K-4)≤1 :=
    carry_bounded (columnSum e K) K adK.2.2.1 (K-4) (by omega)
  have farD3Zero : carry (columnSum e K) (K-3)=0 := by
    have reverse :=
      (folded_carry_transition (columnSum e K) K 3 (by omega) adK.2.2.2.1).2
    rw [show K-1-3=K-4 by omega,d3,Nat.zero_add] at reverse
    exact reverse.trans (Nat.div_eq_of_lt (by omega))
  have delay :=
    folded_delay_update (columnSum e K) K 2 (by omega) adK.2.2.2.1
  change extended (columnSum e K) K (K-3)=
    (columnSum e K 2+carry (columnSum e K) (K-1-2))%10 at delay
  rw [show K-1-2=K-3 by omega,d2,farD3Zero] at delay
  have emission :=
    folded_emission_overflow (columnSum e K) K 3 (by omega) oneK
  rw [mapsK 3 (by omega),d3,lowD3,delay] at emission
  have eFourth : columnSum r R 3=4 := by
    simpa only [Nat.add_zero,Nat.reduceMod,Nat.reduceAdd] using emission
  have oldFourth : columnSum r R 3=4+5*b :=
    congrArg (fun xs : List Nat => xs.getD 3 0) headE
  have bZero : b=0 := by omega
  have zeroE4 : carry (columnSum r R) 4=0 := lowE4.trans bZero
  have widthR : R=K+1 := widthK.symm
  have widthN : n=K+1 := by omega
  have eighthPort : columnSum e K 4=13 → columnSum e K 5=14 →
      columnSum e K 6=13 → columnSum e K 7=5 ∨ columnSum e K 7=14 := by
    intro thirteen fourteen thirteenSeventh
    have ports :=
      _root_.Direct196Overflow.SelectedFourteenEighthPortPhysical.physical_selected_fourteen_eighth_ports
        K (columnSum e K) (columnSum r R) (columnSum d n) (by omega)
        adK
        (by simpa only [widthR] using adE)
        (by simpa only [widthN] using adF)
        oneK
        (by simpa only [widthR] using zeroE)
        (by simpa only [widthR] using mapsK)
        (by simpa only [widthR,widthN] using mapsE)
        d3 thirteen fourteen lowD4 zeroE4
        (by simpa only [widthN] using selectedF)
    exact ports.2.1 thirteenSeventh
  have selectedTail : columnSum e K 4=13 → columnSum e K 5=14 →
      columnSum e K 6=4 →
      (14≤columnSum e K 7 ∧ columnSum e K 7≤17 → columnSum e K 7=14) ∧
      (columnSum e K 7=14 → columnSum e K 8≠9) := by
    intro thirteen fourteen four
    have ports :=
      _root_.Direct196Overflow.SelectedFourSeventhTailPhysical.physical_selected_four_seventh_tail
        K (columnSum e K) (columnSum r R) (columnSum d n) roomNine
        adK
        (by simpa only [widthR] using adE)
        (by simpa only [widthN] using adF)
        oneK
        (by simpa only [widthR] using zeroE)
        (by simpa only [widthR] using mapsK)
        (by simpa only [widthR,widthN] using mapsE)
        d3 thirteen fourteen four lowD4 zeroE4
        (by simpa only [widthN] using selectedF)
    exact ⟨fun bounds => (ports.1 bounds).1,ports.2⟩
  exact
    _root_.Direct196Overflow.BSixteenEightFourZeroThreeFourteenSelected.refine_sixteen_eight_four_zero_three_fourteen
      (t-2) K e eighthPort selectedTail retainedHistory

end Direct196Overflow.BSixteenEightFourZeroCallerThreeFourteen
#print axioms Direct196Overflow.BSixteenEightFourZeroCallerThreeFourteen.actual_fifteen_eleven_five_nine_three_fourteen_future
#print axioms Direct196Overflow.BSixteenEightFourZeroCallerThreeFourteen.FifteenElevenFiveNineThreeFourteenFutureAt
