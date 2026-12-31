import P196.Direct196Overflow.BSixteenEightFourZeroCallerThirteenPorts
import P196.Direct196Overflow.BSixteenEightFourZeroSelectedSevenPrefixes

/-! SOURCE_ONLY_UNCOMPILED.
Attach the selected seven-prefix restrictions to every SAME actual incoming D
of the original selected F future. The whole original F/E body, universal D
domain, neutral-nine port, and D-thirteenth port remain one literal conjunct.
No new premise is added to the public F caller. The existing late109 threshold
is a visible guard only on the appended older-D conclusion.
-/
namespace Direct196Overflow.BSixteenEightFourZeroCallerSelectedSeven
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open Agent107.FoldedTransducer
open SevenColumn (NoOverflow lowDigit)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000

def FifteenElevenFiveNineSelectedSevenFutureAt
    (t n : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d n ∧
  wordPrefix (columnSum d n) 4=[15,11,5,9] ∧ 8≤n ∧ 4≤t ∧
  carry (columnSum d n) (n-4)=1 ∧
  ∃ (r : Nat → Nat) (R b : Nat),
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

theorem actual_fifteen_eleven_five_nine_selected_seven_future
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[15,11,5,9])
    (selected : carry (columnSum d n) (n-4)=1) :
    FifteenElevenFiveNineSelectedSevenFutureAt t n d := by
  have original :=
    _root_.Direct196Overflow.BSixteenEightFourZeroCallerThirteenPorts.actual_fifteen_eleven_five_nine_selected_thirteen_future
      t n d can head selected
  unfold _root_.Direct196Overflow.BSixteenEightFourZeroCallerThirteenPorts.FifteenElevenFiveNineSelectedThirteenFutureAt at original
  rcases original with ⟨originalCan,originalHead,room,clock,selectedF,
    r,R,b,wholeOldBody⟩
  have oldFields := wholeOldBody.1
  rcases oldFields with ⟨_wholeEBody,_lowerE,_upperE,_fifthEmission,
    _neutralCorner,oldUniversal⟩
  have selectedThirteen := wholeOldBody.2
  refine ⟨originalCan,originalHead,room,clock,selectedF,r,R,b,wholeOldBody,?_⟩
  intro e K canK roomK widthK nextK mapsK oneK headK lateK
  obtain ⟨domainK,neutralK⟩ :=
    oldUniversal e K canK roomK widthK nextK mapsK oneK headK
  have portK : columnSum e K 4=13 →
      columnSum e K 5=5 ∨ columnSum e K 5=14 := by
    intro thirteen
    exact (selectedThirteen e K canK roomK widthK nextK mapsK oneK headK thirteen).1
  exact
    _root_.Direct196Overflow.BSixteenEightFourZeroSelectedSevenPrefixes.actual_sixteen_eight_four_zero_selected_seven_prefixes
      (t-2) K e lateK canK headK domainK neutralK portK

end Direct196Overflow.BSixteenEightFourZeroCallerSelectedSeven
#print axioms Direct196Overflow.BSixteenEightFourZeroCallerSelectedSeven.actual_fifteen_eleven_five_nine_selected_seven_future
#print axioms Direct196Overflow.BSixteenEightFourZeroCallerSelectedSeven.FifteenElevenFiveNineSelectedSevenFutureAt
