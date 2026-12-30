import P196.Direct196Overflow.BSevenFifteenTwelvePrehistory

/-!
SOURCE_ONLY_UNCOMPILED.

This packet retains a condition of the saturated68715 caller. Its immediate
source [15,11,5,9] has fourth reverse carry1; the earlier [7,15,12,4+5*b]
source has fourth reverse carry0 by the existing complete prehistory theorem.
Both neutral alternatives remain in the same existing existential.

The resulting fifth-domain restriction is conditional on that caller's real
carry. It is not an unrestricted16840 exclusion or a first-palindrome bridge.
The predecessor profile and all generic inverse proofs are reused.
-/
namespace Direct196Overflow.BSixteenEightFourZeroCallerPorts
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open Agent107.FoldedTransducer
open SevenColumn (NoOverflow lowDigit)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

private theorem selected_fifth_cell
    (A z B : Nat) (Abound : A≤18) (zbit : z≤1)
    (equation : B=A%10+(A+z)/10) (lower : 4≤B) (upper : B≤9) :
    ((4≤A ∧ A≤9) ∨ (13≤A ∧ A≤18)) ∧ (A=9 → z=0) := by
  have neutral : A=9 → z=0 := by
    intro nine
    by_cases zero : z=0
    · exact zero
    · have one : z=1 := by omega
      rw [nine,one] at equation
      have ten : B=10 := by simpa only [Nat.reduceMod,Nat.reduceAdd,Nat.reduceDiv] using equation
      omega
  by_cases low : A<10
  · have rem : A%10=A := Nat.mod_eq_of_lt low
    have four : 4≤A := by
      by_cases enough : 4≤A
      · exact enough
      · have divZero : (A+z)/10=0 := Nat.div_eq_of_lt (by omega)
        rw [rem,divZero,Nat.add_zero] at equation
        omega
    exact ⟨Or.inl ⟨four,by omega⟩,neutral⟩
  · have rem : A%10=A-10 := by omega
    have divOne : (A+z)/10=1 := by omega
    rw [rem,divOne] at equation
    exact ⟨Or.inr ⟨by omega,Abound⟩,neutral⟩

theorem growing_sixteen_eight_four_zero_fifth_domain
    (q : Nat → Nat) (K : Nat)
    (ad : Admissible K q) (room : 5≤K)
    (one : carry q K=1)
    (head : wordPrefix q 4=[16,8,4,0])
    (lower : 4≤nextColumns q K 4) (upper : nextColumns q K 4≤9) :
    ((4≤q 4 ∧ q 4≤9) ∨ (13≤q 4 ∧ q 4≤18)) ∧
    (q 4=9 → carry q (K-5)=0) := by
  have q0 : q 0=16 := congrArg (fun xs : List Nat => xs.getD 0 0) head
  have q1 : q 1=8 := congrArg (fun xs : List Nat => xs.getD 1 0) head
  have q2 : q 2=4 := congrArg (fun xs : List Nat => xs.getD 2 0) head
  have q3 : q 3=0 := congrArg (fun xs : List Nat => xs.getD 3 0) head
  have low4 : carry q 4=0 := by
    simp only [carry,q0,q1,q2,q3,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv]
  have reverse := (folded_carry_transition q K 4 (by omega) ad.2.2.2.1).2
  rw [show K-1-4=K-5 by omega] at reverse
  have delay := folded_delay_update q K 3 (by omega) ad.2.2.2.1
  change extended q K (K-4)=(q 3+carry q (K-1-3))%10 at delay
  rw [show K-1-3=K-4 by omega,q3,Nat.zero_add] at delay
  have far4Bound := carry_bounded q K ad.2.2.1 (K-4) (by omega)
  have far4Mod : carry q (K-4)%10=carry q (K-4) :=
    Nat.mod_eq_of_lt (by omega)
  rw [far4Mod] at delay
  have emission := folded_emission_overflow q K 4 (by omega) one
  rw [low4,Nat.add_zero,delay,reverse] at emission
  exact selected_fifth_cell (q 4) (carry q (K-5)) (nextColumns q K 4)
    (ad.2.2.1 4 (by omega))
    (carry_bounded q K ad.2.2.1 (K-5) (by omega)) emission lower upper

def FifteenElevenFiveNineSelectedFutureAt
    (t n : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d n ∧
  wordPrefix (columnSum d n) 4=[15,11,5,9] ∧ 8≤n ∧ 4≤t ∧
  carry (columnSum d n) (n-4)=1 ∧
  ∃ (r : Nat → Nat) (R b : Nat),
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

theorem actual_fifteen_eleven_five_nine_selected_future
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[15,11,5,9])
    (selected : carry (columnSum d n) (n-4)=1) :
    FifteenElevenFiveNineSelectedFutureAt t n d := by
  have old := _root_.Direct196Overflow.BSevenFifteenTwelvePrehistory.actual_fifteen_eleven_five_nine_history
    t n d can head
  obtain ⟨_can,_head,room,clock,r,R,b,body⟩ := old
  have keepBody := body
  obtain ⟨_canR,ad,_width,roomR,_clockR,bbit,_corner,_larger,_middle,
    _next,maps,zero,_source,_no,_low1,_far1,_low2,_far2,_low3,_far3,
    low4,far4,_back,_out,_cut1,_cut2,_cut3,_cut4⟩ := body
  let q := columnSum r R
  let p := columnSum d n
  have adP : Admissible n p := canonical_admissible _ _ _ can
  change carry q 4=b at low4
  change carry q (R-4)=0 at far4
  change carry p (n-4)=1 at selected
  change ∀ i,i<n → nextColumns q R i=p i at maps
  have reverse := (folded_carry_transition q R 4 (by omega) ad.2.2.2.1).2
  rw [show R-1-4=R-5 by omega,far4] at reverse
  have zbit := carry_bounded q R ad.2.2.1 (R-5) (by omega)
  have reverseP := (folded_carry_transition p n 4 (by omega) adP.2.2.2.1).2
  rw [show n-1-4=n-5 by omega,selected] at reverseP
  have pbit := carry_bounded p n adP.2.2.1 (n-5) (by omega)
  have fifthCurrent : 9≤p 4 := by omega
  have fifthUpper : q 4≤9 := by omega
  have emission := folded_emission_no_overflow q R 4 (by omega) ad.2.2.2.1 zero
  rw [maps 4 (by omega),low4,show R-1-4=R-5 by omega] at emission
  have fifthLower : 4≤q 4 := by
    by_cases enough : 4≤q 4
    · exact enough
    · have left : (q 4+b)%10=q 4+b := Nat.mod_eq_of_lt (by omega)
      have right : (q 4+carry q (R-5))%10=q 4+carry q (R-5) :=
        Nat.mod_eq_of_lt (by omega)
      rw [left,right] at emission
      omega
  have corner : b=0 → q 4=4 →
      carry q (R-5)=1 ∧ p 4=9 ∧ carry p (n-5)=1 := by
    intro b0 four
    have z1 : carry q (R-5)=1 := by
      rw [b0,four] at emission
      have right : (4+carry q (R-5))%10=4+carry q (R-5) :=
        Nat.mod_eq_of_lt (by omega)
      rw [right] at emission
      have simplified : p 4=8+carry q (R-5) := by
        simp only [Nat.add_zero,Nat.reduceMod] at emission
        omega
      omega
    have p9 : p 4=9 := by
      rw [b0,four,z1] at emission
      simpa only [Nat.add_zero,Nat.reduceMod,Nat.reduceAdd] using emission
    have pz1 : carry p (n-5)=1 := by
      rw [p9] at reverseP
      omega
    exact ⟨z1,p9,pz1⟩
  refine ⟨can,head,room,clock,selected,r,R,b,keepBody,
    fifthLower,fifthUpper,emission,corner,?_⟩
  intro e K canK roomK widthK _nextK mapsK oneK headK
  have adK : Admissible K (columnSum e K) := canonical_admissible _ _ _ canK
  have nextLower : 4≤nextColumns (columnSum e K) K 4 := by
    rw [mapsK 4 (by omega)]
    exact fifthLower
  have nextUpper : nextColumns (columnSum e K) K 4≤9 := by
    rw [mapsK 4 (by omega)]
    exact fifthUpper
  exact growing_sixteen_eight_four_zero_fifth_domain (columnSum e K) K
    adK roomK oneK headK nextLower nextUpper

#print axioms growing_sixteen_eight_four_zero_fifth_domain
#print axioms actual_fifteen_eleven_five_nine_selected_future
#print axioms FifteenElevenFiveNineSelectedFutureAt
end Direct196Overflow.BSixteenEightFourZeroCallerPorts
