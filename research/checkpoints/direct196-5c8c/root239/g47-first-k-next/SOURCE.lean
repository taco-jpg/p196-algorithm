import P196.Direct196Overflow.COneAOneG47NextColumn
import P196.Direct196Overflow.COneAOneG47FirstKImage
import P196.Direct196Overflow.COneAOneG47FirstKTenth

/-!
SOURCE_ONLY_UNCOMPILED.
The entire supplied G/H/J/R/P/current successor remains the first conjunct.
A SAME actual supplied K with its complete K->J map gives three correlated
next-column tuples. No new predecessor is chosen, no old carry is dropped,
and no additional width, clock, target coordinate or suffix bit is assumed.
The first K head is a stated branch premise; this does not exclude G47.
-/
namespace Direct196Overflow.COneAOneG47FirstKNext
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection
open Direct196Overflow.COneOnePairedNine
open Direct196Overflow.COneAOneG47PairedHistory
open Direct196Overflow.COneAOneG47NextColumn
open Direct196Overflow.COneAOneG47FirstKImage
open Direct196Overflow.COneAOneG47FirstKTenth
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

def FirstKNextCases (x j h g r c b z : Nat) : Prop :=
  (x=17 ∧ j=14 ∧ h=4 ∧ g=10 ∧ r=3 ∧ c=0 ∧ b=1 ∧ z=1) ∨
  (x=17 ∧ j=15 ∧ h=5 ∧ g=11 ∧ r=4 ∧ c=1 ∧ b=0 ∧ z=1) ∨
  (x=18 ∧ j=17 ∧ h=7 ∧ g=16 ∧ r=9 ∧ c=1 ∧ b=1 ∧ z=1)

private theorem first_k_next_cases_nat
    (x j h g r c b z : Nat) (bit : c≤1)
    (stock : x=9 ∨ x=17 ∨ x=18)
    (reverse : 1=(x+c)/10)
    (emitted : j=x%10+(x+c)%10)
    (next : NextColumnCases j h g r b z) :
    FirstKNextCases x j h g r c b z ∧ 17≤x ∧ z=1 := by
  unfold NextColumnCases at next
  unfold FirstKNextCases
  rcases stock with hx | hx | hx
  all_goals
    rw [hx] at reverse emitted
    rcases next with branch | branch | branch | branch | branch | branch
    all_goals
      rcases branch with ⟨hj,hh,hg,hr,hb,hz⟩
      omega

theorem actual_first_k_next_cases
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
    ((G47PairedHistoryAt t n H J d h j ∧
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
    carry (columnSum d n) (n-9)=1 ∧ carry (columnSum d n) 10=1 := by
  have retained := actual_g47_next_cases
    t n H J d h j r p current canG canH canJ headG nextH nextJ mapH mapJ adR adP zeroR zeroP mapG mapR mapP cut nine
  have history := retained.1.1
  have nextCases := retained.2.1
  rcases history with
    ⟨_canG,_canH,_canJ,_nextH,_nextJ,_mapH,_mapJ,_headG,room,_clock,
      _headH,_zeroH,exactH,_oneJ,exactJ,_j0,jSixCuts,jSeven,jEight,_rest⟩
  have adK := canonical_admissible _ _ _ canK
  have k0 : columnSum k K 0=7 :=
    congrArg (fun w : List Nat => w.getD 0 0) headK
  have k4 : columnSum k K 4=4 :=
    congrArg (fun w : List Nat => w.getD 4 0) headK
  have k5 : columnSum k K 5=9 :=
    congrArg (fun w : List Nat => w.getD 5 0) headK
  have k6 : columnSum k K 6=3 :=
    congrArg (fun w : List Nat => w.getD 6 0) headK
  have zeroK := outer_small_no_overflow (columnSum k K) K adK (by omega)
  have exactK : K=J := by
    simpa only [nextWidth,zeroK,if_true] using nextK
  have bit4 := carry_bounded (columnSum k K) K adK.2.2.1 4 (by omega)
  have low5 : carry (columnSum k K) 5=0 := by
    change (columnSum k K 4+carry (columnSum k K) 4)/10=0
    rw [k4]
    omega
  have low6 : carry (columnSum k K) 6=0 := by
    change (columnSum k K 5+carry (columnSum k K) 5)/10=0
    rw [k5,low5]
  have bit7 := carry_bounded (columnSum k K) K adK.2.2.1 (K-7) (by omega)
  have emitted6 := folded_emission_no_overflow (columnSum k K) K 6
    (by omega) adK.2.2.2.1 zeroK
  rw [mapK 6 (by omega),k6,low6,show K-1-6=K-7 by omega] at emitted6
  have jSix : columnSum j J 6=6 := by
    rcases jSixCuts with low | high
    · exact low.1
    · have fifteen := high.1
      omega
  have image := actual_first_k_image_nine
    (t-3) K J k (columnSum j J) canK headK nextK mapK jSix jSeven jEight
  have kCases := actual_first_k_zero_nine_tenth_cases
    (t-3) K k canK headK image.1 image.2.1
  have low9 := image.2.2.2.2.2.2.1
  have far9 := image.2.2.2.2.2.2.2
  have reverse9 := (folded_carry_transition (columnSum k K) K 9
    (by omega) adK.2.2.2.1).2
  rw [far9,show K-1-9=K-10 by omega] at reverse9
  have emitted9 := folded_emission_no_overflow (columnSum k K) K 9
    (by omega) adK.2.2.2.1 zeroK
  rw [mapK 9 (by omega),low9,show K-1-9=K-10 by omega] at emitted9
  simp only [Nat.add_zero] at emitted9
  have coupled := first_k_next_cases_nat
    (columnSum k K 9) (columnSum j J 9)
    (columnSum h H 9) (columnSum d n 9) (r 9)
    (carry (columnSum k K) (K-10)) (carry (columnSum h H) (H-10))
    (carry (columnSum d n) (n-9))
    (carry_bounded (columnSum k K) K adK.2.2.1 (K-10) (by omega))
    kCases reverse9 emitted9 nextCases
  have kBound := adK.2.2.1 9 (by omega)
  have low10 : carry (columnSum k K) 10=1 := by
    change (columnSum k K 9+carry (columnSum k K) 9)/10=1
    rw [low9]
    have lower := coupled.2.1
    omega
  have gLow10 : carry (columnSum d n) 10=1 := by
    rw [retained.2.2.2.2,coupled.2.2]
  exact ⟨retained,image,coupled.1,low10,coupled.2.2,gLow10⟩

#print axioms FirstKNextCases
#print axioms actual_first_k_next_cases
end Direct196Overflow.COneAOneG47FirstKNext
