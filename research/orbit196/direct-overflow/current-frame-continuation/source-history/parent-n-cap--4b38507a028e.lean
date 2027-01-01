import Lean
import P196.Direct196Overflow.ZeroGapASecondActual
import P196.Direct196Overflow.EighthBoundaryLift

/-!
SOURCE_ONLY_UNCOMPILED.
The actual N head [6,3,12,4,5,9,9] is excluded using three SAME
actual predecessors and their complete physical maps. The proof uses
only direct carry equations; no inverse enumeration or pruning mask.
The first predecessor and exact width are also available separately.
These are uncompiled proof sources, not a Lean acceptance or P196 result.
-/
namespace Direct196Overflow.COneAOneG42NPredecessor
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

macro "reuseG42NLift[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.EighthBoundaryLift
  let space := `Direct196Overflow.EighthBoundaryLift
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

private theorem growing_six_three_impossible
    (x y h low : Nat) (bound : x≤18) (bit : h≤1)
    (reverseOuter : 1=(x+h)/10)
    (outerEmission : 6=x%10+1) (ordinaryOne : low=x/10)
    (nextEmission : 3=(y+low)%10+(x+h)%10) : False := by
  have first : x=15 := by omega
  have lowOne : low=1 := by omega
  rw [first,lowOne] at nextEmission
  omega

private theorem flat_six_three_twelve_seven_prefix
    (q low far : Nat → Nat)
    (bound : ∀ i,i<7 → q i≤18)
    (bit : ∀ i,i≤7 → far i≤1)
    (lowZero : low 0=0) (farZero : far 0=0)
    (ordinary : ∀ i,i<7 → low (i+1)=(q i+low i)/10)
    (reverse : ∀ i,i<7 → far i=(q i+far (i+1))/10)
    (emitted : ∀ i,i<7 →
      ([6,3,12,4,5,9,9] : List Nat).getD i 0 =
        (q i+low i)%10+(q i+far (i+1))%10) :
    q 0=3 ∧ q 1=1 ∧ q 2=16 ∧ q 3=1 ∧ q 4=12 ∧ q 5=14 ∧
      (q 6=4 ∨ q 6=9) ∧ far 7=0 := by
  have emitted0 := emitted 0 (by decide)
  change 6=(q 0+low 0)%10+(q 0+far 1)%10 at emitted0
  have reverse0 := reverse 0 (by decide)
  have bound0 := bound 0 (by decide)
  have bit1 := bit 1 (by decide)
  have source0 : q 0=3 := by omega
  have far1 : far 1=0 := by omega
  have ordinary0 := ordinary 0 (by decide)
  have low1 : low 1=0 := by omega
  have emitted1 := emitted 1 (by decide)
  change 3=(q 1+low 1)%10+(q 1+far 2)%10 at emitted1
  have reverse1 := reverse 1 (by decide)
  have bound1 := bound 1 (by decide)
  have bit2 := bit 2 (by decide)
  have source1 : q 1=1 := by omega
  have far2 : far 2=1 := by omega
  have ordinary1 := ordinary 1 (by decide)
  have low2 : low 2=0 := by omega
  have emitted2 := emitted 2 (by decide)
  change 12=(q 2+low 2)%10+(q 2+far 3)%10 at emitted2
  have reverse2 := reverse 2 (by decide)
  have bound2 := bound 2 (by decide)
  have bit3 := bit 3 (by decide)
  have source2 : q 2=16 := by omega
  have far3 : far 3=0 := by omega
  have ordinary2 := ordinary 2 (by decide)
  have low3 : low 3=1 := by omega
  have emitted3 := emitted 3 (by decide)
  change 4=(q 3+low 3)%10+(q 3+far 4)%10 at emitted3
  have reverse3 := reverse 3 (by decide)
  have bound3 := bound 3 (by decide)
  have bit4 := bit 4 (by decide)
  have source3 : q 3=1 := by omega
  have far4 : far 4=1 := by omega
  have ordinary3 := ordinary 3 (by decide)
  have low4 : low 4=0 := by omega
  have emitted4 := emitted 4 (by decide)
  change 5=(q 4+low 4)%10+(q 4+far 5)%10 at emitted4
  have reverse4 := reverse 4 (by decide)
  have bound4 := bound 4 (by decide)
  have bit5 := bit 5 (by decide)
  have source4 : q 4=12 := by omega
  have far5 : far 5=1 := by omega
  have ordinary4 := ordinary 4 (by decide)
  have low5 : low 5=1 := by omega
  have emitted5 := emitted 5 (by decide)
  change 9=(q 5+low 5)%10+(q 5+far 6)%10 at emitted5
  have reverse5 := reverse 5 (by decide)
  have bound5 := bound 5 (by decide)
  have bit6 := bit 6 (by decide)
  have source5 : q 5=14 := by omega
  have far6 : far 6=0 := by omega
  have ordinary5 := ordinary 5 (by decide)
  have low6 : low 6=1 := by omega
  have emitted6 := emitted 6 (by decide)
  change 9=(q 6+low 6)%10+(q 6+far 7)%10 at emitted6
  have reverse6 := reverse 6 (by decide)
  have bound6 := bound 6 (by decide)
  have bit7 := bit 7 (by decide)
  have source6 : q 6=4 ∨ q 6=9 := by omega
  have far7 : far 7=0 := by omega
  exact ⟨source0,source1,source2,source3,source4,source5,source6,far7⟩

private theorem room_of_head
    (n : Nat) (q : Nat → Nat) (three : 3≤n) (ad : Admissible n q)
    (head : wordPrefix q 7=[6,3,12,4,5,9,9]) : 12≤n := by
  by_cases large : 12≤n
  · exact large
  have q0 : q 0=6 := congrArg (fun w : List Nat => w.getD 0 0) head
  have q1 : q 1=3 := congrArg (fun w : List Nat => w.getD 1 0) head
  have q2 : q 2=12 := congrArg (fun w : List Nat => w.getD 2 0) head
  have q3 : q 3=4 := congrArg (fun w : List Nat => w.getD 3 0) head
  have q4 : q 4=5 := congrArg (fun w : List Nat => w.getD 4 0) head
  have q5 : q 5=9 := congrArg (fun w : List Nat => w.getD 5 0) head
  have q6 : q 6=9 := congrArg (fun w : List Nat => w.getD 6 0) head
  have small : n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 ∨ n=8 ∨ n=9 ∨ n=10 ∨ n=11 := by omega
  rcases small with hn | hn | hn | hn | hn | hn | hn | hn | hn
  · have symmetric := ad.2.2.2.1 0 (by omega)
    rw [show n-1-0=2 by omega,q0,q2] at symmetric
    omega
  · have symmetric := ad.2.2.2.1 0 (by omega)
    rw [show n-1-0=3 by omega,q0,q3] at symmetric
    omega
  · have symmetric := ad.2.2.2.1 0 (by omega)
    rw [show n-1-0=4 by omega,q0,q4] at symmetric
    omega
  · have symmetric := ad.2.2.2.1 0 (by omega)
    rw [show n-1-0=5 by omega,q0,q5] at symmetric
    omega
  · have symmetric := ad.2.2.2.1 0 (by omega)
    rw [show n-1-0=6 by omega,q0,q6] at symmetric
    omega
  · have symmetric := ad.2.2.2.1 1 (by omega)
    rw [show n-1-1=6 by omega,q1,q6] at symmetric
    omega
  · have symmetric := ad.2.2.2.1 2 (by omega)
    rw [show n-1-2=6 by omega,q2,q6] at symmetric
    omega
  · have symmetric := ad.2.2.2.1 3 (by omega)
    rw [show n-1-3=6 by omega,q3,q6] at symmetric
    omega
  · have symmetric := ad.2.2.2.1 4 (by omega)
    rw [show n-1-4=6 by omega,q4,q6] at symmetric
    omega

theorem six_three_twelve_predecessor
    (K L : Nat) (q r : Nat → Nat)
    (room : 7≤K) (ad : Admissible K q)
    (width : nextWidth q K=L)
    (maps : ∀ i,i<L → nextColumns q K i=r i)
    (head : wordPrefix r 7=[6,3,12,4,5,9,9]) :
    carry q K=0 ∧ K=L ∧
    ((wordPrefix q 7=[3,1,16,1,12,14,4] ∧ carry q 7=0) ∨
     (wordPrefix q 7=[3,1,16,1,12,14,9] ∧ carry q 7=1)) ∧
    carry q (K-7)=0 := by
  have targetRoom : 7≤L := by
    unfold nextWidth at width
    split at width <;> omega
  have r0 : r 0=6 := congrArg (fun w : List Nat => w.getD 0 0) head
  have r1 : r 1=3 := congrArg (fun w : List Nat => w.getD 1 0) head
  have bit := carry_bounded q K ad.2.2.1 K (by omega)
  have zero : carry q K=0 := by
    by_cases flat : carry q K=0
    · exact flat
    · have growing : carry q K=1 := by omega
      have outer := folded_emission_overflow q K 0 (by omega) growing
      rw [maps 0 (by omega),r0] at outer
      simp only [show carry q 0=0 by rfl,Nat.add_zero,Nat.sub_zero,
        extended,Nat.lt_irrefl,if_false,growing] at outer
      have reverseOuter := (folded_carry_transition q K 0
        (by omega) ad.2.2.2.1).2
      simp only [Nat.sub_zero,growing] at reverseOuter
      have next := reuseG42NLift[growing_emission] q K 1 ad
        (by decide) (by omega) growing
      rw [maps 1 (by omega),r1] at next
      change 3=(q 1+carry q 1)%10+(q 0+carry q (K-1))%10 at next
      exact False.elim (growing_six_three_impossible
        (q 0) (q 1) (carry q (K-1)) (carry q 1)
        (ad.2.2.1 0 (by omega))
        (carry_bounded q K ad.2.2.1 (K-1) (by omega))
        reverseOuter outer (by rfl) next)
  have same : K=L := by
    simpa only [nextWidth,zero,if_true] using width
  have bound : ∀ i,i<7 → q i≤18 := by
    intro i hi
    exact ad.2.2.1 i (by omega)
  have farBit : ∀ i,i≤7 → carry q (K-i)≤1 := by
    intro i hi
    exact carry_bounded q K ad.2.2.1 (K-i) (by omega)
  have ordinary : ∀ i,i<7 → carry q (i+1)=(q i+carry q i)/10 := by
    intro i hi
    rfl
  have reverse : ∀ i,i<7 → carry q (K-i)=(q i+carry q (K-(i+1)))/10 := by
    intro i hi
    have equation := (folded_carry_transition q K i (by omega) ad.2.2.2.1).2
    simpa only [show K-1-i=K-(i+1) by omega] using equation
  have emitted : ∀ i,i<7 →
      ([6,3,12,4,5,9,9] : List Nat).getD i 0 =
        (q i+carry q i)%10+(q i+carry q (K-(i+1)))%10 := by
    intro i hi
    have equation := folded_emission_no_overflow q K i
      (by omega) ad.2.2.2.1 zero
    rw [maps i (by omega),
      Direct196Overflow.ZeroGapBWhole.prefix_value r 7 _ head i hi,
      show K-1-i=K-(i+1) by omega] at equation
    exact equation
  obtain ⟨q0,q1,q2,q3,q4,q5,q6,far7⟩ :=
    flat_six_three_twelve_seven_prefix q (carry q) (fun i => carry q (K-i))
      bound farBit (by rfl) (by simpa only [Nat.sub_zero] using zero)
      ordinary reverse emitted
  have low6 : carry q 6=1 := by
    simp only [DecimalDigits.carry,q0,q1,q2,q3,q4,q5]
  have low7 : carry q 7=(q 6+1)/10 := by
    change (q 6+carry q 6)/10=(q 6+1)/10
    rw [low6]
  have alternatives :
      (wordPrefix q 7=[3,1,16,1,12,14,4] ∧ carry q 7=0) ∨
      (wordPrefix q 7=[3,1,16,1,12,14,9] ∧ carry q 7=1) := by
    rcases q6 with four | nine
    · apply Or.inl
      constructor
      · change [q 0,q 1,q 2,q 3,q 4,q 5,q 6]=[3,1,16,1,12,14,4]
        rw [q0,q1,q2,q3,q4,q5,four]
      · rw [four] at low7
        exact low7
    · apply Or.inr
      constructor
      · change [q 0,q 1,q 2,q 3,q 4,q 5,q 6]=[3,1,16,1,12,14,9]
        rw [q0,q1,q2,q3,q4,q5,nine]
      · rw [nine] at low7
        exact low7
  exact ⟨zero,same,alternatives,far7⟩

theorem actual_six_three_twelve_previous
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 7=[6,3,12,4,5,9,9]) :
    12≤n ∧ 17≤t ∧
    ∃ (e : Nat → Nat) (K : Nat),
      Canonical (orbit 196 (t-1)) e K ∧
      nextWidth (columnSum e K) K=n ∧
      (∀ i,i<n → nextColumns (columnSum e K) K i=columnSum d n i) ∧
      K=n ∧ carry (columnSum e K) K=0 ∧
      ((wordPrefix (columnSum e K) 7=[3,1,16,1,12,14,4] ∧
        carry (columnSum e K) 7=0) ∨
       (wordPrefix (columnSum e K) 7=[3,1,16,1,12,14,9] ∧
        carry (columnSum e K) 7=1)) ∧
      carry (columnSum e K) (K-7)=0 := by
  obtain ⟨u,W,canU,lower,upper⟩ := DecimalWidthGrowth.numeric196_width_bounds t
  obtain ⟨sameWidth,_⟩ :=
    SevenColumnKernel.PalindromeBridge.canonical_unique can canU
  have three : 3≤n := by omega
  have adD := canonical_admissible _ _ _ can
  have room : 12≤n := room_of_head n (columnSum d n) three adD head
  have clock : 17≤t := by omega
  obtain ⟨e,K,canE,next,maps⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns
      t n d (by omega) can
  have upperK : n≤K+1 := by
    rw [←next]
    unfold nextWidth
    split <;> omega
  have adE := canonical_admissible _ _ _ canE
  obtain ⟨zero,same,alternatives,far7⟩ :=
    six_three_twelve_predecessor K n (columnSum e K) (columnSum d n)
      (by omega) adE next maps head
  exact ⟨room,clock,e,K,canE,next,maps,same,zero,alternatives,far7⟩

private theorem growing_three_one_impossible
    (x y h low : Nat) (bound : x≤18) (bit : h≤1)
    (reverseOuter : 1=(x+h)/10)
    (outerEmission : 3=x%10+1) (ordinaryOne : low=x/10)
    (nextEmission : 1=(y+low)%10+(x+h)%10) : False := by
  have first : x=12 := by omega
  have lowOne : low=1 := by omega
  rw [first,lowOne] at nextEmission
  omega

private theorem flat_three_one_sixteen_six_prefix
    (q low far : Nat → Nat)
    (bound : ∀ i,i<6 → q i≤18)
    (bit : ∀ i,i≤6 → far i≤1)
    (lowZero : low 0=0) (farZero : far 0=0)
    (ordinary : ∀ i,i<6 → low (i+1)=(q i+low i)/10)
    (reverse : ∀ i,i<6 → far i=(q i+far (i+1))/10)
    (emitted : ∀ i,i<6 →
      ([3,1,16,1,12,14] : List Nat).getD i 0 =
        (q i+low i)%10+(q i+far (i+1))%10) :
    q 0=1 ∧ q 1=10 ∧ q 2=17 ∧ q 3=10 ∧ q 4=5 ∧ q 5=17 := by
  have emitted0 := emitted 0 (by decide)
  change 3=(q 0+low 0)%10+(q 0+far 1)%10 at emitted0
  have reverse0 := reverse 0 (by decide)
  have bound0 := bound 0 (by decide)
  have bit1 := bit 1 (by decide)
  have source0 : q 0=1 := by omega
  have far1 : far 1=1 := by omega
  have ordinary0 := ordinary 0 (by decide)
  have low1 : low 1=0 := by omega
  have emitted1 := emitted 1 (by decide)
  change 1=(q 1+low 1)%10+(q 1+far 2)%10 at emitted1
  have reverse1 := reverse 1 (by decide)
  have bound1 := bound 1 (by decide)
  have bit2 := bit 2 (by decide)
  have source1 : q 1=10 := by omega
  have far2 : far 2=1 := by omega
  have ordinary1 := ordinary 1 (by decide)
  have low2 : low 2=1 := by omega
  have emitted2 := emitted 2 (by decide)
  change 16=(q 2+low 2)%10+(q 2+far 3)%10 at emitted2
  have reverse2 := reverse 2 (by decide)
  have bound2 := bound 2 (by decide)
  have bit3 := bit 3 (by decide)
  have source2 : q 2=17 := by omega
  have far3 : far 3=1 := by omega
  have ordinary2 := ordinary 2 (by decide)
  have low3 : low 3=1 := by omega
  have emitted3 := emitted 3 (by decide)
  change 1=(q 3+low 3)%10+(q 3+far 4)%10 at emitted3
  have reverse3 := reverse 3 (by decide)
  have bound3 := bound 3 (by decide)
  have bit4 := bit 4 (by decide)
  have source3 : q 3=10 := by omega
  have far4 : far 4=0 := by omega
  have ordinary3 := ordinary 3 (by decide)
  have low4 : low 4=1 := by omega
  have emitted4 := emitted 4 (by decide)
  change 12=(q 4+low 4)%10+(q 4+far 5)%10 at emitted4
  have reverse4 := reverse 4 (by decide)
  have bound4 := bound 4 (by decide)
  have bit5 := bit 5 (by decide)
  have source4 : q 4=5 := by omega
  have far5 : far 5=1 := by omega
  have ordinary4 := ordinary 4 (by decide)
  have low5 : low 5=0 := by omega
  have emitted5 := emitted 5 (by decide)
  change 14=(q 5+low 5)%10+(q 5+far 6)%10 at emitted5
  have reverse5 := reverse 5 (by decide)
  have bound5 := bound 5 (by decide)
  have bit6 := bit 6 (by decide)
  have source5 : q 5=17 := by omega
  have far6 : far 6=0 := by omega
  have ordinary5 := ordinary 5 (by decide)
  have low6 : low 6=1 := by omega
  exact ⟨source0,source1,source2,source3,source4,source5⟩

private theorem flat_one_positive_impossible
    (x b : Nat) (positive : 0<x) (bit : b≤1)
    (reverse : 0=(x+b)/10)
    (emitted : 1=x%10+(x+b)%10) : False := by
  omega

private theorem growing_one_ten_seventeen_impossible
    (q low far : Nat → Nat)
    (positive : 0<q 0)
    (bound : ∀ i,i<6 → q i≤18)
    (bit : ∀ i,i≤6 → far i≤1)
    (lowZero : low 0=0)
    (outer : 1=q 0%10+1)
    (ordinary : ∀ i,i<6 → low (i+1)=(q i+low i)/10)
    (reverse : ∀ i,i<6 → far i=(q i+far (i+1))/10)
    (emitted : ∀ i,0<i → i<6 →
      ([1,10,17,10,5,17] : List Nat).getD i 0 =
        (q i+low i)%10+(q (i-1)+far i)%10) : False := by
  have bound0 := bound 0 (by decide)
  have source0 : q 0=10 := by omega
  have ordinary0 := ordinary 0 (by decide)
  have low1 : low 1=1 := by omega
  have emitted1 := emitted 1 (by decide) (by decide)
  change 10=(q 1+low 1)%10+(q 0+far 1)%10 at emitted1
  have reverse1 := reverse 1 (by decide)
  have bound1 := bound 1 (by decide)
  have bit1 := bit 1 (by decide)
  have bit2 := bit 2 (by decide)
  have far1 : far 1=1 := by omega
  have source1 : q 1=18 := by omega
  have ordinary1 := ordinary 1 (by decide)
  have low2 : low 2=1 := by omega
  have emitted2 := emitted 2 (by decide) (by decide)
  change 17=(q 2+low 2)%10+(q 1+far 2)%10 at emitted2
  have reverse2 := reverse 2 (by decide)
  have bound2 := bound 2 (by decide)
  have bit3 := bit 3 (by decide)
  have ordinary2 := ordinary 2 (by decide)
  have source2 : (q 2=8 ∧ low 3=0) ∨ (q 2=17 ∧ low 3=1) := by omega
  have emitted3 := emitted 3 (by decide) (by decide)
  change 10=(q 3+low 3)%10+(q 2+far 3)%10 at emitted3
  have reverse3 := reverse 3 (by decide)
  have bound3 := bound 3 (by decide)
  have bit4 := bit 4 (by decide)
  have ordinary3 := ordinary 3 (by decide)
  have source3 :
      (q 3=1 ∧ low 4=0) ∨ (q 3=10 ∧ low 4=1) ∨
      (q 3=2 ∧ low 4=0) ∨ (q 3=11 ∧ low 4=1) := by omega
  have emitted4 := emitted 4 (by decide) (by decide)
  change 5=(q 4+low 4)%10+(q 3+far 4)%10 at emitted4
  have reverse4 := reverse 4 (by decide)
  have bound4 := bound 4 (by decide)
  have bit5 := bit 5 (by decide)
  have source4 : q 4=3 ∨ q 4=4 ∨ q 4=12 ∨ q 4=13 := by omega
  have delayed : (q 4+far 5)%10≤5 := by omega
  have emitted5 := emitted 5 (by decide) (by decide)
  change 17=(q 5+low 5)%10+(q 4+far 5)%10 at emitted5
  have remainder : (q 5+low 5)%10<10 := Nat.mod_lt _ (by decide)
  omega

private theorem three_one_sixteen_predecessor
    (K L : Nat) (q r : Nat → Nat)
    (room : 6≤K) (ad : Admissible K q)
    (width : nextWidth q K=L)
    (maps : ∀ i,i<L → nextColumns q K i=r i)
    (head : wordPrefix r 6=[3,1,16,1,12,14]) :
    carry q K=0 ∧ K=L ∧ wordPrefix q 6=[1,10,17,10,5,17] := by
  have targetRoom : 6≤L := by
    unfold nextWidth at width
    split at width <;> omega
  have r0 : r 0=3 := congrArg (fun w : List Nat => w.getD 0 0) head
  have r1 : r 1=1 := congrArg (fun w : List Nat => w.getD 1 0) head
  have bit := carry_bounded q K ad.2.2.1 K (by omega)
  have zero : carry q K=0 := by
    by_cases flat : carry q K=0
    · exact flat
    · have growing : carry q K=1 := by omega
      have outer := folded_emission_overflow q K 0 (by omega) growing
      rw [maps 0 (by omega),r0] at outer
      simp only [show carry q 0=0 by rfl,Nat.add_zero,Nat.sub_zero,
        extended,Nat.lt_irrefl,if_false,growing] at outer
      have reverseOuter := (folded_carry_transition q K 0
        (by omega) ad.2.2.2.1).2
      simp only [Nat.sub_zero,growing] at reverseOuter
      have next := reuseG42NLift[growing_emission] q K 1 ad
        (by decide) (by omega) growing
      rw [maps 1 (by omega),r1] at next
      change 1=(q 1+carry q 1)%10+(q 0+carry q (K-1))%10 at next
      exact False.elim (growing_three_one_impossible
        (q 0) (q 1) (carry q (K-1)) (carry q 1)
        (ad.2.2.1 0 (by omega))
        (carry_bounded q K ad.2.2.1 (K-1) (by omega))
        reverseOuter outer (by rfl) next)
  have same : K=L := by
    simpa only [nextWidth,zero,if_true] using width
  have bound : ∀ i,i<6 → q i≤18 := by
    intro i hi
    exact ad.2.2.1 i (by omega)
  have farBit : ∀ i,i≤6 → carry q (K-i)≤1 := by
    intro i hi
    exact carry_bounded q K ad.2.2.1 (K-i) (by omega)
  have ordinary : ∀ i,i<6 → carry q (i+1)=(q i+carry q i)/10 := by
    intro i hi
    rfl
  have reverse : ∀ i,i<6 → carry q (K-i)=(q i+carry q (K-(i+1)))/10 := by
    intro i hi
    have equation := (folded_carry_transition q K i (by omega) ad.2.2.2.1).2
    simpa only [show K-1-i=K-(i+1) by omega] using equation
  have emitted : ∀ i,i<6 →
      ([3,1,16,1,12,14] : List Nat).getD i 0 =
        (q i+carry q i)%10+(q i+carry q (K-(i+1)))%10 := by
    intro i hi
    have equation := folded_emission_no_overflow q K i
      (by omega) ad.2.2.2.1 zero
    rw [maps i (by omega),
      Direct196Overflow.ZeroGapBWhole.prefix_value r 6 _ head i hi,
      show K-1-i=K-(i+1) by omega] at equation
    exact equation
  obtain ⟨q0,q1,q2,q3,q4,q5⟩ :=
    flat_three_one_sixteen_six_prefix q (carry q) (fun i => carry q (K-i))
      bound farBit (by rfl) (by simpa only [Nat.sub_zero] using zero)
      ordinary reverse emitted
  refine ⟨zero,same,?_⟩
  change [q 0,q 1,q 2,q 3,q 4,q 5]=[1,10,17,10,5,17]
  rw [q0,q1,q2,q3,q4,q5]

private theorem one_ten_seventeen_no_predecessor
    (K L : Nat) (q r : Nat → Nat)
    (room : 6≤K) (ad : Admissible K q)
    (width : nextWidth q K=L)
    (maps : ∀ i,i<L → nextColumns q K i=r i)
    (head : wordPrefix r 6=[1,10,17,10,5,17]) : False := by
  have targetRoom : 6≤L := by
    unfold nextWidth at width
    split at width <;> omega
  have r0 : r 0=1 := congrArg (fun w : List Nat => w.getD 0 0) head
  have bit := carry_bounded q K ad.2.2.1 K (by omega)
  by_cases zero : carry q K=0
  · have outer := folded_emission_no_overflow q K 0
      (by omega) ad.2.2.2.1 zero
    rw [maps 0 (by omega),r0] at outer
    simp only [show carry q 0=0 by rfl,Nat.add_zero,Nat.sub_zero] at outer
    have reverseOuter := (folded_carry_transition q K 0
      (by omega) ad.2.2.2.1).2
    simp only [Nat.sub_zero,zero] at reverseOuter
    exact flat_one_positive_impossible (q 0) (carry q (K-1))
      ad.2.1 (carry_bounded q K ad.2.2.1 (K-1) (by omega))
      reverseOuter outer
  · have growing : carry q K=1 := by omega
    have outer := folded_emission_overflow q K 0 (by omega) growing
    rw [maps 0 (by omega),r0] at outer
    simp only [show carry q 0=0 by rfl,Nat.add_zero,Nat.sub_zero,
      extended,Nat.lt_irrefl,if_false,growing] at outer
    have bound : ∀ i,i<6 → q i≤18 := by
      intro i hi
      exact ad.2.2.1 i (by omega)
    have farBit : ∀ i,i≤6 → carry q (K-i)≤1 := by
      intro i hi
      exact carry_bounded q K ad.2.2.1 (K-i) (by omega)
    have ordinary : ∀ i,i<6 → carry q (i+1)=(q i+carry q i)/10 := by
      intro i hi
      rfl
    have reverse : ∀ i,i<6 → carry q (K-i)=(q i+carry q (K-(i+1)))/10 := by
      intro i hi
      have equation := (folded_carry_transition q K i (by omega) ad.2.2.2.1).2
      simpa only [show K-1-i=K-(i+1) by omega] using equation
    have emitted : ∀ i,0<i → i<6 →
        ([1,10,17,10,5,17] : List Nat).getD i 0 =
          (q i+carry q i)%10+(q (i-1)+carry q (K-i))%10 := by
      intro i positive inside
      have equation := reuseG42NLift[growing_emission] q K i ad
        positive (by omega) growing
      rw [maps i (by omega),
        Direct196Overflow.ZeroGapBWhole.prefix_value r 6 _ head i inside] at equation
      exact equation
    exact growing_one_ten_seventeen_impossible q (carry q)
      (fun i => carry q (K-i)) ad.2.1 bound farBit (by rfl) outer
      ordinary reverse emitted

theorem actual_six_three_twelve_impossible
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 7=[6,3,12,4,5,9,9]) : False := by
  obtain ⟨room,clock,e,E,canE,nextE,mapE,sameE,zeroE,alternatives,farE⟩ :=
    actual_six_three_twelve_previous t n d can head
  have headE : wordPrefix (columnSum e E) 6=[3,1,16,1,12,14] := by
    rcases alternatives with left | right
    · have shorter := congrArg (fun w : List Nat => w.take 6) left.1
      change wordPrefix (columnSum e E) 6=[3,1,16,1,12,14] at shorter
      exact shorter
    · have shorter := congrArg (fun w : List Nat => w.take 6) right.1
      change wordPrefix (columnSum e E) 6=[3,1,16,1,12,14] at shorter
      exact shorter
  obtain ⟨f,F,canF,nextF,mapF⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns
      (t-1) E e (by omega) canE
  rw [show t-1-1=t-2 by omega] at canF
  have upperF : E≤F+1 := by
    rw [←nextF]
    unfold nextWidth
    split <;> omega
  have adF := canonical_admissible _ _ _ canF
  obtain ⟨zeroF,sameF,headF⟩ :=
    three_one_sixteen_predecessor F E (columnSum f F) (columnSum e E)
      (by omega) adF nextF mapF headE
  obtain ⟨g,G,canG,nextG,mapG⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns
      (t-2) F f (by omega) canF
  rw [show t-2-1=t-3 by omega] at canG
  have upperG : F≤G+1 := by
    rw [←nextG]
    unfold nextWidth
    split <;> omega
  have adG := canonical_admissible _ _ _ canG
  exact one_ten_seventeen_no_predecessor G F (columnSum g G) (columnSum f F)
    (by omega) adG nextG mapG headF

#print axioms six_three_twelve_predecessor
#print axioms actual_six_three_twelve_previous
#print axioms actual_six_three_twelve_impossible
end Direct196Overflow.COneAOneG42NPredecessor
