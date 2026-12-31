import P196.Direct196Overflow.BFiveNineTenFifteenNineNineForwardCollar

/-!
SOURCE_ONLY_UNCOMPILED.
The SAME next forward row after [5,9,10,15,9,9].
beta and gamma are actual reflected carries on consecutive explicit rows.
Both beta branches are retained. A conditional original coefficient6=9
forces gamma=0 only in the beta=1 branch. Coordinates are zero-based.
No inverse search, original table regeneration or occurrence claim is used.
-/
namespace Direct196Overflow.BFiveNineTenFifteenNineNineForwardNext
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Direct196Overflow.BFiveNineTenFifteenNineNineForwardCollar
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

def SecondHead (beta gamma : Nat) : List Nat :=
  if beta=0 then [2,1,11,3,1+gamma,9*(1-gamma)]
  else [2,1,11,4,3,0]

def NextForwardCollarAt (n : Nat) (r : Nat → Nat) (beta : Nat) : Prop :=
  let gamma := carry r (n-6)
  carry r n=1 ∧ nextWidth r n=n+1 ∧ gamma<2 ∧
  carry r 6=1-beta ∧
  wordPrefix (nextColumns r n) 6=SecondHead beta gamma ∧
  (r 6=9*(1-beta) →
    carry r 7=1-beta ∧
    (beta=0 → carry r (n-7)=gamma) ∧
    (beta=1 → gamma=0) ∧
    nextColumns r n 6=9*(1-beta)*(1-gamma))

theorem successor_forward_collar
    (r : Nat → Nat) (n beta : Nat) (room : 6≤n)
    (ad : Admissible n r) (betaBit : beta<2)
    (head : wordPrefix r 6=[11,9,1,11+beta,9*(1-beta),9*(1-beta)]) :
    NextForwardCollarAt n r beta := by
  have r0 : r 0=11 := congrArg (fun xs : List Nat => xs.getD 0 0) head
  have r1 : r 1=9 := congrArg (fun xs : List Nat => xs.getD 1 0) head
  have r2 : r 2=1 := congrArg (fun xs : List Nat => xs.getD 2 0) head
  have r3 : r 3=11+beta := congrArg (fun xs : List Nat => xs.getD 3 0) head
  have r4 : r 4=9*(1-beta) := congrArg (fun xs : List Nat => xs.getD 4 0) head
  have r5 : r 5=9*(1-beta) := congrArg (fun xs : List Nat => xs.getD 5 0) head
  have room7 : 7≤n := by
    by_cases wide : 7≤n
    · exact wide
    · have reflected := ad.2.2.2.1 0 (by omega)
      rw [show n-1-0=5 by omega,r0,r5] at reflected
      omega
  let gamma := carry r (n-6)
  have gammaBit : gamma<2 := by
    have bound := carry_bounded r n ad.2.2.1 (n-6) (by omega)
    change gamma≤1 at bound
    omega
  have growing : carry r n=1 :=
    OverflowNormalizationNine.outer_large_overflow r n ad (by omega)
  have lowSix : carry r 6=1-beta := by
    rcases (show beta=0 ∨ beta=1 by omega) with b0 | b1
    · simp [carry,r0,r1,r2,r3,r4,r5,b0]
    · simp [carry,r0,r1,r2,r3,r4,r5,b1]
  have imageSix : wordPrefix (nextColumns r n) 6=SecondHead beta gamma := by
    have image := actual_forwardPrefix r n 6 ad room
    rw [head] at image
    change forwardPrefix [11,9,1,11+beta,9*(1-beta),9*(1-beta)] gamma=
      wordPrefix (nextColumns r n) 6 at image
    rcases (show beta=0 ∨ beta=1 by omega) with b0 | b1
    · rcases (show gamma=0 ∨ gamma=1 by omega) with g0 | g1
      · simpa [SecondHead,b0,g0,forwardPrefix,lowDigits,highDigits,List.zipWith]
          using image.symm
      · simpa [SecondHead,b0,g1,forwardPrefix,lowDigits,highDigits,List.zipWith]
          using image.symm
    · rcases (show gamma=0 ∨ gamma=1 by omega) with g0 | g1
      · simpa [SecondHead,b1,g0,forwardPrefix,lowDigits,highDigits,List.zipWith]
          using image.symm
      · simpa [SecondHead,b1,g1,forwardPrefix,lowDigits,highDigits,List.zipWith]
          using image.symm
  refine ⟨growing,?_,gammaBit,lowSix,imageSix,?_⟩
  · simp only [nextWidth,growing,Nat.one_ne_zero,ite_false]
  · intro sixth
    have lowSeven : carry r 7=1-beta := by
      change (r 6+carry r 6)/10=1-beta
      rw [sixth,lowSix]
      rcases (show beta=0 ∨ beta=1 by omega) with b0 | b1
      · simp [b0]
      · simp [b1]
    have reflected := (folded_carry_transition r n 6 (by omega) ad.2.2.2.1).2
    rw [show n-1-6=n-7 by omega,sixth] at reflected
    change gamma=(9*(1-beta)+carry r (n-7))/10 at reflected
    have farBit := carry_bounded r n ad.2.2.1 (n-7) (by omega)
    have farZero : beta=0 → carry r (n-7)=gamma := by
      intro b0
      simp only [b0,Nat.sub_zero,Nat.mul_one] at reflected
      omega
    have gammaZero : beta=1 → gamma=0 := by
      intro b1
      simp only [b1,Nat.sub_self,Nat.mul_zero,Nat.zero_add] at reflected
      omega
    have nextSeven : nextColumns r n 6=9*(1-beta)*(1-gamma) := by
      have delay := folded_delay_update r n 5 (by omega) ad.2.2.2.1
      change extended r n (n-6)=(r 5+carry r (n-1-5))%10 at delay
      rw [show n-1-5=n-6 by omega,r5] at delay
      change extended r n (n-6)=(9*(1-beta)+gamma)%10 at delay
      have emitted := folded_emission_overflow r n 6 (by omega) growing
      rw [sixth,lowSix,delay] at emitted
      rcases (show beta=0 ∨ beta=1 by omega) with b0 | b1
      · rcases (show gamma=0 ∨ gamma=1 by omega) with g0 | g1
        · simpa [b0,g0] using emitted
        · simpa [b0,g1] using emitted
      · have g0 := gammaZero b1
        simpa [b1,g0] using emitted
    exact ⟨lowSeven,farZero,gammaZero,nextSeven⟩

theorem actual_current_forward_two
    (t n : Nat) (d : Nat → Nat) (room : 6≤n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 6=[5,9,10,15,9,9]) :
    let q := columnSum d n
    let e := output q
    let r := columnSum e n
    let f := extended r n
    let beta := carry q (n-6)
    let gamma := carry r (n-6)
    CurrentForwardCollarAt n q ∧
    Canonical (orbit 196 (t+1)) e n ∧
    (∀ i,i<n → nextColumns q n i=r i) ∧
    NextForwardCollarAt n r beta ∧
    Canonical (orbit 196 (t+2)) f (n+1) ∧
    (∀ i,i<n+1 → nextColumns r n i=columnSum f (n+1) i) ∧
    wordPrefix (columnSum f (n+1)) 6=SecondHead beta gamma ∧
    (q 6=9 →
      (beta=1 → gamma=0) ∧
      wordPrefix (columnSum f (n+1)) 7=
        SecondHead beta gamma ++ [9*(1-beta)*(1-gamma)]) := by
  let q := columnSum d n
  let e := output q
  let r := columnSum e n
  let f := extended r n
  let beta := carry q (n-6)
  let gamma := carry r (n-6)
  obtain ⟨firstFacts,canE,mapE,firstSix,firstSeven⟩ :=
    actual_current_forward_collar t n d room can head
  have betaBit : beta<2 := firstFacts.2.2.2.1
  have secondFacts : NextForwardCollarAt n r beta :=
    successor_forward_collar r n beta room
      (canonical_admissible _ _ _ canE) betaBit firstSix
  have fields := secondFacts
  obtain ⟨growing,_width,_gammaBit,_lowSix,imageSix,seven⟩ := fields
  have canF : Canonical (orbit 196 (t+2)) f (n+1) := by
    change Canonical (step (orbit 196 (t+1)))
      (extended (columnSum e n) n) (n+1)
    exact canonical_next_overflow (orbit 196 (t+1)) e n canE growing
  have mapF : ∀ i,i<n+1 → nextColumns r n i=columnSum f (n+1) i := by
    intro i _fit
    simp only [nextColumns,growing,Nat.one_ne_zero,ite_false]
  have imageF : wordPrefix (columnSum f (n+1)) 6=SecondHead beta gamma := by
    simpa only [nextColumns,growing,Nat.one_ne_zero,ite_false] using imageSix
  refine ⟨firstFacts,canE,mapE,secondFacts,canF,mapF,imageF,?_⟩
  intro nine
  have sixth : r 6=9*(1-beta) :=
    congrArg (fun xs : List Nat => xs.getD 6 0) (firstSeven nine)
  obtain ⟨_lowSeven,_farZero,gammaZero,nextSeven⟩ := seven sixth
  refine ⟨gammaZero,?_⟩
  have appended := congrArg (fun xs : List Nat => xs ++ [nextColumns r n 6]) imageSix
  change wordPrefix (nextColumns r n) 7=
    SecondHead beta gamma ++ [nextColumns r n 6] at appended
  rw [nextSeven] at appended
  simpa only [nextColumns,growing,Nat.one_ne_zero,ite_false] using appended

#print axioms successor_forward_collar
#print axioms actual_current_forward_two
#print axioms SecondHead
#print axioms NextForwardCollarAt
end Direct196Overflow.BFiveNineTenFifteenNineNineForwardNext
