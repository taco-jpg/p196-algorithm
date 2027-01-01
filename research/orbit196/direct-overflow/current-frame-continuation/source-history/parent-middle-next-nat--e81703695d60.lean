import P196.Foundations.LychrelDigitSums

/-!
SOURCE_ONLY_UNCOMPILED_DRAFT.
Direct carry constraints for a physical predecessor of the retained
N prefix [6,3,12,4,5,9,9]. The actual earlier canonical witness and
clock/width attachment remain unfinished. Any later actual wrapper must
retain the SAME predecessor, exact nextWidth and complete nextColumns map.
No inverse enumeration, pruning, N exclusion or strict return is asserted.
-/
namespace Direct196Overflow.COneAOneG42NPredecessorDraft
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

theorem growing_six_three_impossible
    (x y h low : Nat) (bound : x≤18) (bit : h≤1)
    (reverseOuter : 1=(x+h)/10)
    (outerEmission : 6=x%10+1) (ordinaryOne : low=x/10)
    (nextEmission : 3=(y+low)%10+(x+h)%10) : False := by
  have first : x=15 := by omega
  have lowOne : low=1 := by omega
  rw [first,lowOne] at nextEmission
  omega

theorem flat_six_three_twelve_seven_prefix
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

#print axioms growing_six_three_impossible
#print axioms flat_six_three_twelve_seven_prefix
end Direct196Overflow.COneAOneG42NPredecessorDraft
