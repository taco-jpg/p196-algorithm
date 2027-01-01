import P196.Foundations.LychrelDigitSums

/-! SOURCE_ONLY_UNCOMPILED_DRAFT.
Direct carry obstructions for the SAME older rows of retained N.
These are symbolic Nat lemmas. No actual predecessor, inverse list,
pruning certificate, or global exclusion is asserted in this draft.
-/
namespace Direct196Overflow.COneAOneG42NOlderDraft
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

theorem growing_three_one_impossible
    (x y h low : Nat) (bound : x≤18) (bit : h≤1)
    (reverseOuter : 1=(x+h)/10)
    (outerEmission : 3=x%10+1) (ordinaryOne : low=x/10)
    (nextEmission : 1=(y+low)%10+(x+h)%10) : False := by
  have first : x=12 := by omega
  have lowOne : low=1 := by omega
  rw [first,lowOne] at nextEmission
  omega

theorem flat_three_one_sixteen_six_prefix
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

theorem flat_one_positive_impossible
    (x b : Nat) (positive : 0<x) (bit : b≤1)
    (reverse : 0=(x+b)/10)
    (emitted : 1=x%10+(x+b)%10) : False := by
  omega

theorem growing_one_ten_seventeen_impossible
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

#print axioms growing_three_one_impossible
#print axioms flat_three_one_sixteen_six_prefix
#print axioms flat_one_positive_impossible
#print axioms growing_one_ten_seventeen_impossible
end Direct196Overflow.COneAOneG42NOlderDraft
