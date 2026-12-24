import P196.Foundations.LychrelDigitSums

/-!
An interior coefficient between two zero pairs is even in every actual
paired-column image; in particular, the block 0,0,13,0,0 is excluded.
Both width branches use the same source word and its recursively computed
decimal carries. This is an image restriction, not a reachability claim
for the regular family or the orbit of 196.
-/

namespace X07AdaptiveZeros
open DecimalDigits FoldedDecimal

set_option autoImplicit false

private theorem zero_output_carry_monotone (q : Nat → Nat) (L a : Nat)
    (ha : Admissible L q) (hab : a<L) (hz : output q a=0) :
    carry q a≤carry q (a+1) := by
  have he := column_equation q a
  have hc := carry_bounded q L ha.2.2.1 a (by omega)
  rw [hz] at he
  omega

private theorem equal_zero_outputs_have_equal_ports
    (q : Nat → Nat) (L a b : Nat)
    (ha : Admissible L q) (hab : a<L) (hbb : b<L)
    (heq : q a=q b) (hza : output q a=0) (hzb : output q b=0) :
    carry q a=carry q b ∧ carry q (a+1)=carry q (b+1) := by
  have hea := column_equation q a
  have heb := column_equation q b
  have hca := carry_bounded q L ha.2.2.1 a (by omega)
  have hcb := carry_bounded q L ha.2.2.1 b (by omega)
  rw [hza] at hea
  rw [hzb] at heb
  omega

private theorem no_growth_zero_outputs (q : Nat → Nat) (L a : Nat)
    (hg : carry q L=0) (hz : nextColumns q L a=0) :
    output q a=0 ∧ output q (L-1-a)=0 := by
  simp only [nextColumns,hg,if_true,columnSum,reflected] at hz
  omega

private theorem growth_zero_outputs (q : Nat → Nat) (L a : Nat)
    (hapos : 0<a) (hab : a<L) (hg : carry q L=1)
    (hz : nextColumns q L a=0) :
    output q a=0 ∧ output q (L-a)=0 := by
  have hm : L-a<L := by omega
  simp only [nextColumns,hg,Nat.one_ne_zero,if_false,columnSum,reflected,
    Nat.add_sub_cancel,extended,hab,hm,if_true] at hz
  omega

/-- Two adjacent zero target columns force equality of the two carry ports
at each end of that pair. These are actual source carries. -/
private theorem no_growth_zero_pair_ports (q : Nat → Nat) (L a : Nat)
    (ha : Admissible L q) (hab : a+1<L) (hg : carry q L=0)
    (hz0 : nextColumns q L a=0) (hz1 : nextColumns q L (a+1)=0) :
    carry q a=carry q (L-a) ∧
      carry q (a+2)=carry q (L-a-2) := by
  have h0 := no_growth_zero_outputs q L a hg hz0
  have h1 := no_growth_zero_outputs q L (a+1) hg hz1
  have hp0 := equal_zero_outputs_have_equal_ports q L a (L-1-a)
    ha (by omega) (by omega) (ha.2.2.2.1 a (by omega)) h0.1 h0.2
  have hp1 := equal_zero_outputs_have_equal_ports q L (a+1) (L-1-(a+1))
    ha hab (by omega) (ha.2.2.2.1 (a+1) hab) h1.1 h1.2
  have hm0 := zero_output_carry_monotone q L a ha (by omega) h0.1
  have hm1 := zero_output_carry_monotone q L (a+1) ha hab h1.1
  have hp0' : carry q a=carry q (L-a-1) ∧
      carry q (a+1)=carry q (L-a) := by
    constructor
    · simpa only [show L-1-a=L-a-1 by omega] using hp0.1
    · simpa only [show L-1-a+1=L-a by omega] using hp0.2
  have hp1' : carry q (a+1)=carry q (L-a-2) ∧
      carry q (a+2)=carry q (L-a-1) := by
    constructor
    · simpa only [show L-1-(a+1)=L-a-2 by omega] using hp1.1
    · simpa only [show L-1-(a+1)+1=L-a-1 by omega,
        show a+1+1=a+2 by omega] using hp1.2
  rw [show a+1+1=a+2 by omega] at hm1
  omega

private theorem no_growth_isolated_even
    (q : Nat → Nat) (L i : Nat) (ha : Admissible L q)
    (hi : 3≤i) (hiL : i+2<L) (hg : carry q L=0)
    (hz0 : nextColumns q L (i-2)=0)
    (hz1 : nextColumns q L (i-1)=0)
    (hz3 : nextColumns q L (i+1)=0)
    (hz4 : nextColumns q L (i+2)=0) :
    nextColumns q L i%2=0 := by
  have hleft := no_growth_zero_pair_ports q L (i-2) ha (by omega) hg
    hz0 (by simpa only [show i-2+1=i-1 by omega] using hz1)
  have hright := no_growth_zero_pair_ports q L (i+1) ha (by omega) hg
    hz3 (by simpa only [show i+1+1=i+2 by omega] using hz4)
  have hl : carry q i=carry q (L-i) := by
    simpa only [show i-2+2=i by omega,
      show L-(i-2)-2=L-i by omega] using hleft.2
  have hr : carry q (i+1)=carry q (L-1-i) := by
    simpa only [show L-(i+1)=L-1-i by omega] using hright.1
  have he0 := column_equation q i
  have he1 := column_equation q (L-1-i)
  have hs := ha.2.2.2.1 i (by omega)
  have hc0 := carry_bounded q L ha.2.2.1 i (by omega)
  have hc1 := carry_bounded q L ha.2.2.1 (i+1) (by omega)
  have hd0 := output_bounded q i
  have hd1 := output_bounded q (L-1-i)
  rw [show L-1-i+1=L-i by omega] at he1
  have hsame : output q i=output q (L-1-i) := by omega
  simp only [nextColumns,hg,if_true,columnSum,reflected]
  rw [hsame]
  omega

private theorem growth_isolated_even
    (q : Nat → Nat) (L i : Nat) (ha : Admissible L q)
    (hi : 3≤i) (hiL : i+2<L) (hg : carry q L=1)
    (hz0 : nextColumns q L (i-2)=0)
    (hz1 : nextColumns q L (i-1)=0)
    (hz3 : nextColumns q L (i+1)=0)
    (hz4 : nextColumns q L (i+2)=0) :
    nextColumns q L i%2=0 := by
  let j := L-i
  have hj : 3≤j := by dsimp [j]; omega
  have hjL : j+2<L := by dsimp [j]; omega
  have h0 := growth_zero_outputs q L (i-2) (by omega) (by omega) hg hz0
  have h1 := growth_zero_outputs q L (i-1) (by omega) (by omega) hg hz1
  have h3 := growth_zero_outputs q L (i+1) (by omega) (by omega) hg hz3
  have h4 := growth_zero_outputs q L (i+2) (by omega) (by omega) hg hz4
  have hjp1 : output q (j+1)=0 := by
    simpa only [show L-(i-1)=j+1 by dsimp [j]; omega] using h1.2
  have hjm1 : output q (j-1)=0 := by
    simpa only [show L-(i+1)=j-1 by dsimp [j]; omega] using h3.2
  have hjm2 : output q (j-2)=0 := by
    simpa only [show L-(i+2)=j-2 by dsimp [j]; omega] using h4.2
  have hs0 : q (i-2)=q (j+1) := by
    simpa only [show L-1-(i-2)=j+1 by dsimp [j]; omega] using
      ha.2.2.2.1 (i-2) (by omega)
  have hs3 : q (i+1)=q (j-2) := by
    simpa only [show L-1-(i+1)=j-2 by dsimp [j]; omega] using
      ha.2.2.2.1 (i+1) (by omega)
  have hp0 := (equal_zero_outputs_have_equal_ports q L (i-2) (j+1)
    ha (by omega) (by omega) hs0 h0.1 hjp1).1
  have hp3 := (equal_zero_outputs_have_equal_ports q L (i+1) (j-2)
    ha (by omega) (by omega) hs3 h3.1 hjm2).1
  have hm0 := zero_output_carry_monotone q L (i-2) ha (by omega) h0.1
  have hm1 := zero_output_carry_monotone q L (i-1) ha (by omega) h1.1
  have hm2 := zero_output_carry_monotone q L (j-2) ha (by omega) hjm2
  have hm3 := zero_output_carry_monotone q L (j-1) ha (by omega) hjm1
  rw [show i-2+1=i-1 by omega] at hm0
  rw [show i-1+1=i by omega] at hm1
  rw [show j-2+1=j-1 by omega] at hm2
  rw [show j-1+1=j by omega] at hm3
  have he0 := column_equation q i
  have he1 := column_equation q j
  have he2 := column_equation q (i-1)
  have he3 := column_equation q (j-1)
  rw [h1.1,show i-1+1=i by omega] at he2
  rw [hjm1,show j-1+1=j by omega] at he3
  have hs2 : q (i-1)=q j := by
    simpa only [show L-1-(i-1)=j by dsimp [j]; omega] using
      ha.2.2.2.1 (i-1) (by omega)
  have hs1 : q i=q (j-1) := by
    simpa only [show L-1-i=j-1 by dsimp [j]; omega] using
      ha.2.2.2.1 i (by omega)
  have hci := carry_bounded q L ha.2.2.1 i (by omega)
  have hcj := carry_bounded q L ha.2.2.1 j (by omega)
  have hdi := output_bounded q i
  have hdj := output_bounded q j
  have hi' : i<L := by omega
  have hm : L-i<L := by omega
  have hout : nextColumns q L i=output q i+output q j := by
    simpa only [nextColumns,hg,Nat.one_ne_zero,if_false,columnSum,reflected,
      Nat.add_sub_cancel,extended,hi',hm,if_true,j]
  rw [hout]
  rcases (show carry q i=0 ∨ carry q i=1 by omega) with hci0 | hci1 <;>
    rcases (show carry q j=0 ∨ carry q j=1 by omega) with hcj0 | hcj1 <;>
    omega

/-- Every interior image coefficient between two adjacent zero pairs is
even. Both ordinary width branches use their actual shared carries. -/
theorem next_columns_isolated_even
    (q : Nat → Nat) (L i : Nat) (ha : Admissible L q)
    (hi : 3≤i) (hiL : i+2<L)
    (hz0 : nextColumns q L (i-2)=0)
    (hz1 : nextColumns q L (i-1)=0)
    (hz3 : nextColumns q L (i+1)=0)
    (hz4 : nextColumns q L (i+2)=0) :
    nextColumns q L i%2=0 := by
  by_cases hg : carry q L=0
  · exact no_growth_isolated_even q L i ha hi hiL hg hz0 hz1 hz3 hz4
  · have hc := carry_bounded q L ha.2.2.1 L (Nat.le_refl _)
    have hg1 : carry q L=1 := by omega
    exact growth_isolated_even q L i ha hi hiL hg1 hz0 hz1 hz3 hz4

/-- The preserved specific API used by the critical-front history cut. -/
theorem next_columns_no_isolated_thirteen
    (q : Nat → Nat) (L i : Nat) (ha : Admissible L q)
    (hi : 3≤i) (hiL : i+2<L)
    (hz0 : nextColumns q L (i-2)=0)
    (hz1 : nextColumns q L (i-1)=0)
    (hz3 : nextColumns q L (i+1)=0)
    (hz4 : nextColumns q L (i+2)=0) :
    nextColumns q L i≠13 := by
  have he := next_columns_isolated_even q L i ha hi hiL hz0 hz1 hz3 hz4
  intro h13
  rw [h13] at he
  omega

#print axioms next_columns_isolated_even
#print axioms next_columns_no_isolated_thirteen
end X07AdaptiveZeros
