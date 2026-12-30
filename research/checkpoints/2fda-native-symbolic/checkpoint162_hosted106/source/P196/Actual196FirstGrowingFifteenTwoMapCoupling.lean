import P196.Actual196TenTwoFourCommonGrowingSourceFrame

/-!
The supplied I15 branch across the SAME two growing maps.
The complete common six-column frame and both maps are retained.
The two private emission utilities are exact earlier accepted-frame copies,
via the shared common-J frame; they receive zero new helper credit.
This module adds no actual entrance or inverse enumeration.
-/
namespace Actual196FirstGrowingFifteenTwoMapCoupling

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196TenTwoFourCommonGrowingSourceFrame
open Actual196BSecondNongrowingRootOneGrowingRestriction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem reverse_frame (q : Nat → Nat) (K i : Nat)
    (ha : Admissible K q) (hi : i < K) :
    SevenColumn.carry (q i) (DecimalDigits.carry q (K-(i+1))) =
      DecimalDigits.carry q (K-i) := by
  have h := (folded_carry_transition q K i hi ha.2.2.2.1).2
  rw [show K-1-i=K-(i+1) by omega] at h
  exact h.symm

private theorem growing_emission (q : Nat → Nat) (K i : Nat)
    (ha : Admissible K q) (hi : i < K) (hpos : 0 < i)
    (hg : DecimalDigits.carry q K = 1) :
    nextColumns q K i =
      SevenColumn.lowDigit (q i) (DecimalDigits.carry q i) +
      SevenColumn.lowDigit (q (i-1)) (DecimalDigits.carry q (K-i)) := by
  have he := folded_emission_overflow q K i hi hg
  have hd := folded_delay_update q K (i-1) (by omega) ha.2.2.2.1
  rw [show i-1+1=i by omega,show K-1-(i-1)=K-i by omega] at hd
  rw [hd] at he
  exact he

private theorem eight_carry_zero (u : Nat) (hu : u<2) :
    SevenColumn.carry 8 u=0 := by
  unfold SevenColumn.carry
  omega

private theorem fifteen_forces_seven (j u : Nat)
    (hj : j≤12) (heq : j=7+9*u) :
    j=7 ∧ u=0 := by
  omega

private theorem fifteen_next_cases (j i g h : Nat)
    (hg : g<2) (hh : h<2)
    (hjlo : 5≤j+1) (hjhi : j≤15)
    (hilo : 9≤i) (hihi : i≤14)
    (hrev : SevenColumn.carry j h=g)
    (hemit : i=SevenColumn.lowDigit j 0+SevenColumn.lowDigit 7 g) :
    (4≤j ∧ j≤7 ∧ g=0 ∧ i=j+7) ∨
    (11≤j ∧ j≤15 ∧ g=1 ∧ i=j-2) := by
  have hgCases : g=0 ∨ g=1 := by omega
  rcases hgCases with hg0 | hg1
  · have hj10 : j<10 := by
      rw [hg0] at hrev
      unfold SevenColumn.carry at hrev
      omega
    have hmod : SevenColumn.lowDigit j 0=j := by
      simpa only [SevenColumn.lowDigit,Nat.add_zero] using Nat.mod_eq_of_lt hj10
    have hi : i=j+7 := by
      rw [hmod,hg0] at hemit
      simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hemit
    exact Or.inl ⟨by omega,by omega,hg0,hi⟩
  · have hj9 : 9≤j := by
      rw [hg1] at hrev
      unfold SevenColumn.carry at hrev
      omega
    have hj10 : 10≤j := by
      by_cases hnine : j=9
      · have hi17 : i=17 := by
          simpa only [hnine,hg1,SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hemit
        omega
      · omega
    have hdiv : j/10=1 := by omega
    have _hdecomposition := Nat.mod_add_div j 10
    rw [hdiv] at _hdecomposition
    have hmod : SevenColumn.lowDigit j 0=j-10 := by
      unfold SevenColumn.lowDigit
      simp only [Nat.add_zero]
      omega
    have hi : i=j-2 := by
      rw [hmod,hg1] at hemit
      have hexact : i=(j-10)+8 := by
        simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hemit
      omega
    exact Or.inr ⟨by omega,hjhi,hg1,hi⟩

structure FifteenTwoGrowingFrame (K N L : Nat)
    (q j i : Nat → Nat) (a b c d e f g h : Nat) : Prop where
  q_admissible : Admissible K q
  j_admissible : Admissible N j
  source_width : 8≤K
  width_qj : K+1=N
  width_ji : N+1=L
  grow_q : DecimalDigits.carry q K=1
  grow_j : DecimalDigits.carry j N=1
  map_qj : ∀ k, k<N → nextColumns q K k=j k
  map_ji : ∀ k, k<L → nextColumns j N k=i k
  common_six : CommonGrowingSixFrame K q a b c d e
  original_j_prefix : wordPrefix j 6=[10,2,4,4,9,8]
  original_j_lower_six : DecimalDigits.carry j 6=0
  original_i_seventh : i 6=15
  original_i_eighth_lower : 9≤i 7
  original_i_eighth_upper : i 7≤14
  f_bit : f<2
  g_bit : g<2
  h_bit : h<2
  source_seven :
    wordPrefix q 7=[9,12,1+9*a,3+9*b,6+9*c,2+9*d,5+9*e]
  source_lower_seven : DecimalDigits.carry q 7=e
  source_reverse_seven : DecimalDigits.carry q (K-7)=f
  source_reverse_transition : SevenColumn.carry (q 6) f=e
  middle_seven : wordPrefix j 7=[10,2,4,4,9,8,7]
  middle_lower_seven : DecimalDigits.carry j 7=0
  middle_reverse_six : DecimalDigits.carry j (N-6)=0
  middle_reverse_seven : DecimalDigits.carry j (N-7)=g
  middle_reverse_eight : DecimalDigits.carry j (N-8)=h
  source_eighth_emission :
    j 7=SevenColumn.lowDigit (q 7) e+
      SevenColumn.lowDigit (5+9*e) f
  middle_eighth_emission :
    i 7=SevenColumn.lowDigit (j 7) 0+SevenColumn.lowDigit 7 g
  middle_eighth_reverse : SevenColumn.carry (j 7) h=g
  middle_eighth_cases :
    (4≤j 7 ∧ j 7≤7 ∧ g=0 ∧ i 7=j 7+7) ∨
    (11≤j 7 ∧ j 7≤15 ∧ g=1 ∧ i 7=j 7-2)


theorem fifteen_two_growing_coupling
    (q j i : Nat → Nat) (K N L : Nat)
    (haq : Admissible K q) (haj : Admissible N j)
    (hK : 8≤K) (hKN : K+1=N) (hNL : N+1=L)
    (hgq : DecimalDigits.carry q K=1)
    (hgj : DecimalDigits.carry j N=1)
    (hmapq : ∀ k, k<N → nextColumns q K k=j k)
    (hmapj : ∀ k, k<L → nextColumns j N k=i k)
    (hpj : wordPrefix j 6=[10,2,4,4,9,8])
    (hjl6 : DecimalDigits.carry j 6=0)
    (hi6 : i 6=15) (hi7lo : 9≤i 7) (hi7hi : i 7≤14) :
    ∃ a b c d e f g h, FifteenTwoGrowingFrame K N L q j i a b c d e f g h := by
  have hK6 : 6≤K := by omega
  have hk6 : 6<K := by omega
  have hk7 : 7<K := by omega
  have hn6 : 6<N := by omega
  have hn7 : 7<N := by omega
  have hl6 : 6<L := by omega
  have hl7 : 7<L := by omega
  obtain ⟨a,b,c,d,e,hcommon⟩ :=
    ten_two_four_four_nine_eight_growing_source q j K N
      haq hK6 hKN hgq hmapq hpj
  have hq5 : q 5=2+9*d :=
    congrArg (fun xs : List Nat => xs.getD 5 0) hcommon.source_prefix
  have hj5 : j 5=8 :=
    congrArg (fun xs : List Nat => xs.getD 5 0) hpj
  let u := DecimalDigits.carry j (N-6)
  let f := DecimalDigits.carry q (K-7)
  let g := DecimalDigits.carry j (N-7)
  let h := DecimalDigits.carry j (N-8)
  have hub : u<2 :=
    Nat.lt_succ_of_le
      (DecimalDigits.carry_bounded j N haj.2.2.1 (N-6) (Nat.sub_le N 6))
  have hfb : f<2 :=
    Nat.lt_succ_of_le
      (DecimalDigits.carry_bounded q K haq.2.2.1 (K-7) (Nat.sub_le K 7))
  have hgb : g<2 :=
    Nat.lt_succ_of_le
      (DecimalDigits.carry_bounded j N haj.2.2.1 (N-7) (Nat.sub_le N 7))
  have hhb : h<2 :=
    Nat.lt_succ_of_le
      (DecimalDigits.carry_bounded j N haj.2.2.1 (N-8) (Nat.sub_le N 8))
  have hq6lt : q 6<19 := Nat.lt_succ_of_le (haq.2.2.1 6 hk6)
  have hj6lt : j 6<19 := Nat.lt_succ_of_le (haj.2.2.1 6 hn6)
  have hprevq6 : SevenColumn.carry (2+9*d) e=d := by
    rw [←hq5]
    exact hcommon.last_reverse
  have hemq6 := growing_emission q K 6 haq hk6 (by decide) hgq
  change nextColumns q K 6=
    SevenColumn.lowDigit (q 6) (DecimalDigits.carry q 6)+
      SevenColumn.lowDigit (q 5) (DecimalDigits.carry q (K-6)) at hemq6
  rw [hmapq 6 hn6,hcommon.lower_six,hq5,hcommon.reverse_six] at hemq6
  have hj6bounds := growing_output_bounds 2 d (j 6) (q 6) e
    hcommon.d_bit hcommon.e_bit hprevq6 hemq6
  have hrj6 := reverse_frame j N 6 haj hn6
  change SevenColumn.carry (j 6) g=u at hrj6
  have hemj6 := growing_emission j N 6 haj hn6 (by decide) hgj
  change nextColumns j N 6=
    SevenColumn.lowDigit (j 6) (DecimalDigits.carry j 6)+
      SevenColumn.lowDigit (j 5) u at hemj6
  rw [hmapj 6 hl6,hi6,hjl6,hj5] at hemj6
  have hprevj6 : SevenColumn.carry (8+9*0) u=0 := by
    simpa only [Nat.mul_zero,Nat.add_zero] using eight_carry_zero u hub
  obtain ⟨hj6shape,_hj6carry⟩ :=
    growing_source_balance 8 7 0 (j 6) u g
      (by decide) (by decide) (by decide) hj6lt hub hgb hprevj6 hemj6 hrj6
  obtain ⟨hj6,hu0⟩ := fifteen_forces_seven (j 6) u hj6bounds.2 hj6shape
  have hjl7 : DecimalDigits.carry j 7=0 := by
    change (j 6+DecimalDigits.carry j 6)/10=0
    rw [hj6,hjl6]
  have hrq6 := reverse_frame q K 6 haq hk6
  change SevenColumn.carry (q 6) f=DecimalDigits.carry q (K-6) at hrq6
  rw [hcommon.reverse_six] at hrq6
  have hemq6seven : 2+5=
      SevenColumn.lowDigit (q 6) d+SevenColumn.lowDigit (2+9*d) e := by
    simpa only [hj6,Nat.reduceAdd] using hemq6
  obtain ⟨hq6,hqcarry7⟩ :=
    growing_source_balance 2 5 d (q 6) e f
      (by decide) (by decide) hcommon.d_bit hq6lt hcommon.e_bit hfb
      hprevq6 hemq6seven hrq6
  have hql7 : DecimalDigits.carry q 7=e := by
    change SevenColumn.carry (q 6) (DecimalDigits.carry q 6)=e
    rw [hcommon.lower_six]
    exact hqcarry7
  have hsource7 :
      wordPrefix q 7=[9,12,1+9*a,3+9*b,6+9*c,2+9*d,5+9*e] := by
    change wordPrefix q 6 ++ [q 6]=_
    rw [hcommon.source_prefix,hq6]
    rfl
  have hmiddle7 : wordPrefix j 7=[10,2,4,4,9,8,7] := by
    change wordPrefix j 6 ++ [j 6]=_
    rw [hpj,hj6]
    rfl
  have hemq7 := growing_emission q K 7 haq hk7 (by decide) hgq
  change nextColumns q K 7=
    SevenColumn.lowDigit (q 7) (DecimalDigits.carry q 7)+
      SevenColumn.lowDigit (q 6) f at hemq7
  rw [hmapq 7 hn7,hql7,hq6] at hemq7
  have hprevq7 : SevenColumn.carry (5+9*e) f=e := by
    rw [←hq6]
    exact hrq6
  have hj7bounds := growing_output_bounds 5 e (j 7) (q 7) f
    hcommon.e_bit hfb hprevq7 hemq7
  have hemj7 := growing_emission j N 7 haj hn7 (by decide) hgj
  change nextColumns j N 7=
    SevenColumn.lowDigit (j 7) (DecimalDigits.carry j 7)+
      SevenColumn.lowDigit (j 6) g at hemj7
  rw [hmapj 7 hl7,hjl7,hj6] at hemj7
  have hrj7 := reverse_frame j N 7 haj hn7
  change SevenColumn.carry (j 7) h=g at hrj7
  have hcases := fifteen_next_cases (j 7) (i 7) g h
    hgb hhb hj7bounds.1 hj7bounds.2 hi7lo hi7hi hrj7 hemj7
  refine ⟨a,b,c,d,e,f,g,h,{
    q_admissible := haq
    j_admissible := haj
    source_width := hK
    width_qj := hKN
    width_ji := hNL
    grow_q := hgq
    grow_j := hgj
    map_qj := hmapq
    map_ji := hmapj
    common_six := hcommon
    original_j_prefix := hpj
    original_j_lower_six := hjl6
    original_i_seventh := hi6
    original_i_eighth_lower := hi7lo
    original_i_eighth_upper := hi7hi
    f_bit := hfb
    g_bit := hgb
    h_bit := hhb
    source_seven := hsource7
    source_lower_seven := hql7
    source_reverse_seven := rfl
    source_reverse_transition := hrq6
    middle_seven := hmiddle7
    middle_lower_seven := hjl7
    middle_reverse_six := hu0
    middle_reverse_seven := rfl
    middle_reverse_eight := rfl
    source_eighth_emission := hemq7
    middle_eighth_emission := hemj7
    middle_eighth_reverse := hrj7
    middle_eighth_cases := hcases
  }⟩

#print axioms fifteen_two_growing_coupling

end Actual196FirstGrowingFifteenTwoMapCoupling
