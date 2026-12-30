import P196.Actual196SourceNineE8EighthScalar
import P196.Actual196SourceNineSeventhCoupling

/-!
Next-column coupling on the SAME supplied source-nine maps.
The concrete frame/prefix helpers retain their existing proofs unchanged.
The fifth/sixth setup now reuses the six private arithmetic proof bodies from
accepted source62e754f655b1f2e6c0f7eb931a826d10a860fede, with zero novelty credit.
Further seventh/eighth calculations use separate small arithmetic lemmas.
This source addresses original090 strict CPU termination at1200 seconds;
the empty original log does not identify its precise internal cause.
The public seventh theorem is invoked directly for P6=18.
The two eighth helpers are the same accepted folded identities at index7.
No original orbit membership, new age, or new original entrance is assumed.
-/
namespace Actual196SourceNineE8EighthCoupling

open DecimalDigits FoldedDecimal SevenColumnProjection SevenColumn
open Actual196SourceNineE8EighthScalar

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem coupled_nongrowing_fifth_frame
    (q : Nat → Nat) (K : Nat) (ha : Admissible K q)
    (hK : 5 ≤ K) (ho : DecimalDigits.carry q K = 0) :
    DecimalDigits.carry q (K-5) < 2 ∧
    SevenColumn.carry (q 4) (DecimalDigits.carry q (K-5)) =
      DecimalDigits.carry q (K-4) ∧
    nextColumns q K 4 =
      lowDigit (q 4) (DecimalDigits.carry q 4) +
      lowDigit (q 4) (DecimalDigits.carry q (K-5)) := by
  have hi : 4 < K := by omega
  have hindex : K-1-4 = K-5 := by omega
  have hbit := DecimalDigits.carry_bounded q K ha.2.2.1 (K-5) (by omega)
  have htransition := folded_carry_transition q K 4 hi ha.2.2.2.1
  have hemission := folded_emission_no_overflow q K 4 hi ha.2.2.2.1 ho
  refine ⟨by omega,?_,?_⟩
  · unfold SevenColumn.carry
    rw [← hindex]
    exact htransition.2.symm
  · change nextColumns q K 4 =
      (q 4+DecimalDigits.carry q 4)%10 +
      (q 4+DecimalDigits.carry q (K-5))%10
    rw [← hindex]
    exact hemission

private theorem coupled_growing_fifth_frame
    (q : Nat → Nat) (K : Nat) (ha : Admissible K q)
    (hK : 5 ≤ K) (ho : DecimalDigits.carry q K = 1) :
    DecimalDigits.carry q (K-5) < 2 ∧
    SevenColumn.carry (q 4) (DecimalDigits.carry q (K-5)) =
      DecimalDigits.carry q (K-4) ∧
    nextColumns q K 4 =
      lowDigit (q 4) (DecimalDigits.carry q 4) +
      lowDigit (q 3) (DecimalDigits.carry q (K-4)) := by
  have hi : 4 < K := by omega
  have hindex : K-1-4 = K-5 := by omega
  have hdelayindex : K-1-3 = K-4 := by omega
  have hbit := DecimalDigits.carry_bounded q K ha.2.2.1 (K-5) (by omega)
  have htransition := folded_carry_transition q K 4 hi ha.2.2.2.1
  have hemission := folded_emission_overflow q K 4 hi ho
  have hdelay := folded_delay_update q K 3 (by omega) ha.2.2.2.1
  have hdelay' :
      extended q K (K-4) =
        lowDigit (q 3) (DecimalDigits.carry q (K-4)) := by
    change extended q K (K-4) =
      (q 3+DecimalDigits.carry q (K-1-3))%10 at hdelay
    rw [hdelayindex] at hdelay
    exact hdelay
  refine ⟨by omega,?_,?_⟩
  · unfold SevenColumn.carry
    rw [← hindex]
    exact htransition.2.symm
  · rw [hdelay'] at hemission
    exact hemission

private theorem coupled_nongrowing_sixth_frame
    (q : Nat → Nat) (K : Nat) (ha : Admissible K q)
    (hK : 6 ≤ K) (ho : DecimalDigits.carry q K = 0) :
    DecimalDigits.carry q (K-6) < 2 ∧
    SevenColumn.carry (q 5) (DecimalDigits.carry q (K-6)) =
      DecimalDigits.carry q (K-5) ∧
    nextColumns q K 5 =
      lowDigit (q 5) (DecimalDigits.carry q 5) +
      lowDigit (q 5) (DecimalDigits.carry q (K-6)) := by
  have hi : 5 < K := by omega
  have hindex : K-1-5 = K-6 := by omega
  have hbit := DecimalDigits.carry_bounded q K ha.2.2.1 (K-6) (by omega)
  have htransition := folded_carry_transition q K 5 hi ha.2.2.2.1
  have hemission := folded_emission_no_overflow q K 5 hi ha.2.2.2.1 ho
  refine ⟨by omega,?_,?_⟩
  · unfold SevenColumn.carry
    rw [← hindex]
    exact htransition.2.symm
  · change nextColumns q K 5 =
      (q 5+DecimalDigits.carry q 5)%10 +
      (q 5+DecimalDigits.carry q (K-6))%10
    rw [← hindex]
    exact hemission

private theorem coupled_growing_sixth_frame
    (q : Nat → Nat) (K : Nat) (ha : Admissible K q)
    (hK : 6 ≤ K) (ho : DecimalDigits.carry q K = 1) :
    DecimalDigits.carry q (K-6) < 2 ∧
    SevenColumn.carry (q 5) (DecimalDigits.carry q (K-6)) =
      DecimalDigits.carry q (K-5) ∧
    nextColumns q K 5 =
      lowDigit (q 5) (DecimalDigits.carry q 5) +
      lowDigit (q 4) (DecimalDigits.carry q (K-5)) := by
  have hi : 5 < K := by omega
  have hindex : K-1-5 = K-6 := by omega
  have hdelayindex : K-1-4 = K-5 := by omega
  have hbit := DecimalDigits.carry_bounded q K ha.2.2.1 (K-6) (by omega)
  have htransition := folded_carry_transition q K 5 hi ha.2.2.2.1
  have hemission := folded_emission_overflow q K 5 hi ho
  have hdelay := folded_delay_update q K 4 (by omega) ha.2.2.2.1
  have hdelay' :
      extended q K (K-5) =
        lowDigit (q 4) (DecimalDigits.carry q (K-5)) := by
    change extended q K (K-5) =
      (q 4+DecimalDigits.carry q (K-1-4))%10 at hdelay
    rw [hdelayindex] at hdelay
    exact hdelay
  refine ⟨by omega,?_,?_⟩
  · unfold SevenColumn.carry
    rw [← hindex]
    exact htransition.2.symm
  · rw [hdelay'] at hemission
    exact hemission

private theorem coupled_prefix_five_carries
    (q : Nat → Nat) (a b c d e : Nat)
    (hp : wordPrefix q 5 = [a,b,c,d,e]) :
    DecimalDigits.carry q 4 =
      SevenColumn.carry d (SevenColumn.carry c
        (SevenColumn.carry b (SevenColumn.carry a 0))) ∧
    DecimalDigits.carry q 5 =
      SevenColumn.carry e (SevenColumn.carry d
        (SevenColumn.carry c (SevenColumn.carry b (SevenColumn.carry a 0)))) := by
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hp
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hp
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) hp
  have h3 := congrArg (fun s : List Nat => s.getD 3 0) hp
  have h4 := congrArg (fun s : List Nat => s.getD 4 0) hp
  change q 0 = a at h0
  change q 1 = b at h1
  change q 2 = c at h2
  change q 3 = d at h3
  change q 4 = e at h4
  constructor <;>
    simp only [DecimalDigits.carry,h0,h1,h2,h3,h4,SevenColumn.carry]


private theorem coupled_nongrowing_seventh_frame
    (q : Nat → Nat) (K : Nat) (ha : Admissible K q)
    (hK : 7 ≤ K) (ho : DecimalDigits.carry q K = 0) :
    DecimalDigits.carry q (K-7) < 2 ∧
    SevenColumn.carry (q 6) (DecimalDigits.carry q (K-7)) =
      DecimalDigits.carry q (K-6) ∧
    nextColumns q K 6 =
      lowDigit (q 6) (DecimalDigits.carry q 6) +
      lowDigit (q 6) (DecimalDigits.carry q (K-7)) := by
  have hi : 6 < K := by omega
  have hindex : K-1-6 = K-7 := by omega
  have hbit := DecimalDigits.carry_bounded q K ha.2.2.1 (K-7) (by omega)
  have htransition := folded_carry_transition q K 6 hi ha.2.2.2.1
  have hemission := folded_emission_no_overflow q K 6 hi ha.2.2.2.1 ho
  refine ⟨by omega,?_,?_⟩
  · unfold SevenColumn.carry
    rw [← hindex]
    exact htransition.2.symm
  · change nextColumns q K 6 =
      (q 6+DecimalDigits.carry q 6)%10 +
      (q 6+DecimalDigits.carry q (K-7))%10
    rw [← hindex]
    exact hemission

private theorem coupled_growing_seventh_frame
    (q : Nat → Nat) (K : Nat) (ha : Admissible K q)
    (hK : 7 ≤ K) (ho : DecimalDigits.carry q K = 1) :
    DecimalDigits.carry q (K-7) < 2 ∧
    SevenColumn.carry (q 6) (DecimalDigits.carry q (K-7)) =
      DecimalDigits.carry q (K-6) ∧
    nextColumns q K 6 =
      lowDigit (q 6) (DecimalDigits.carry q 6) +
      lowDigit (q 5) (DecimalDigits.carry q (K-6)) := by
  have hi : 6 < K := by omega
  have hindex : K-1-6 = K-7 := by omega
  have hdelayindex : K-1-5 = K-6 := by omega
  have hbit := DecimalDigits.carry_bounded q K ha.2.2.1 (K-7) (by omega)
  have htransition := folded_carry_transition q K 6 hi ha.2.2.2.1
  have hemission := folded_emission_overflow q K 6 hi ho
  have hdelay := folded_delay_update q K 5 (by omega) ha.2.2.2.1
  have hdelay' :
      extended q K (K-6) =
        lowDigit (q 5) (DecimalDigits.carry q (K-6)) := by
    change extended q K (K-6) =
      (q 5+DecimalDigits.carry q (K-1-5))%10 at hdelay
    rw [hdelayindex] at hdelay
    exact hdelay
  refine ⟨by omega,?_,?_⟩
  · unfold SevenColumn.carry
    rw [← hindex]
    exact htransition.2.symm
  · rw [hdelay'] at hemission
    exact hemission

private theorem coupled_nongrowing_eighth_frame
    (q : Nat → Nat) (K : Nat) (ha : Admissible K q)
    (hK : 8 ≤ K) (ho : DecimalDigits.carry q K = 0) :
    DecimalDigits.carry q (K-8) < 2 ∧
    SevenColumn.carry (q 7) (DecimalDigits.carry q (K-8)) =
      DecimalDigits.carry q (K-7) ∧
    nextColumns q K 7 =
      lowDigit (q 7) (DecimalDigits.carry q 7) +
      lowDigit (q 7) (DecimalDigits.carry q (K-8)) := by
  have hi : 7 < K := by omega
  have hindex : K-1-7 = K-8 := by omega
  have hbit := DecimalDigits.carry_bounded q K ha.2.2.1 (K-8) (by omega)
  have htransition := folded_carry_transition q K 7 hi ha.2.2.2.1
  have hemission := folded_emission_no_overflow q K 7 hi ha.2.2.2.1 ho
  refine ⟨by omega,?_,?_⟩
  · unfold SevenColumn.carry
    rw [← hindex]
    exact htransition.2.symm
  · change nextColumns q K 7 =
      (q 7+DecimalDigits.carry q 7)%10 +
      (q 7+DecimalDigits.carry q (K-8))%10
    rw [← hindex]
    exact hemission

private theorem coupled_growing_eighth_frame
    (q : Nat → Nat) (K : Nat) (ha : Admissible K q)
    (hK : 8 ≤ K) (ho : DecimalDigits.carry q K = 1) :
    DecimalDigits.carry q (K-8) < 2 ∧
    SevenColumn.carry (q 7) (DecimalDigits.carry q (K-8)) =
      DecimalDigits.carry q (K-7) ∧
    nextColumns q K 7 =
      lowDigit (q 7) (DecimalDigits.carry q 7) +
      lowDigit (q 6) (DecimalDigits.carry q (K-7)) := by
  have hi : 7 < K := by omega
  have hindex : K-1-7 = K-8 := by omega
  have hdelayindex : K-1-6 = K-7 := by omega
  have hbit := DecimalDigits.carry_bounded q K ha.2.2.1 (K-8) (by omega)
  have htransition := folded_carry_transition q K 7 hi ha.2.2.2.1
  have hemission := folded_emission_overflow q K 7 hi ho
  have hdelay := folded_delay_update q K 6 (by omega) ha.2.2.2.1
  have hdelay' :
      extended q K (K-7) =
        lowDigit (q 6) (DecimalDigits.carry q (K-7)) := by
    change extended q K (K-7) =
      (q 6+DecimalDigits.carry q (K-1-6))%10 at hdelay
    rw [hdelayindex] at hdelay
    exact hdelay
  refine ⟨by omega,?_,?_⟩
  · unfold SevenColumn.carry
    rw [← hindex]
    exact htransition.2.symm
  · rw [hdelay'] at hemission
    exact hemission

private theorem seventh_bit_cases (n : Nat) (hn : n < 2) :
    n=0 ∨ n=1 := by omega

private theorem seventh_first_reverse_one
    (n : Nat) (hn : n ≤ 1) (h : 17=9+(7+n)%10) : n=1 := by
  omega

private theorem seventh_nine_reverse_one
    (n : Nat) (hn : n < 2) (h : (9+n)/10=1) : n=1 := by
  omega

private theorem seventh_j_sixth_value
    (j n : Nat) (hn : n < 2) (h : j=6+(5+n)%10) : j=11+n := by
  omega

private theorem seventh_unwrapped_growing
    (x n a y : Nat) (hx : x ≤ 18) (hn : n < 2) (ha : a ≤ 8)
    (h : y=x%10+(a+(x+n)/10)%10) :
    y=x%10+a+(x+n)/10 := by
  have hcarry : (x+n)/10 ≤ 1 := by omega
  have hsmall : a+(x+n)/10 < 10 := by omega
  rw [Nat.mod_eq_of_lt hsmall] at h
  simpa only [Nat.add_assoc] using h

private theorem seventh_sixth_forward_carries
    (j i nk nj : Nat) (hk : nk < 2) (hj : nj < 2)
    (hJ : j=11+nk) (hI : i=(j+1)%10+(j+nj)%10) :
    (j+1)/10=1 ∧ (i+1)/10=0 := by
  rcases seventh_bit_cases nk hk with rfl | rfl <;>
    rcases seventh_bit_cases nj hj with rfl | rfl
  all_goals
    simp only [Nat.add_zero,Nat.reduceAdd] at hJ
    subst j
    simp only [Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] at hI
    subst i
    decide

private theorem eighth_carry_fifteen (n : Nat) (hn : n<2) :
    (15+n)/10=1 := by omega

private theorem eighth_emit_fifteen (j n : Nat) (hn : n<2)
    (h : j=5+(15+n)%10) : j=10+n := by omega

private theorem eighth_carry_ten_bits (n m : Nat) (hn : n<2) (hm : m<2) :
    (10+n+m)/10=1 := by omega

private theorem eighth_emit_ten_bits (i n m : Nat) (hn : n<2) (hm : m<2)
    (h : i=(10+n+1)%10+(10+n+m)%10) : i=1+2*n+m := by omega

private theorem eighth_carry_small_bits (n m r : Nat)
    (hn : n<2) (hm : m<2) (hr : r<2) : (1+2*n+m+r)/10=0 := by omega

private theorem eighth_w_fifth (w n : Nat) (hn : n<2)
    (h : w=7+(13+n)/10) : w=8 := by omega

private theorem eighth_v_fifth (v n : Nat) (hn : n<2)
    (h : v=14+(8+n)/10) : v=14 := by omega

private theorem eighth_u_fifth (u n : Nat) (hn : n<2)
    (h : u=4+(14+n)%10) : u=8+n := by omega

private theorem eighth_terminal_fifth (u nv nu : Nat)
    (hv : nv<2) (hu : nu<2) (h : u=8+nv) (hc : (u+nu)/10=1) :
    nv=1 ∧ u=9 ∧ nu=1 := by omega

private theorem eighth_q_seventh (x y n m r : Nat)
    (hn : n<2) (hm : m<2) (hr : r<2)
    (hx : x=1+2*n+m) (hy : y=x%10+(x+r)%10) :
    y=2*x+r := by omega

private theorem eighth_w_seventh (x y n : Nat) (hn : n<2)
    (h : y=(x+1)%10+(13+n)%10) :
    y=(x+1)%10+3+n := by omega

private theorem eighth_v_seventh (x y n : Nat) (hn : n<2)
    (h : y=x%10+(8+n)%10) :
    y=x%10+8+n := by omega

private theorem eighth_a_reverse_six (n : Nat) (hn : n≤1)
    (h : 18=9+(8+n)%10) : n=1 := by omega

private theorem eighth_b_reverse_six (w n : Nat) (hw : w<2) (hn : n≤1)
    (h : 9=(9+9*w)%10+n%10) : n=w := by
  rcases seventh_bit_cases w hw with rfl | rfl <;>
    simp only [Nat.reduceMul,Nat.reduceAdd,Nat.reduceMod] at h ⊢ <;> omega

private theorem eighth_b_lower_seven (w : Nat) (hw : w<2) :
    (9+9*w)/10=w := by omega

private theorem same_chain_first_reverse_zero
    (P K J I Q W V U : Nat → Nat) (N H M L p q : Nat)
    (hP : Admissible N P) (hK : Admissible H K)
    (hJ : Admissible H J) (hI : Admissible H I)
    (hQ : Admissible H Q) (hW : Admissible M W)
    (hV : Admissible L V) (hU : Admissible L U)
    (hN : 7 ≤ N) (hH : 7 ≤ H) (hM : 7 ≤ M) (hL : 7 ≤ L)
    (hp : p < 2) (hq : q < 2)
    (hPg : DecimalDigits.carry P N = 1)
    (hKng : DecimalDigits.carry K H = 0)
    (hJng : DecimalDigits.carry J H = 0)
    (hIng : DecimalDigits.carry I H = 0)
    (hQg : DecimalDigits.carry Q H = 1)
    (hWg : DecimalDigits.carry W M = 1)
    (hVng : DecimalDigits.carry V L = 0)
    (hUng : DecimalDigits.carry U L = 0)
    (hPp : wordPrefix P 5 = [10,1+9*p,7+9*q,7,9])
    (hKp : wordPrefix K 5 = [1,2,8,14,17])
    (hJp : wordPrefix J 5 = [2,4,17,9,15])
    (hIp : wordPrefix I 5 = [4,9,15,0,12])
    (hQp : wordPrefix Q 5 = [9,9,10,2,4])
    (hWp : wordPrefix W 5 = [10,9,0,3,6])
    (hVp : wordPrefix V 5 = [1,0,10,3,9])
    (hUp : wordPrefix U 5 = [2,1,0,8,9])
    (hPK : ∀ i, i < H → nextColumns P N i = K i)
    (hKJ : ∀ i, i < H → nextColumns K H i = J i)
    (hJI : ∀ i, i < H → nextColumns J H i = I i)
    (hIQ : ∀ i, i < H → nextColumns I H i = Q i)
    (hQW : ∀ i, i < M → nextColumns Q H i = W i)
    (hWV : ∀ i, i < L → nextColumns W M i = V i)
    (hVU : ∀ i, i < L → nextColumns V L i = U i)
    (hUTfour : nextColumns U L 4 = 9) (hP15 : P 5 = 15) :
    P 6 = 18 ∧ DecimalDigits.carry P 6 = 1 ∧ DecimalDigits.carry K (H-7) = 0 := by
  obtain ⟨hPReverseSix,hP18⟩ :=
    Actual196SourceNineSeventhCoupling.source_nine_fifteen_seventh_coupling
      P K J I Q W V U N H M L p q hP hK hJ hI hQ hW hV hU
      hN hH hM hL hp hq hPg hKng hJng hIng hQg hWg hVng hUng
      hPp hKp hJp hIp hQp hWp hVp hUp hPK hKJ hJI hIQ hQW hWV hVU
      hUTfour hP15
  have plo : DecimalDigits.carry P 4 = 0 ∧ DecimalDigits.carry P 5 = 0 := by
    have h := coupled_prefix_five_carries P 10 (1+9*p) (7+9*q) 7 9 hPp
    have hpc : p = 0 ∨ p = 1 := seventh_bit_cases p hp
    have hqc : q = 0 ∨ q = 1 := seventh_bit_cases q hq
    rcases hpc with rfl | rfl <;> rcases hqc with rfl | rfl <;>
      simpa only [SevenColumn.carry,Nat.reduceMul,Nat.reduceAdd,Nat.reduceDiv] using h
  have klo : DecimalDigits.carry K 4 = 1 ∧ DecimalDigits.carry K 5 = 1 := by
    simpa only [SevenColumn.carry,Nat.reduceAdd,Nat.reduceDiv] using
      coupled_prefix_five_carries K 1 2 8 14 17 hKp
  have jlo : DecimalDigits.carry J 4 = 1 ∧ DecimalDigits.carry J 5 = 1 := by
    simpa only [SevenColumn.carry,Nat.reduceAdd,Nat.reduceDiv] using
      coupled_prefix_five_carries J 2 4 17 9 15 hJp
  have ilo : DecimalDigits.carry I 4 = 0 ∧ DecimalDigits.carry I 5 = 1 := by
    simpa only [SevenColumn.carry,Nat.reduceAdd,Nat.reduceDiv] using
      coupled_prefix_five_carries I 4 9 15 0 12 hIp
  have qlo : DecimalDigits.carry Q 4 = 0 ∧ DecimalDigits.carry Q 5 = 0 := by
    simpa only [SevenColumn.carry,Nat.reduceAdd,Nat.reduceDiv] using
      coupled_prefix_five_carries Q 9 9 10 2 4 hQp
  have wlo : DecimalDigits.carry W 4 = 0 ∧ DecimalDigits.carry W 5 = 0 := by
    simpa only [SevenColumn.carry,Nat.reduceAdd,Nat.reduceDiv] using
      coupled_prefix_five_carries W 10 9 0 3 6 hWp
  have vlo : DecimalDigits.carry V 4 = 0 ∧ DecimalDigits.carry V 5 = 0 := by
    simpa only [SevenColumn.carry,Nat.reduceAdd,Nat.reduceDiv] using
      coupled_prefix_five_carries V 1 0 10 3 9 hVp
  have ulo : DecimalDigits.carry U 4 = 0 ∧ DecimalDigits.carry U 5 = 0 := by
    simpa only [SevenColumn.carry,Nat.reduceAdd,Nat.reduceDiv] using
      coupled_prefix_five_carries U 2 1 0 8 9 hUp
  have p3 : P 3 = 7 := congrArg (fun s : List Nat => s.getD 3 0) hPp
  have p4 : P 4 = 9 := congrArg (fun s : List Nat => s.getD 4 0) hPp
  have k4 : K 4 = 17 := congrArg (fun s : List Nat => s.getD 4 0) hKp
  have j4 : J 4 = 15 := congrArg (fun s : List Nat => s.getD 4 0) hJp
  have i4 : I 4 = 12 := congrArg (fun s : List Nat => s.getD 4 0) hIp
  have q4 : Q 4 = 4 := congrArg (fun s : List Nat => s.getD 4 0) hQp
  have w4 : W 4 = 6 := congrArg (fun s : List Nat => s.getD 4 0) hWp
  have v4 : V 4 = 9 := congrArg (fun s : List Nat => s.getD 4 0) hVp
  have u4 : U 4 = 9 := congrArg (fun s : List Nat => s.getD 4 0) hUp
  have pFifth := coupled_growing_fifth_frame P N hP (Nat.le_trans (by decide : 5 ≤ 7) hN) hPg
  have kFifth := coupled_nongrowing_fifth_frame K H hK (Nat.le_trans (by decide : 5 ≤ 7) hH) hKng
  have jFifth := coupled_nongrowing_fifth_frame J H hJ (Nat.le_trans (by decide : 5 ≤ 7) hH) hJng
  have iFifth := coupled_nongrowing_fifth_frame I H hI (Nat.le_trans (by decide : 5 ≤ 7) hH) hIng
  have vFifth := coupled_nongrowing_fifth_frame V L hV (Nat.le_trans (by decide : 5 ≤ 7) hL) hVng
  have uFifth := coupled_nongrowing_fifth_frame U L hU (Nat.le_trans (by decide : 5 ≤ 7) hL) hUng
  have pReverseFour : DecimalDigits.carry P (N-4) = 1 := by
    have hbit := DecimalDigits.carry_bounded P N hP.2.2.1 (N-4) (Nat.sub_le N 4)
    have hem := pFifth.2.2
    rw [hPK 4 (Nat.lt_of_lt_of_le (by decide : 4 < 7) hH),k4,p4,p3,plo.1] at hem
    simp only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] at hem
    exact seventh_first_reverse_one (DecimalDigits.carry P (N-4)) hbit hem
  have pReverse : DecimalDigits.carry P (N-5) = 1 := by
    have hbit := pFifth.1
    have ht := pFifth.2.1
    rw [p4,pReverseFour] at ht
    simp only [SevenColumn.carry] at ht
    exact seventh_nine_reverse_one (DecimalDigits.carry P (N-5)) hbit ht
  have kReverse : DecimalDigits.carry K (H-5) = 0 := by
    by_cases hz : DecimalDigits.carry K (H-5) = 0
    · exact hz
    · have hbit := kFifth.1
      have hother : DecimalDigits.carry K (H-5) = 1 :=
        (seventh_bit_cases (DecimalDigits.carry K (H-5)) hbit).resolve_left hz
      have hem := kFifth.2.2
      rw [hKJ 4 (Nat.lt_of_lt_of_le (by decide : 4 < 7) hH),j4,k4,klo.1,hother] at hem
      change (15 : Nat) = 16 at hem
      exact False.elim ((by decide : (15 : Nat) ≠ 16) hem)
  have jReverse : DecimalDigits.carry J (H-5) = 1 := by
    by_cases hz : DecimalDigits.carry J (H-5) = 1
    · exact hz
    · have hbit := jFifth.1
      have hother : DecimalDigits.carry J (H-5) = 0 :=
        (seventh_bit_cases (DecimalDigits.carry J (H-5)) hbit).resolve_right hz
      have hem := jFifth.2.2
      rw [hJI 4 (Nat.lt_of_lt_of_le (by decide : 4 < 7) hH),i4,j4,jlo.1,hother] at hem
      change (12 : Nat) = 11 at hem
      exact False.elim ((by decide : (12 : Nat) ≠ 11) hem)
  have iReverse : DecimalDigits.carry I (H-5) = 0 := by
    by_cases hz : DecimalDigits.carry I (H-5) = 0
    · exact hz
    · have hbit := iFifth.1
      have hother : DecimalDigits.carry I (H-5) = 1 :=
        (seventh_bit_cases (DecimalDigits.carry I (H-5)) hbit).resolve_left hz
      have hem := iFifth.2.2
      rw [hIQ 4 (Nat.lt_of_lt_of_le (by decide : 4 < 7) hH),q4,i4,ilo.1,hother] at hem
      change (4 : Nat) = 5 at hem
      exact False.elim ((by decide : (4 : Nat) ≠ 5) hem)
  have vReverse : DecimalDigits.carry V (L-5) = 1 := by
    by_cases hz : DecimalDigits.carry V (L-5) = 1
    · exact hz
    · have hbit := vFifth.1
      have hother : DecimalDigits.carry V (L-5) = 0 :=
        (seventh_bit_cases (DecimalDigits.carry V (L-5)) hbit).resolve_right hz
      have hem := vFifth.2.2
      rw [hVU 4 (Nat.lt_of_lt_of_le (by decide : 4 < 7) hL),u4,v4,vlo.1,hother] at hem
      change (9 : Nat) = 18 at hem
      exact False.elim ((by decide : (9 : Nat) ≠ 18) hem)
  have uReverse : DecimalDigits.carry U (L-5) = 1 := by
    by_cases hz : DecimalDigits.carry U (L-5) = 1
    · exact hz
    · have hbit := uFifth.1
      have hother : DecimalDigits.carry U (L-5) = 0 :=
        (seventh_bit_cases (DecimalDigits.carry U (L-5)) hbit).resolve_right hz
      have hem := uFifth.2.2
      rw [hUTfour,u4,ulo.1,hother] at hem
      change (9 : Nat) = 18 at hem
      exact False.elim ((by decide : (9 : Nat) ≠ 18) hem)
  have pSixth := coupled_growing_sixth_frame P N hP (Nat.le_trans (by decide : 6 ≤ 7) hN) hPg
  have kSixth := coupled_nongrowing_sixth_frame K H hK (Nat.le_trans (by decide : 6 ≤ 7) hH) hKng
  have jSixth := coupled_nongrowing_sixth_frame J H hJ (Nat.le_trans (by decide : 6 ≤ 7) hH) hJng
  have iSixth := coupled_nongrowing_sixth_frame I H hI (Nat.le_trans (by decide : 6 ≤ 7) hH) hIng
  have qSixth := coupled_growing_sixth_frame Q H hQ (Nat.le_trans (by decide : 6 ≤ 7) hH) hQg
  have wSixth := coupled_growing_sixth_frame W M hW (Nat.le_trans (by decide : 6 ≤ 7) hM) hWg
  have vSixth := coupled_nongrowing_sixth_frame V L hV (Nat.le_trans (by decide : 6 ≤ 7) hL) hVng
  have uSixth := coupled_nongrowing_sixth_frame U L hU (Nat.le_trans (by decide : 6 ≤ 7) hL) hUng
  have pCarry : SevenColumn.carry (P 5) (DecimalDigits.carry P (N-6)) = 1 := by
    rw [pSixth.2.1,pReverse]
  have pk : K 5 = lowDigit (P 5) 0 := by
    have hem := pSixth.2.2
    rw [hPK 5 (Nat.lt_of_lt_of_le (by decide : 5 < 7) hH),plo.2,p4,pReverse] at hem
    simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] using hem
  have kCarry : SevenColumn.carry (K 5) (DecimalDigits.carry K (H-6)) = 0 := by
    rw [kSixth.2.1,kReverse]
  have kj := kSixth.2.2
  rw [hKJ 5 (Nat.lt_of_lt_of_le (by decide : 5 < 7) hH),klo.2] at kj
  have jCarry : SevenColumn.carry (J 5) (DecimalDigits.carry J (H-6)) = 1 := by
    rw [jSixth.2.1,jReverse]
  have ji := jSixth.2.2
  rw [hJI 5 (Nat.lt_of_lt_of_le (by decide : 5 < 7) hH),jlo.2] at ji
  have iCarry : SevenColumn.carry (I 5) (DecimalDigits.carry I (H-6)) = 0 := by
    rw [iSixth.2.1,iReverse]
  have iq := iSixth.2.2
  rw [hIQ 5 (Nat.lt_of_lt_of_le (by decide : 5 < 7) hH),ilo.2] at iq
  have qw := qSixth.2.2
  rw [hQW 5 (Nat.lt_of_lt_of_le (by decide : 5 < 7) hM),qlo.2,q4,← qSixth.2.1] at qw
  have wv := wSixth.2.2
  rw [hWV 5 (Nat.lt_of_lt_of_le (by decide : 5 < 7) hL),wlo.2,w4,← wSixth.2.1] at wv
  have vCarry : SevenColumn.carry (V 5) (DecimalDigits.carry V (L-6)) = 1 := by
    rw [vSixth.2.1,vReverse]
  have vu := vSixth.2.2
  rw [hVU 5 (Nat.lt_of_lt_of_le (by decide : 5 < 7) hL),vlo.2] at vu
  have uCarry : SevenColumn.carry (U 5) (DecimalDigits.carry U (L-6)) = 1 := by
    rw [uSixth.2.1,uReverse]
  have _retained_pCarry := pCarry
  have _retained_kCarry := kCarry
  have _retained_jCarry := jCarry
  have _retained_iCarry := iCarry
  have hK5 : K 5 = 5 := by
    simpa only [hP15,SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using pk
  have hJ5raw : J 5 = 11+DecimalDigits.carry K (H-6) := by
    have hbit := kSixth.1
    rw [hK5] at kj
    simp only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] at kj
    exact seventh_j_sixth_value (J 5) (DecimalDigits.carry K (H-6)) hbit kj
  have hI5raw : I 5 = (J 5+1)%10+
      (J 5+DecimalDigits.carry J (H-6))%10 := by
    simpa only [SevenColumn.lowDigit] using ji
  have hQ5raw : Q 5 = (I 5+1)%10+
      (I 5+DecimalDigits.carry I (H-6))%10 := by
    simpa only [SevenColumn.lowDigit] using iq
  have hQ5bound := hQ.2.2.1 5 (Nat.lt_of_lt_of_le (by decide : 5 < 7) hH)
  have hW5bound := hW.2.2.1 5 (Nat.lt_of_lt_of_le (by decide : 5 < 7) hM)
  have hW5raw : W 5 = Q 5%10+4+
      (Q 5+DecimalDigits.carry Q (H-6))/10 := by
    have hbit := qSixth.1
    simp only [SevenColumn.lowDigit,SevenColumn.carry,Nat.add_zero] at qw
    exact seventh_unwrapped_growing (Q 5) (DecimalDigits.carry Q (H-6)) 4 (W 5)
      hQ5bound hbit (by decide) qw
  have hV5raw : V 5 = W 5%10+6+
      (W 5+DecimalDigits.carry W (M-6))/10 := by
    have hbit := wSixth.1
    simp only [SevenColumn.lowDigit,SevenColumn.carry,Nat.add_zero] at wv
    exact seventh_unwrapped_growing (W 5) (DecimalDigits.carry W (M-6)) 6 (V 5)
      hW5bound hbit (by decide) wv
  have hU5raw : U 5 = V 5%10+
      (V 5+DecimalDigits.carry V (L-6))%10 := by
    simpa only [SevenColumn.lowDigit,Nat.add_zero] using vu
  have hPlo6 : DecimalDigits.carry P 6 = 1 := by
    change (P 5+DecimalDigits.carry P 5)/10 = 1
    rw [hP15,plo.2]
  have hKlo6 : DecimalDigits.carry K 6 = 0 := by
    change (K 5+DecimalDigits.carry K 5)/10 = 0
    rw [hK5,klo.2]
  have hForwardCarries := seventh_sixth_forward_carries (J 5) (I 5)
    (DecimalDigits.carry K (H-6)) (DecimalDigits.carry J (H-6))
    kSixth.1 jSixth.1 hJ5raw hI5raw
  have hJlo6 : DecimalDigits.carry J 6 = 1 := by
    change (J 5+DecimalDigits.carry J 5)/10 = 1
    rw [jlo.2]
    exact hForwardCarries.1
  have hIlo6 : DecimalDigits.carry I 6 = 0 := by
    change (I 5+DecimalDigits.carry I 5)/10 = 0
    rw [ilo.2]
    exact hForwardCarries.2
  have hQlo6 : DecimalDigits.carry Q 6 = Q 5/10 := by
    change (Q 5+DecimalDigits.carry Q 5)/10 = Q 5/10
    rw [qlo.2,Nat.add_zero]
  have hWlo6 : DecimalDigits.carry W 6 = W 5/10 := by
    change (W 5+DecimalDigits.carry W 5)/10 = W 5/10
    rw [wlo.2,Nat.add_zero]
  have hVlo6 : DecimalDigits.carry V 6 = V 5/10 := by
    change (V 5+DecimalDigits.carry V 5)/10 = V 5/10
    rw [vlo.2,Nat.add_zero]
  have pSeventh := coupled_growing_seventh_frame P N hP hN hPg
  have kSeventh := coupled_nongrowing_seventh_frame K H hK hH hKng
  have jSeventh := coupled_nongrowing_seventh_frame J H hJ hH hJng
  have iSeventh := coupled_nongrowing_seventh_frame I H hI hH hIng
  have qSeventh := coupled_growing_seventh_frame Q H hQ hH hQg
  have wSeventh := coupled_growing_seventh_frame W M hW hM hWg
  have vSeventh := coupled_nongrowing_seventh_frame V L hV hL hVng
  have uSeventh := coupled_nongrowing_seventh_frame U L hU hL hUng
  have pk7 := pSeventh.2.2
  rw [hPK 6 (Nat.lt_of_lt_of_le (by decide : 6 < 7) hH),hPlo6,hP15] at pk7
  have kj7 := kSeventh.2.2
  rw [hKJ 6 (Nat.lt_of_lt_of_le (by decide : 6 < 7) hH),hKlo6] at kj7
  have ji7 := jSeventh.2.2
  rw [hJI 6 (Nat.lt_of_lt_of_le (by decide : 6 < 7) hH),hJlo6] at ji7
  have iq7 := iSeventh.2.2
  rw [hIQ 6 (Nat.lt_of_lt_of_le (by decide : 6 < 7) hH),hIlo6] at iq7
  have qw7 := qSeventh.2.2
  rw [hQW 6 (Nat.lt_of_lt_of_le (by decide : 6 < 7) hM),hQlo6] at qw7
  have wv7 := wSeventh.2.2
  rw [hWV 6 (Nat.lt_of_lt_of_le (by decide : 6 < 7) hL),hWlo6] at wv7
  have vu7 := vSeventh.2.2
  rw [hVU 6 (Nat.lt_of_lt_of_le (by decide : 6 < 7) hL),hVlo6] at vu7
  have hK6 : K 6 = 15 := by
    rw [hP18,hPReverseSix] at pk7
    simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using pk7
  have hKReverseSix : DecimalDigits.carry K (H-6) = 1 := by
    have hbit := kSeventh.1
    have ht := kSeventh.2.1
    rw [hK6] at ht
    simp only [SevenColumn.carry] at ht
    exact ht.symm.trans (eighth_carry_fifteen (DecimalDigits.carry K (H-7)) hbit)
  have hJ5 : J 5 = 12 := by
    rw [hKReverseSix] at hJ5raw
    simpa only [Nat.reduceAdd] using hJ5raw
  have hJ6 : J 6 = 10+DecimalDigits.carry K (H-7) := by
    have hbit := kSeventh.1
    rw [hK6] at kj7
    simp only [SevenColumn.lowDigit,Nat.add_zero,Nat.reduceMod] at kj7
    exact eighth_emit_fifteen (J 6) (DecimalDigits.carry K (H-7)) hbit kj7
  have hJReverseSix : DecimalDigits.carry J (H-6) = 1 := by
    have hkbit := kSeventh.1
    have hjbit := jSeventh.1
    have ht := jSeventh.2.1
    rw [hJ6] at ht
    simp only [SevenColumn.carry] at ht
    exact ht.symm.trans (eighth_carry_ten_bits (DecimalDigits.carry K (H-7))
      (DecimalDigits.carry J (H-7)) hkbit hjbit)
  have hI5 : I 5 = 6 := by
    rw [hJ5,hJReverseSix] at hI5raw
    simpa only [Nat.reduceAdd,Nat.reduceMod] using hI5raw
  have hI6 : I 6 = 1+2*DecimalDigits.carry K (H-7)+
      DecimalDigits.carry J (H-7) := by
    have hkbit := kSeventh.1
    have hjbit := jSeventh.1
    rw [hJ6] at ji7
    simp only [SevenColumn.lowDigit] at ji7
    exact eighth_emit_ten_bits (I 6) (DecimalDigits.carry K (H-7))
      (DecimalDigits.carry J (H-7)) hkbit hjbit ji7
  have hIReverseSix : DecimalDigits.carry I (H-6) = 0 := by
    have hkbit := kSeventh.1
    have hjbit := jSeventh.1
    have hibit := iSeventh.1
    have ht := iSeventh.2.1
    rw [hI6] at ht
    simp only [SevenColumn.carry] at ht
    exact ht.symm.trans (eighth_carry_small_bits (DecimalDigits.carry K (H-7))
      (DecimalDigits.carry J (H-7)) (DecimalDigits.carry I (H-7))
      hkbit hjbit hibit)
  have hQ5 : Q 5 = 13 := by
    rw [hI5,hIReverseSix] at hQ5raw
    simpa only [Nat.reduceAdd,Nat.reduceMod] using hQ5raw
  have hW5 : W 5 = 8 := by
    have hbit := qSixth.1
    rw [hQ5] at hW5raw
    simp only [Nat.reduceMod,Nat.reduceAdd] at hW5raw
    exact eighth_w_fifth (W 5) (DecimalDigits.carry Q (H-6)) hbit hW5raw
  have hV5 : V 5 = 14 := by
    have hbit := wSixth.1
    rw [hW5] at hV5raw
    simp only [Nat.reduceMod,Nat.reduceAdd] at hV5raw
    exact eighth_v_fifth (V 5) (DecimalDigits.carry W (M-6)) hbit hV5raw
  have hU5eq : U 5 = 8+DecimalDigits.carry V (L-6) := by
    have hbit := vSixth.1
    rw [hV5] at hU5raw
    simp only [Nat.reduceMod] at hU5raw
    exact eighth_u_fifth (U 5) (DecimalDigits.carry V (L-6)) hbit hU5raw
  have hTerminal :
      DecimalDigits.carry V (L-6) = 1 ∧ U 5 = 9 ∧
      DecimalDigits.carry U (L-6) = 1 := by
    have hvbit := vSixth.1
    have hubit := uSixth.1
    have ht := uCarry
    simp only [SevenColumn.carry] at ht
    exact eighth_terminal_fifth (U 5) (DecimalDigits.carry V (L-6))
      (DecimalDigits.carry U (L-6)) hvbit hubit hU5eq ht
  have hQ6 : Q 6 = 2*I 6+DecimalDigits.carry I (H-7) := by
    have hkbit := kSeventh.1
    have hjbit := jSeventh.1
    have hibit := iSeventh.1
    simp only [SevenColumn.lowDigit,Nat.add_zero] at iq7
    exact eighth_q_seventh (I 6) (Q 6) (DecimalDigits.carry K (H-7))
      (DecimalDigits.carry J (H-7)) (DecimalDigits.carry I (H-7))
      hkbit hjbit hibit hI6 iq7
  have hW6 : W 6 = (Q 6+1)%10+3+DecimalDigits.carry Q (H-6) := by
    have hbit := qSixth.1
    rw [hQ5] at qw7
    simp only [SevenColumn.lowDigit,Nat.reduceDiv] at qw7
    exact eighth_w_seventh (Q 6) (W 6) (DecimalDigits.carry Q (H-6)) hbit qw7
  have hV6 : V 6 = W 6%10+8+DecimalDigits.carry W (M-6) := by
    have hbit := wSixth.1
    rw [hW5] at wv7
    simp only [SevenColumn.lowDigit,Nat.reduceDiv,Nat.add_zero] at wv7
    exact eighth_v_seventh (W 6) (V 6) (DecimalDigits.carry W (M-6)) hbit wv7
  have hU6 : U 6 = (V 6+1)%10+
      (V 6+DecimalDigits.carry V (L-7))%10 := by
    rw [hV5] at vu7
    simpa only [SevenColumn.lowDigit,Nat.reduceDiv] using vu7
  have hZero : DecimalDigits.carry K (H-7) = 0 :=
    seventh_first_reverse_zero
      (I 6) (Q 6) (W 6) (V 6) (U 6)
      (DecimalDigits.carry K (H-7)) (DecimalDigits.carry J (H-7))
      (DecimalDigits.carry I (H-7))
      (DecimalDigits.carry Q (H-6)) (DecimalDigits.carry W (M-6))
      (DecimalDigits.carry Q (H-7)) (DecimalDigits.carry W (M-7))
      (DecimalDigits.carry V (L-7)) (DecimalDigits.carry U (L-7))
      kSeventh.1 jSeventh.1 iSeventh.1 qSeventh.1 wSeventh.1
      vSeventh.1 uSeventh.1 hI6 hQ6
      (by simpa only [SevenColumn.carry] using qSeventh.2.1) hW6
      (by simpa only [SevenColumn.carry] using wSeventh.2.1) hV6
      (by simpa only [SevenColumn.carry,hTerminal.1] using vSeventh.2.1)
      hU6
      (by simpa only [SevenColumn.carry,hTerminal.2.2] using uSeventh.2.1)
  exact ⟨hP18,hPlo6,hZero⟩

theorem source_nine_eighth_same_maps
    (B A P K J I Q W V U : Nat → Nat) (BN AN N H M L p q w : Nat)
    (hB : Admissible BN B) (hA : Admissible AN A)
    (hP : Admissible N P) (hK : Admissible H K)
    (hJ : Admissible H J) (hI : Admissible H I)
    (hQ : Admissible H Q) (hW : Admissible M W)
    (hV : Admissible L V) (hU : Admissible L U)
    (hBN : 8 ≤ BN) (hAN : 8 ≤ AN)
    (hN : 8 ≤ N) (hH : 8 ≤ H) (hM : 8 ≤ M) (hL : 8 ≤ L)
    (hp : p<2) (hq : q<2) (hw : w<2)
    (hBg : DecimalDigits.carry B BN=1)
    (hAg : DecimalDigits.carry A AN=1)
    (hPg : DecimalDigits.carry P N=1)
    (hKng : DecimalDigits.carry K H=0)
    (hJng : DecimalDigits.carry J H=0)
    (hIng : DecimalDigits.carry I H=0)
    (hQg : DecimalDigits.carry Q H=1)
    (hWg : DecimalDigits.carry W M=1)
    (hVng : DecimalDigits.carry V L=0)
    (hUng : DecimalDigits.carry U L=0)
    (hB5 : B 5=0) (hB6 : B 6=9+9*w)
    (hBlo6 : DecimalDigits.carry B 6=0)
    (hA5 : A 5=8) (hA6 : A 6=9)
    (hAlo6 : DecimalDigits.carry A 6=0)
    (hPp : wordPrefix P 5=[10,1+9*p,7+9*q,7,9])
    (hKp : wordPrefix K 5=[1,2,8,14,17])
    (hJp : wordPrefix J 5=[2,4,17,9,15])
    (hIp : wordPrefix I 5=[4,9,15,0,12])
    (hQp : wordPrefix Q 5=[9,9,10,2,4])
    (hWp : wordPrefix W 5=[10,9,0,3,6])
    (hVp : wordPrefix V 5=[1,0,10,3,9])
    (hUp : wordPrefix U 5=[2,1,0,8,9])
    (hBA : ∀ i, i<AN → nextColumns B BN i=A i)
    (hAP : ∀ i, i<N → nextColumns A AN i=P i)
    (hPK : ∀ i, i<H → nextColumns P N i=K i)
    (hKJ : ∀ i, i<H → nextColumns K H i=J i)
    (hJI : ∀ i, i<H → nextColumns J H i=I i)
    (hIQ : ∀ i, i<H → nextColumns I H i=Q i)
    (hQW : ∀ i, i<M → nextColumns Q H i=W i)
    (hWV : ∀ i, i<L → nextColumns W M i=V i)
    (hVU : ∀ i, i<L → nextColumns V L i=U i)
    (hUTfour : nextColumns U L 4=9) (hP15 : P 5=15) :
    DecimalDigits.carry K (H-7)=0 ∧
    ((P 7=0 ∧ DecimalDigits.carry P (N-7)=0 ∧ K 7=9) ∨
     (P 7=9 ∧ K 7=8+DecimalDigits.carry P (N-7))) ∧
    DecimalDigits.carry B (BN-7)<2 ∧
    DecimalDigits.carry B (BN-7)≤w ∧
    DecimalDigits.carry B 8=DecimalDigits.carry B (BN-7) ∧
    ((A 7=10 ∧ DecimalDigits.carry A 8=1 ∧ P 7=0 ∧
        B 7=1+9*DecimalDigits.carry B (BN-7)) ∨
     (A 7=9 ∧ DecimalDigits.carry A 8=0 ∧ P 7=9 ∧
        B 7=9*DecimalDigits.carry B (BN-7))) := by
  obtain ⟨hP18,hPlo6,hKReverseSeven⟩ := same_chain_first_reverse_zero
    P K J I Q W V U N H M L p q hP hK hJ hI hQ hW hV hU
    (Nat.le_trans (by decide : 7 ≤ 8) hN)
    (Nat.le_trans (by decide : 7 ≤ 8) hH)
    (Nat.le_trans (by decide : 7 ≤ 8) hM)
    (Nat.le_trans (by decide : 7 ≤ 8) hL) hp hq
    hPg hKng hJng hIng hQg hWg hVng hUng
    hPp hKp hJp hIp hQp hWp hVp hUp hPK hKJ hJI hIQ hQW hWV hVU
    hUTfour hP15
  have aSeventh := coupled_growing_seventh_frame A AN hA (Nat.le_trans (by decide : 7 ≤ 8) hAN) hAg
  have aEighth := coupled_growing_eighth_frame A AN hA hAN hAg
  have pSeventh := coupled_growing_seventh_frame P N hP (Nat.le_trans (by decide : 7 ≤ 8) hN) hPg
  have pEighth := coupled_growing_eighth_frame P N hP hN hPg
  have kEighth := coupled_nongrowing_eighth_frame K H hK hH hKng
  have hAReverseSix : DecimalDigits.carry A (AN-6)=1 := by
    have hbit := DecimalDigits.carry_bounded A AN hA.2.2.1 (AN-6) (Nat.sub_le AN 6)
    have hem := aSeventh.2.2
    rw [hAP 6 (Nat.lt_of_lt_of_le (by decide : 6 < 8) hN),hP18,hA6,hA5,hAlo6] at hem
    simp only [SevenColumn.lowDigit,Nat.add_zero,Nat.reduceMod] at hem
    exact eighth_a_reverse_six (DecimalDigits.carry A (AN-6)) hbit hem
  have hAReverseSeven : DecimalDigits.carry A (AN-7)=1 := by
    have hbit := aSeventh.1
    have ht := aSeventh.2.1
    rw [hA6,hAReverseSix] at ht
    simp only [SevenColumn.carry] at ht
    exact seventh_nine_reverse_one (DecimalDigits.carry A (AN-7)) hbit ht
  have hAlo7 : DecimalDigits.carry A 7=0 := by
    change (A 6+DecimalDigits.carry A 6)/10=0
    rw [hA6,hAlo6]
  have hAP7 : P 7=lowDigit (A 7) 0 := by
    have hem := aEighth.2.2
    rw [hAP 7 (Nat.lt_of_lt_of_le (by decide : 7 < 8) hN),hAlo7,hA6,hAReverseSeven] at hem
    simpa only [SevenColumn.lowDigit,Nat.add_zero,
      Nat.reduceAdd,Nat.reduceMod] using hem
  have hP7nine : P 7≤9 := by
    rw [hAP7]
    simp only [SevenColumn.lowDigit,Nat.add_zero]
    exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 10))
  have hPlo7 : DecimalDigits.carry P 7=1 := by
    change (P 6+DecimalDigits.carry P 6)/10=1
    rw [hP18,hPlo6]
  have hPK7 : K 7=(P 7+1)%10+
      (18+DecimalDigits.carry P (N-7))%10 := by
    have hem := pEighth.2.2
    rw [hPK 7 (Nat.lt_of_lt_of_le (by decide : 7 < 8) hH),hPlo7,hP18] at hem
    simpa only [SevenColumn.lowDigit] using hem
  have hKr : (K 7+DecimalDigits.carry K (H-8))/10=0 := by
    simpa only [SevenColumn.carry,hKReverseSeven] using kEighth.2.1
  have hPcases := p_eighth_cases
    (P 7) (K 7) (DecimalDigits.carry P (N-7))
    (DecimalDigits.carry K (H-8)) hP7nine pSeventh.1 hKr hPK7
  have hP09 : P 7=0 ∨ P 7=9 := by
    rcases hPcases with hzero | hnine
    · exact Or.inl hzero.1
    · exact Or.inr hnine.1
  have bSeventh := coupled_growing_seventh_frame B BN hB (Nat.le_trans (by decide : 7 ≤ 8) hBN) hBg
  have bEighth := coupled_growing_eighth_frame B BN hB hBN hBg
  have hBReverseSix : DecimalDigits.carry B (BN-6)=w := by
    have hbit := DecimalDigits.carry_bounded B BN hB.2.2.1 (BN-6) (Nat.sub_le BN 6)
    have hem := bSeventh.2.2
    rw [hBA 6 (Nat.lt_of_lt_of_le (by decide : 6 < 8) hAN),hA6,hB5,hB6,hBlo6] at hem
    simp only [SevenColumn.lowDigit,Nat.add_zero,Nat.zero_add] at hem
    exact eighth_b_reverse_six w (DecimalDigits.carry B (BN-6)) hw hbit hem
  have hBlo7 : DecimalDigits.carry B 7=w := by
    change (B 6+DecimalDigits.carry B 6)/10=w
    rw [hB6,hBlo6]
    simpa only [Nat.add_zero] using eighth_b_lower_seven w hw
  have hBA7 : A 7=lowDigit (B 7) w+
      lowDigit (9+9*w) (DecimalDigits.carry B (BN-7)) := by
    have hem := bEighth.2.2
    rw [hBA 7 (Nat.lt_of_lt_of_le (by decide : 7 < 8) hAN),hBlo7,hB6] at hem
    exact hem
  have hAr : SevenColumn.carry (A 7) (DecimalDigits.carry A (AN-8))=1 := by
    simpa only [hAReverseSeven] using aEighth.2.1
  have hBcases := b_eighth_cases
    w (B 7) (DecimalDigits.carry B (BN-7))
    (DecimalDigits.carry B (BN-8)) (A 7)
    (DecimalDigits.carry A (AN-8)) (P 7)
    hw bSeventh.1 bEighth.1 aEighth.1
    (Nat.lt_succ_of_le (hB.2.2.1 7 (Nat.lt_of_lt_of_le (by decide : 7 < 8) hBN)))
    (Nat.lt_succ_of_le (hA.2.2.1 7 (Nat.lt_of_lt_of_le (by decide : 7 < 8) hAN)))
    (by simpa only [hB6,hBReverseSix] using bSeventh.2.1)
    bEighth.2.1 hBA7 hAr hAP7 hP09
  have hBlo8 : DecimalDigits.carry B 8=
      DecimalDigits.carry B (BN-7) := by
    change (B 7+DecimalDigits.carry B 7)/10=
      DecimalDigits.carry B (BN-7)
    rw [hBlo7]
    exact hBcases.2.1
  refine ⟨hKReverseSeven,hPcases,bSeventh.1,hBcases.1,hBlo8,?_⟩
  rcases hBcases.2.2 with ⟨hA10,hP0,hB1⟩ | ⟨hA9,hP9,hB0⟩
  · left
    refine ⟨hA10,?_,hP0,hB1⟩
    change (A 7+DecimalDigits.carry A 7)/10=1
    rw [hA10,hAlo7]
  · right
    refine ⟨hA9,?_,hP9,hB0⟩
    change (A 7+DecimalDigits.carry A 7)/10=0
    rw [hA9,hAlo7]

#print axioms source_nine_eighth_same_maps

end Actual196SourceNineE8EighthCoupling
