import P196.Foundations.LychrelDigitSums
import P196.Agent104P620Witness.PrefixInverse
import P196.Direct196Nongrowth.GrowingZeroLowNineTail
import P196.Actual196C2BOneInnerNineSeventhScalar

/-!
A SAME-word coupling for the inner-sixth-nine return. Every admissible word,
width, incoming mode and complete map is retained in the input frame.
The three private folded-column utilities are exact attributed copies from
the accepted SixthCoupling source925d39a7, with zero independent credit.
The accepted689 whole-word theorem is used only at the SAME parent index6.
This is a supplied-frame core; the original FirstHit attachment is separate.
-/
namespace Actual196C2BOneInnerNineSeventhCoupling

open DecimalDigits FoldedDecimal NormalizationBridge
open Actual196C2BOneInnerNineSeventhScalar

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

private theorem nongrowing_emission (q : Nat → Nat) (K i : Nat)
    (ha : Admissible K q) (hi : i < K)
    (hn : DecimalDigits.carry q K = 0) :
    nextColumns q K i =
      SevenColumn.lowDigit (q i) (DecimalDigits.carry q i) +
      SevenColumn.lowDigit (q i) (DecimalDigits.carry q (K-(i+1))) := by
  have he := folded_emission_no_overflow q K i hi ha.2.2.2.1 hn
  rw [show K-1-i=K-(i+1) by omega] at he
  exact he

structure SameHNineReturnFrame
    (T K L M s k : Nat)
    (R H U Q P F A E D S : Nat → Nat) : Prop where
  width_R : 9≤T
  width_RH : T+1=K
  width_HU : K+1=L
  width_FA : L+1=M
  r_admissible : Admissible T R
  h_admissible : Admissible K H
  u_admissible : Admissible L U
  q_admissible : Admissible L Q
  p_admissible : Admissible L P
  f_admissible : Admissible L F
  a_admissible : Admissible M A
  e_admissible : Admissible M E
  d_admissible : Admissible M D
  s_admissible : Admissible M S
  grow_R : DecimalDigits.carry R T=1
  grow_H : DecimalDigits.carry H K=1
  nongrow_U : DecimalDigits.carry U L=0
  nongrow_Q : DecimalDigits.carry Q L=0
  nongrow_P : DecimalDigits.carry P L=0
  grow_F : DecimalDigits.carry F L=1
  nongrow_A : DecimalDigits.carry A M=0
  nongrow_E : DecimalDigits.carry E M=0
  nongrow_D : DecimalDigits.carry D M=0
  map_RH : ∀ i, i<K → nextColumns R T i=H i
  map_HU : ∀ i, i<L → nextColumns H K i=U i
  map_UQ : ∀ i, i<L → nextColumns U L i=Q i
  map_QP : ∀ i, i<L → nextColumns Q L i=P i
  map_PF : ∀ i, i<L → nextColumns P L i=F i
  map_FA : ∀ i, i<M → nextColumns F L i=A i
  map_AE : ∀ i, i<M → nextColumns A M i=E i
  map_ED : ∀ i, i<M → nextColumns E M i=D i
  map_DS : ∀ i, i<M → nextColumns D M i=S i
  source_bit : s<2
  return_bit : k<2
  r_four : R 4=4+9*s
  r_low_five : DecimalDigits.carry R 5=s
  h_four : H 4=9
  h_five : H 5=9
  h_low_five : DecimalDigits.carry H 5=0
  h_reverse_six : DecimalDigits.carry H (K-6)=1
  u_five : U 5=9
  u_low_five : DecimalDigits.carry U 5=1
  u_reverse_five : DecimalDigits.carry U (L-5)=0
  u_reverse_six : DecimalDigits.carry U (L-6)=0
  q_five : Q 5=9
  q_low_five : DecimalDigits.carry Q 5=1
  q_reverse_five : DecimalDigits.carry Q (L-5)=1
  q_reverse_six : DecimalDigits.carry Q (L-6)=1
  p_five : P 5=0
  p_low_five : DecimalDigits.carry P 5=1
  p_reverse_five : DecimalDigits.carry P (L-5)=0
  p_reverse_six : DecimalDigits.carry P (L-6)=k
  f_four : F 4=4
  f_five : F 5=1+k
  f_low_five : DecimalDigits.carry F 5=0
  a_low_five : DecimalDigits.carry A 5=0
  a_reverse_five : DecimalDigits.carry A (M-5)=0
  e_low_five : DecimalDigits.carry E 5=1
  e_reverse_five : DecimalDigits.carry E (M-5)=1
  d_low_five : DecimalDigits.carry D 5=1
  d_reverse_five : DecimalDigits.carry D (M-5)=0
  sixth_output_cases :
    S 5=7 ∨ S 5=8 ∨ S 5=9 ∨ S 5=16 ∨ S 5=17 ∨ S 5=18

structure HNineSeventhEighthRestriction
    (T K L M s k : Nat)
    (R H U Q P F A E D S : Nat → Nat) : Prop where
  previous : SameHNineReturnFrame T K L M s k R H U Q P F A E D S
  parent_sixth : R 5=5
  parent_seventh : R 6=9
  parent_reverse_five : DecimalDigits.carry R (T-5)=0
  parent_reverse_six : DecimalDigits.carry R (T-6)=1
  parent_reverse_seven : DecimalDigits.carry R (T-7)=1
  parent_lower_seven : DecimalDigits.carry R 7=0
  inner_seventh : H 6=15
  inner_lower_seven : DecimalDigits.carry H 7=1
  inner_reverse_seven : DecimalDigits.carry H (K-7)=0
  inner_eighth_cases : H 7=0 ∨ H 7=1 ∨ H 7=2 ∨ H 7=3 ∨ H 7=9
  parent_eighth_cases : R 7=9 ∨ R 7=10 ∨ R 7=11 ∨ R 7=12 ∨ R 7=13
  first_seventh : U 6=5
  first_reverse_seven : DecimalDigits.carry U (L-7)=0
  second_seventh : Q 6=11
  second_reverse_seven : DecimalDigits.carry Q (L-7)=1
  third_seventh : P 6=4
  old_return_port : k=0
  return_sixth : F 5=1
  return_seventh : F 6=8+DecimalDigits.carry P (L-7)
  outer_sixth : A 5=5
  outer_reverse_six : DecimalDigits.carry A (M-6)=1
  outer_seventh :
    A 6=9+DecimalDigits.carry P (L-7)+
      DecimalDigits.carry P (L-7)*DecimalDigits.carry F (L-7)
  outer_lower_seven :
    DecimalDigits.carry A 7=DecimalDigits.carry P (L-7)
  outer_seventh_boundary :
    DecimalDigits.carry P (L-7)=0 →
      DecimalDigits.carry A (M-7)=1

theorem hnine_return_seventh_eighth_restriction
    (T K L M s k : Nat)
    (R H U Q P F A E D S : Nat → Nat)
    (h : SameHNineReturnFrame T K L M s k R H U Q P F A E D S) :
    HNineSeventhEighthRestriction T K L M s k R H U Q P F A E D S := by
  have hT := h.width_R
  have hK : 10≤K := by have hw:=h.width_RH; omega
  have hL : 11≤L := by have hw:=h.width_HU; omega
  have hM : 12≤M := by have hw:=h.width_FA; omega
  have r5bit := DecimalDigits.carry_bounded R T h.r_admissible.2.2.1 (T-5) (by omega)
  have r6bit := DecimalDigits.carry_bounded R T h.r_admissible.2.2.1 (T-6) (by omega)
  have r7bit := DecimalDigits.carry_bounded R T h.r_admissible.2.2.1 (T-7) (by omega)
  have r8bit := DecimalDigits.carry_bounded R T h.r_admissible.2.2.1 (T-8) (by omega)
  have h7bit := DecimalDigits.carry_bounded H K h.h_admissible.2.2.1 (K-7) (by omega)
  have u7bit := DecimalDigits.carry_bounded U L h.u_admissible.2.2.1 (L-7) (by omega)
  have u8bit := DecimalDigits.carry_bounded U L h.u_admissible.2.2.1 (L-8) (by omega)
  have q7bit := DecimalDigits.carry_bounded Q L h.q_admissible.2.2.1 (L-7) (by omega)
  have p7bit := DecimalDigits.carry_bounded P L h.p_admissible.2.2.1 (L-7) (by omega)
  have f6bit := DecimalDigits.carry_bounded F L h.f_admissible.2.2.1 (L-6) (by omega)
  have f7bit := DecimalDigits.carry_bounded F L h.f_admissible.2.2.1 (L-7) (by omega)
  have a6bit := DecimalDigits.carry_bounded A M h.a_admissible.2.2.1 (M-6) (by omega)
  have a7bit := DecimalDigits.carry_bounded A M h.a_admissible.2.2.1 (M-7) (by omega)
  have e6bit := DecimalDigits.carry_bounded E M h.e_admissible.2.2.1 (M-6) (by omega)
  have d6bit := DecimalDigits.carry_bounded D M h.d_admissible.2.2.1 (M-6) (by omega)

  have rb5 := reverse_frame R T 5 h.r_admissible (by omega)
  have rb6 := reverse_frame R T 6 h.r_admissible (by omega)
  have re5 := growing_emission R T 5 h.r_admissible (by omega) (by decide) h.grow_R
  rw [h.map_RH 5 (by omega)] at re5
  change H 5=SevenColumn.lowDigit (R 5) (DecimalDigits.carry R 5)+
    SevenColumn.lowDigit (R 4) (DecimalDigits.carry R (T-5)) at re5
  rw [h.h_five,h.r_low_five,h.r_four] at re5
  have rl6 : DecimalDigits.carry R 6=(R 5+s)/10 := by
    change (R 5+DecimalDigits.carry R 5)/10=(R 5+s)/10
    rw [h.r_low_five]
  have re6 := growing_emission R T 6 h.r_admissible (by omega) (by decide) h.grow_R
  rw [h.map_RH 6 (by omega)] at re6
  change H 6=SevenColumn.lowDigit (R 6) (DecimalDigits.carry R 6)+
    SevenColumn.lowDigit (R 5) (DecimalDigits.carry R (T-6)) at re6
  rw [rl6] at re6
  have parent := nine_sixth_parent_seventh_bound
    (R 5) (R 6) s (DecimalDigits.carry R (T-5))
    (DecimalDigits.carry R (T-6)) (DecimalDigits.carry R (T-7)) (H 6)
    (h.r_admissible.2.2.1 5 (by omega))
    (h.r_admissible.2.2.1 6 (by omega))
    h.source_bit (by omega) (by omega) (by omega)
    (by simpa only [SevenColumn.carry] using rb5)
    (by simpa only [SevenColumn.lowDigit] using re5)
    (by simpa only [SevenColumn.carry] using rb6)
    (by simpa only [SevenColumn.lowDigit] using re6)

  have ofr := reverse_frame F L 5 h.f_admissible (by omega)
  have oar := reverse_frame A M 5 h.a_admissible (by omega)
  rw [h.a_reverse_five] at oar
  have oer := reverse_frame E M 5 h.e_admissible (by omega)
  rw [h.e_reverse_five] at oer
  have odr := reverse_frame D M 5 h.d_admissible (by omega)
  rw [h.d_reverse_five] at odr
  have ox := growing_emission F L 5 h.f_admissible (by omega) (by decide) h.grow_F
  rw [h.map_FA 5 (by omega)] at ox
  change A 5=SevenColumn.lowDigit (F 5) (DecimalDigits.carry F 5)+
    SevenColumn.lowDigit (F 4) (DecimalDigits.carry F (L-5)) at ox
  rw [h.f_low_five,h.f_four] at ox
  have oy := nongrowing_emission A M 5 h.a_admissible (by omega) h.nongrow_A
  rw [h.map_AE 5 (by omega),h.a_low_five] at oy
  have oz := nongrowing_emission E M 5 h.e_admissible (by omega) h.nongrow_E
  rw [h.map_ED 5 (by omega),h.e_low_five] at oz
  have ov := nongrowing_emission D M 5 h.d_admissible (by omega) h.nongrow_D
  rw [h.map_DS 5 (by omega),h.d_low_five] at ov
  have aBack6 : DecimalDigits.carry A (M-6)=1 :=
    outer_small_sixth_next_reverse_one
      (F 5) (A 5) (E 5) (D 5) (S 5)
      (DecimalDigits.carry F (L-6)) (DecimalDigits.carry F (L-5))
      (DecimalDigits.carry A (M-6)) (DecimalDigits.carry E (M-6))
      (DecimalDigits.carry D (M-6))
      (by rw [h.f_five]; have hk:=h.return_bit; omega)
      (by omega) (by omega) (by omega) (by omega)
      (by simpa only [SevenColumn.carry] using ofr)
      (by simpa only [SevenColumn.lowDigit,Nat.add_zero] using ox)
      (by simpa only [SevenColumn.carry] using oar)
      (by simpa only [SevenColumn.lowDigit,Nat.add_zero] using oy)
      (by simpa only [SevenColumn.carry] using oer)
      (by simpa only [SevenColumn.lowDigit] using oz)
      (by simpa only [SevenColumn.carry] using odr)
      (by simpa only [SevenColumn.lowDigit] using ov)
      h.sixth_output_cases

  have hl6 : DecimalDigits.carry H 6=0 := by
    change (H 5+DecimalDigits.carry H 5)/10=0
    rw [h.h_five,h.h_low_five] <;> decide
  have ul6 : DecimalDigits.carry U 6=1 := by
    change (U 5+DecimalDigits.carry U 5)/10=1
    rw [h.u_five,h.u_low_five] <;> decide
  have ql6 : DecimalDigits.carry Q 6=1 := by
    change (Q 5+DecimalDigits.carry Q 5)/10=1
    rw [h.q_five,h.q_low_five] <;> decide
  have pl6 : DecimalDigits.carry P 6=0 := by
    change (P 5+DecimalDigits.carry P 5)/10=0
    rw [h.p_five,h.p_low_five] <;> decide
  have fl6 : DecimalDigits.carry F 6=0 := by
    change (F 5+DecimalDigits.carry F 5)/10=0
    rw [h.f_five,h.f_low_five]
    have hk:=h.return_bit
    omega
  have hb6 := reverse_frame H K 6 h.h_admissible (by omega)
  rw [h.h_reverse_six] at hb6
  have h6lo : 9≤H 6 := by
    change (H 6+DecimalDigits.carry H (K-7))/10=1 at hb6
    omega
  have uy := growing_emission H K 6 h.h_admissible (by omega) (by decide) h.grow_H
  rw [h.map_HU 6 (by omega)] at uy
  change U 6=SevenColumn.lowDigit (H 6) (DecimalDigits.carry H 6)+
    SevenColumn.lowDigit (H 5) (DecimalDigits.carry H (K-6)) at uy
  rw [hl6,h.h_five,h.h_reverse_six] at uy
  have ub := reverse_frame U L 6 h.u_admissible (by omega)
  rw [h.u_reverse_six] at ub
  have qz := nongrowing_emission U L 6 h.u_admissible (by omega) h.nongrow_U
  rw [h.map_UQ 6 (by omega),ul6] at qz
  have qb := reverse_frame Q L 6 h.q_admissible (by omega)
  rw [h.q_reverse_six] at qb
  have pp := nongrowing_emission Q L 6 h.q_admissible (by omega) h.nongrow_Q
  rw [h.map_QP 6 (by omega),ql6] at pp
  have pk := reverse_frame P L 6 h.p_admissible (by omega)
  rw [h.p_reverse_six] at pk
  have ff := nongrowing_emission P L 6 h.p_admissible (by omega) h.nongrow_P
  rw [h.map_PF 6 (by omega),pl6] at ff
  have fr := reverse_frame F L 6 h.f_admissible (by omega)
  have aa := growing_emission F L 6 h.f_admissible (by omega) (by decide) h.grow_F
  rw [h.map_FA 6 (by omega)] at aa
  change A 6=SevenColumn.lowDigit (F 6) (DecimalDigits.carry F 6)+
    SevenColumn.lowDigit (F 5) (DecimalDigits.carry F (L-6)) at aa
  rw [fl6,h.f_five] at aa
  have ab := reverse_frame A M 6 h.a_admissible (by omega)
  rw [aBack6] at ab
  have columns := nine_seventh_coupled_columns
    (H 6) (U 6) (Q 6) (P 6) k (F 6) (DecimalDigits.carry F (L-6)) (A 6)
    (DecimalDigits.carry U (L-7)) (DecimalDigits.carry Q (L-7))
    (DecimalDigits.carry P (L-7)) (DecimalDigits.carry F (L-7))
    (DecimalDigits.carry A (M-7))
    h6lo parent.2.1 (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simpa only [SevenColumn.lowDigit,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] using uy)
    (by simpa only [SevenColumn.carry] using ub)
    (by simpa only [SevenColumn.lowDigit] using qz)
    (by simpa only [SevenColumn.carry] using qb)
    (by simpa only [SevenColumn.lowDigit] using pp)
    (by simpa only [SevenColumn.carry] using pk.symm)
    (by simpa only [SevenColumn.lowDigit,Nat.add_zero] using ff)
    (by simpa only [SevenColumn.carry] using fr.symm)
    (by simpa only [SevenColumn.lowDigit,Nat.add_zero] using aa)
    (by simpa only [SevenColumn.carry] using ab)
  rcases columns with ⟨hH15,hU5,hUBack7,hQ11,hQBack7,hP4,hk0,
    hFseven,_hFBack6,hAseven,hAdiv,hAboundary⟩
  rcases parent.2.2 hH15 with ⟨hRBack5,hR5,hRBack6,hR6,hRBack7,hRlower⟩
  have rl7 : DecimalDigits.carry R 7=0 := by
    change (R 6+DecimalDigits.carry R 6)/10=0
    rw [rl6]
    exact hRlower
  have hl7 : DecimalDigits.carry H 7=1 := by
    change (H 6+DecimalDigits.carry H 6)/10=1
    rw [hH15,hl6] <;> decide
  have hBack7 : DecimalDigits.carry H (K-7)=0 :=
    P196.Direct196Nongrowth.GrowingZeroLowNineTail.growing_zero_low_nine_output_reverse_zero
      R H T K 6 h.r_admissible h.h_admissible h.width_RH.symm
      (by omega) h.grow_R h.map_RH hR6 rl7 hRBack7
  have re7 := growing_emission R T 7 h.r_admissible (by omega) (by decide) h.grow_R
  rw [h.map_RH 7 (by omega)] at re7
  change H 7=SevenColumn.lowDigit (R 7) (DecimalDigits.carry R 7)+
    SevenColumn.lowDigit (R 6) (DecimalDigits.carry R (T-7)) at re7
  rw [rl7,hR6,hRBack7] at re7
  have h7mod : H 7=R 7%10 := by
    simpa only [SevenColumn.lowDigit,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] using re7
  have h7bound : H 7≤9 := by
    have hm : R 7%10<10 := Nat.mod_lt _ (by decide)
    omega
  have ue7 := growing_emission H K 7 h.h_admissible (by omega) (by decide) h.grow_H
  rw [h.map_HU 7 (by omega)] at ue7
  change U 7=SevenColumn.lowDigit (H 7) (DecimalDigits.carry H 7)+
    SevenColumn.lowDigit (H 6) (DecimalDigits.carry H (K-7)) at ue7
  rw [hl7,hH15,hBack7] at ue7
  have ub7 := reverse_frame U L 7 h.u_admissible (by omega)
  rw [hUBack7] at ub7
  have eighth := nine_seventh_next_eighth_cases
    (H 7) (U 7) (DecimalDigits.carry U (L-8)) h7bound (by omega)
    (by simpa only [SevenColumn.lowDigit,Nat.add_zero,Nat.reduceMod] using ue7)
    (by simpa only [SevenColumn.carry] using ub7)
  have rb7 := reverse_frame R T 7 h.r_admissible (by omega)
  rw [hRBack7] at rb7
  have r7lo : 9≤R 7 := by
    change (R 7+DecimalDigits.carry R (T-8))/10=1 at rb7
    omega
  have r7hi := h.r_admissible.2.2.1 7 (by omega)
  have r7cases : R 7=9 ∨ R 7=10 ∨ R 7=11 ∨ R 7=12 ∨ R 7=13 := by
    have hc := eighth.1
    omega
  have f5one : F 5=1 := by
    rw [h.f_five,hk0] <;> rfl
  have fBack5 : DecimalDigits.carry F (L-5)=0 := by
    rw [f5one] at ofr
    change (1+DecimalDigits.carry F (L-6))/10=DecimalDigits.carry F (L-5) at ofr
    omega
  have a5five : A 5=5 := by
    rw [f5one,fBack5] at ox
    simpa only [SevenColumn.lowDigit,Nat.add_zero,Nat.reduceMod] using ox
  have al6 : DecimalDigits.carry A 6=0 := by
    change (A 5+DecimalDigits.carry A 5)/10=0
    rw [a5five,h.a_low_five] <;> decide
  have al7 : DecimalDigits.carry A 7=DecimalDigits.carry P (L-7) := by
    change (A 6+DecimalDigits.carry A 6)/10=DecimalDigits.carry P (L-7)
    simpa only [al6,Nat.add_zero] using hAdiv
  exact ⟨h,hR5,hR6,hRBack5,hRBack6,hRBack7,rl7,hH15,hl7,hBack7,
    eighth.1,r7cases,hU5,hUBack7,hQ11,hQBack7,hP4,hk0,f5one,
    hFseven,a5five,aBack6,hAseven,al7,hAboundary⟩

#print axioms hnine_return_seventh_eighth_restriction

end Actual196C2BOneInnerNineSeventhCoupling
