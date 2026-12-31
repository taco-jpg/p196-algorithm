import Lean
import P196.Actual196SourceNineE8LaterEighthCoupling
import P196.Actual196SourceNineE8ReversePairScalar

/-!
SOURCE_ONLY_NATIVE_PENDING.
Preserve the entire original eleven-word SAME-map entrance.
Reuse the exact accepted later-column helpers by their Lean4.19 private names,
instead of copying or recompiling their proofs. The macro only constructs an
identifier using Lean.mkPrivateNameCore; it supplies no theorem or axiom.
The new conclusion removes both equal reverse-port branches.
-/
namespace Actual196SourceNineE8ReversePairCoupling

open DecimalDigits FoldedDecimal SevenColumnProjection SevenColumn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "sourceNineAccepted%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196SourceNineE8LaterEighthCoupling
    (`Actual196SourceNineE8LaterEighthCoupling ++ n.getId)))

private theorem width_at_least (D i : Nat)
    (hD : 8 ≤ D) (hi : i ≤ 8) : i ≤ D :=
  Nat.le_trans hi hD

private theorem width_below (D i : Nat)
    (hD : 8 ≤ D) (hi : i < 8) : i < D :=
  Nat.lt_of_lt_of_le hi hD

private theorem reflected_eighth_indices (D : Nat) :
    D-1-6=D-7 ∧ D-1-7=D-8 := by
  constructor <;> omega

private theorem nine_lower_one_reverse_zero (r : Nat) (hr : r<2)
    (he : 9=SevenColumn.lowDigit 9 1+SevenColumn.lowDigit 9 r) : r=0 := by
  have hc : r=0 ∨ r=1 := by omega
  rcases hc with rfl | rfl
  · rfl
  · have hbad : (9 : Nat)=0 := by
      simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using he
    cases hbad

private theorem nine_carry_zero_reverse_zero (r : Nat) (hr : r<2)
    (he : SevenColumn.carry 9 r=0) : r=0 := by
  have hc : r=0 ∨ r=1 := by omega
  rcases hc with rfl | rfl
  · rfl
  · have hbad : (1 : Nat)=0 := by
      simpa only [SevenColumn.carry,Nat.reduceAdd,Nat.reduceDiv] using he
    cases hbad

private theorem growing_eighth_emission (q : Nat → Nat) (D : Nat)
    (ha : Admissible D q) (hD : 8 ≤ D)
    (hg : DecimalDigits.carry q D=1) :
    nextColumns q D 7=
      (q 7+(q 6+DecimalDigits.carry q 6)/10)%10+
      (q 6+DecimalDigits.carry q (D-7))%10 := by
  have he := folded_emission_overflow q D 7 (width_below D 7 hD (by decide)) hg
  have hd := folded_delay_update q D 6 (width_below D 6 hD (by decide))
    ha.2.2.2.1
  rw [(reflected_eighth_indices D).1] at hd
  rw [hd] at he
  exact he

private theorem reverse_eighth_transition (q : Nat → Nat) (D : Nat)
    (ha : Admissible D q) (hD : 8 ≤ D) :
    (q 7+DecimalDigits.carry q (D-8))/10=
      DecimalDigits.carry q (D-7) := by
  have hr := (folded_carry_transition q D 7
    (width_below D 7 hD (by decide)) ha.2.2.2.1).2.symm
  rw [(reflected_eighth_indices D).2] at hr
  exact hr

private theorem terminal_reverse_six_zero
    (U T : Nat → Nat) (L : Nat)
    (hU : Admissible L U) (hT : Admissible L T) (hL : 8 ≤ L)
    (hUng : DecimalDigits.carry U L=0)
    (hTng : DecimalDigits.carry T L=0)
    (hTp : wordPrefix T 5=[4,2,0,17,9])
    (hUT : ∀ i, i<L → nextColumns U L i=T i)
    (hTRfour : nextColumns T L 4=9)
    (hU5 : U 5=9) (hUlo5 : DecimalDigits.carry U 5=0)
    (hUReverseSix : DecimalDigits.carry U (L-6)=1) :
    DecimalDigits.carry T (L-6)=0 := by
  have hT4 : T 4=9 := congrArg (fun xs : List Nat => xs.getD 4 0) hTp
  have hTlo : DecimalDigits.carry T 4=1 ∧ DecimalDigits.carry T 5=1 := by
    simpa only [SevenColumn.carry,Nat.reduceAdd,Nat.reduceDiv] using
      (sourceNineAccepted% coupled_prefix_five_carries) T 4 2 0 17 9 hTp
  have tFifth := (sourceNineAccepted% coupled_nongrowing_fifth_frame)
    T L hT (width_at_least L 5 hL (by decide)) hTng
  have tSixth := (sourceNineAccepted% coupled_nongrowing_sixth_frame)
    T L hT (width_at_least L 6 hL (by decide)) hTng
  have uSixth := (sourceNineAccepted% coupled_nongrowing_sixth_frame)
    U L hU (width_at_least L 6 hL (by decide)) hUng
  have hTReverseFive : DecimalDigits.carry T (L-5)=0 := by
    have he := tFifth.2.2
    rw [hTRfour,hT4,hTlo.1] at he
    exact nine_lower_one_reverse_zero (DecimalDigits.carry T (L-5))
      tFifth.1 he
  have hT5 : T 5=9 := by
    have he := uSixth.2.2
    rw [hUT 5 (width_below L 5 hL (by decide)),hU5,hUlo5,hUReverseSix] at he
    simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using he
  have ht := tSixth.2.1
  rw [hT5,hTReverseFive] at ht
  exact nine_carry_zero_reverse_zero (DecimalDigits.carry T (L-6)) tSixth.1 ht

theorem source_nine_later_eighth_reverse_pair
    (B A P K J I Q W V U T : Nat → Nat) (BN AN N H M L p q w : Nat)
    (hB : Admissible BN B) (hA : Admissible AN A)
    (hP : Admissible N P) (hK : Admissible H K)
    (hJ : Admissible H J) (hI : Admissible H I)
    (hQ : Admissible H Q) (hW : Admissible M W)
    (hV : Admissible L V) (hU : Admissible L U) (hT : Admissible L T)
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
    (hTng : DecimalDigits.carry T L=0)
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
    (hTp : wordPrefix T 5=[4,2,0,17,9])
    (hBA : ∀ i, i<AN → nextColumns B BN i=A i)
    (hAP : ∀ i, i<N → nextColumns A AN i=P i)
    (hPK : ∀ i, i<H → nextColumns P N i=K i)
    (hKJ : ∀ i, i<H → nextColumns K H i=J i)
    (hJI : ∀ i, i<H → nextColumns J H i=I i)
    (hIQ : ∀ i, i<H → nextColumns I H i=Q i)
    (hQW : ∀ i, i<M → nextColumns Q H i=W i)
    (hWV : ∀ i, i<L → nextColumns W M i=V i)
    (hVU : ∀ i, i<L → nextColumns V L i=U i)
    (hUT : ∀ i, i<L → nextColumns U L i=T i)
    (hTRfour : nextColumns T L 4=9) (hP15 : P 5=15) :
    DecimalDigits.carry J (H-7)+DecimalDigits.carry I (H-7)=1 := by
  have hT4 : T 4=9 := congrArg (fun xs : List Nat => xs.getD 4 0) hTp
  have hUTfour : nextColumns U L 4=9 :=
    (hUT 4 (width_below L 4 hL (by decide))).trans hT4
  have hOld := Actual196SourceNineE8LaterEighthCoupling.source_nine_later_eighth_same_maps
    B A P K J I Q W V U T BN AN N H M L p q w
    hB hA hP hK hJ hI hQ hW hV hU hT hBN hAN hN hH hM hL hp hq hw
    hBg hAg hPg hKng hJng hIng hQg hWg hVng hUng hTng
    hB5 hB6 hBlo6 hA5 hA6 hAlo6 hPp hKp hJp hIp hQp hWp hVp hUp hTp
    hBA hAP hPK hKJ hJI hIQ hQW hWV hVU hUT hTRfour hP15
  have hJ7 : J 7=9 := hOld.2.2.2.1
  obtain ⟨_hP18,_hPlo6,_hKReverseSeven,_hK6,_hKlo6,hJ6,hJlo6,hI6,
      hQ6,hW6,hV6,hU6,hU5,hUlo5,hUReverseSix⟩ :=
    (sourceNineAccepted% same_chain_later_facts) P K J I Q W V U N H M L p q
      hP hK hJ hI hQ hW hV hU
      (width_at_least N 7 hN (by decide)) (width_at_least H 7 hH (by decide))
      (width_at_least M 7 hM (by decide)) (width_at_least L 7 hL (by decide))
      hp hq hPg hKng hJng hIng hQg hWg hVng hUng
      hPp hKp hJp hIp hQp hWp hVp hUp hPK hKJ hJI hIQ hQW hWV hVU
      hUTfour hP15
  have hJlo7 : DecimalDigits.carry J 7=1 := by
    change (J 6+DecimalDigits.carry J 6)/10=1
    rw [hJ6,hJlo6]
  have hUlo6 : DecimalDigits.carry U 6=0 := by
    change (U 5+DecimalDigits.carry U 5)/10=0
    rw [hU5,hUlo5]
  have hUlo7 : DecimalDigits.carry U 7=U 6/10 := by
    change (U 6+DecimalDigits.carry U 6)/10=U 6/10
    rw [hUlo6,Nat.add_zero]
  have hTReverseSix := terminal_reverse_six_zero U T L hU hT hL hUng hTng
    hTp hUT hTRfour hU5 hUlo5 hUReverseSix
  have qSeventh := (sourceNineAccepted% coupled_growing_seventh_frame)
    Q H hQ (width_at_least H 7 hH (by decide)) hQg
  have wSeventh := (sourceNineAccepted% coupled_growing_seventh_frame)
    W M hW (width_at_least M 7 hM (by decide)) hWg
  have vSeventh := (sourceNineAccepted% coupled_nongrowing_seventh_frame)
    V L hV (width_at_least L 7 hL (by decide)) hVng
  have uSeventh := (sourceNineAccepted% coupled_nongrowing_seventh_frame)
    U L hU (width_at_least L 7 hL (by decide)) hUng
  have tSeventh := (sourceNineAccepted% coupled_nongrowing_seventh_frame)
    T L hT (width_at_least L 7 hL (by decide)) hTng
  have jEighth := (sourceNineAccepted% coupled_nongrowing_eighth_frame) J H hJ hH hJng
  have iEighth := (sourceNineAccepted% coupled_nongrowing_eighth_frame) I H hI hH hIng
  have vEighth := (sourceNineAccepted% coupled_nongrowing_eighth_frame) V L hV hL hVng
  have uEighth := (sourceNineAccepted% coupled_nongrowing_eighth_frame) U L hU hL hUng
  have tEighth := (sourceNineAccepted% coupled_nongrowing_eighth_frame) T L hT hL hTng
  have hQreverse :
      (Q 6+DecimalDigits.carry Q (H-7))/10=DecimalDigits.carry Q (H-6) := by
    simpa only [SevenColumn.carry] using qSeventh.2.1
  have hWreverse :
      (W 6+DecimalDigits.carry W (M-7))/10=DecimalDigits.carry W (M-6) := by
    simpa only [SevenColumn.carry] using wSeventh.2.1
  have hT6 : T 6=U 6%10+(U 6+DecimalDigits.carry U (L-7))%10 := by
    have he := uSeventh.2.2
    rw [hUT 6 (width_below L 6 hL (by decide)),hUlo6] at he
    simpa only [SevenColumn.lowDigit,Nat.add_zero] using he
  have hI7 : I 7=(9+1)%10+(9+DecimalDigits.carry J (H-8))%10 := by
    have he := jEighth.2.2
    rw [hJI 7 (width_below H 7 hH (by decide)),hJ7,hJlo7] at he
    simpa only [SevenColumn.lowDigit] using he
  have hQ7 : Q 7=(I 7+(I 6+DecimalDigits.carry I 6)/10)%10+
      (I 7+DecimalDigits.carry I (H-8))%10 := by
    have he := iEighth.2.2
    rw [hIQ 7 (width_below H 7 hH (by decide))] at he
    exact he
  have hW7 : W 7=(Q 7+(Q 6+DecimalDigits.carry Q 6)/10)%10+
      (Q 6+DecimalDigits.carry Q (H-7))%10 :=
    (hQW 7 (width_below M 7 hM (by decide))).symm.trans
      (growing_eighth_emission Q H hQ hH hQg)
  have hV7 : V 7=(W 7+(W 6+DecimalDigits.carry W 6)/10)%10+
      (W 6+DecimalDigits.carry W (M-7))%10 :=
    (hWV 7 (width_below L 7 hL (by decide))).symm.trans
      (growing_eighth_emission W M hW hM hWg)
  have hU7 : U 7=(V 7+(V 6+DecimalDigits.carry V 6)/10)%10+
      (V 7+DecimalDigits.carry V (L-8))%10 := by
    have he := vEighth.2.2
    rw [hVU 7 (width_below L 7 hL (by decide))] at he
    exact he
  have hT7 : T 7=(U 7+U 6/10)%10+(U 7+DecimalDigits.carry U (L-8))%10 := by
    have he := uEighth.2.2
    rw [hUT 7 (width_below L 7 hL (by decide)),hUlo7] at he
    exact he
  have hQ8bit := carry_bounded Q H hQ.2.2.1 (H-8) (Nat.sub_le H 8)
  have hW8bit := carry_bounded W M hW.2.2.1 (M-8) (Nat.sub_le M 8)
  have hJ7bit := carry_bounded J H hJ.2.2.1 (H-7) (Nat.sub_le H 7)
  have hI7bit := carry_bounded I H hI.2.2.1 (H-7) (Nat.sub_le H 7)
  have hQr7 := reverse_eighth_transition Q H hQ hH
  have hWr7 := reverse_eighth_transition W M hW hM
  exact Actual196SourceNineE8ReversePairScalar.later_reverse_pair_sum_one
    (I 6) (Q 6) (W 6) (V 6) (U 6) (T 6)
    (I 7) (Q 7) (W 7) (V 7) (U 7) (T 7)
    (DecimalDigits.carry J (H-7)) (DecimalDigits.carry I (H-7))
    (DecimalDigits.carry Q (H-7)) (DecimalDigits.carry W (M-7))
    (DecimalDigits.carry V (L-7)) (DecimalDigits.carry U (L-7))
    (DecimalDigits.carry T (L-7))
    (DecimalDigits.carry J (H-8)) (DecimalDigits.carry I (H-8))
    (DecimalDigits.carry Q (H-8)) (DecimalDigits.carry W (M-8))
    (DecimalDigits.carry V (L-8)) (DecimalDigits.carry U (L-8))
    (DecimalDigits.carry T (L-8))
    (DecimalDigits.carry I 6) (DecimalDigits.carry Q 6)
    (DecimalDigits.carry W 6) (DecimalDigits.carry V 6)
    (Nat.lt_succ_of_le hJ7bit) (Nat.lt_succ_of_le hI7bit)
    qSeventh.1 wSeventh.1 vSeventh.1 uSeventh.1 tSeventh.1
    jEighth.1 iEighth.1 (Nat.lt_succ_of_le hQ8bit) (Nat.lt_succ_of_le hW8bit)
    vEighth.1 uEighth.1 tEighth.1
    (carry_bounded I H hI.2.2.1 6 (width_at_least H 6 hH (by decide)))
    (carry_bounded Q H hQ.2.2.1 6 (width_at_least H 6 hH (by decide)))
    (carry_bounded W M hW.2.2.1 6 (width_at_least M 6 hM (by decide)))
    (carry_bounded V L hV.2.2.1 6 (width_at_least L 6 hL (by decide)))
    hI6 hQ6 (by rw [hQreverse]; exact hW6) (by rw [hWreverse]; exact hV6)
    hU6 hT6
    (by simpa only [SevenColumn.carry,hUReverseSix] using uSeventh.2.1)
    (by simpa only [SevenColumn.carry,hTReverseSix] using tSeventh.2.1)
    (by simpa only [SevenColumn.carry,hJ7] using jEighth.2.1)
    hI7 (by simpa only [SevenColumn.carry] using iEighth.2.1)
    hQ7 hQr7 hW7 hWr7 hV7
    (by simpa only [SevenColumn.carry] using vEighth.2.1)
    hU7 (by simpa only [SevenColumn.carry] using uEighth.2.1)
    hT7 (by simpa only [SevenColumn.carry] using tEighth.2.1)

#print axioms source_nine_later_eighth_reverse_pair

end Actual196SourceNineE8ReversePairCoupling
