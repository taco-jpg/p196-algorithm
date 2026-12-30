import P196.Actual196SourceNineE8LaterEighthCoupling
import P196.Actual196SourceNineE8AcceptedNineTailApplication
import P196.Actual196SourceNineE8NinthZeroPort

/-!
SOURCE_ONLY_NATIVE_PENDING.
Compose the SAME later chain with the accepted whole-word zero-low-nine
result and the new ninth-port restriction. All original functions, maps,
modes and width-eight guards remain. The actual growing A -> P width
equation is supplied explicitly; width-nine bounds are then derived.
This is a conditional chain theorem, with no original first-hit entrance.
-/
namespace Actual196SourceNineE8SelectedNinthCoupling

open DecimalDigits FoldedDecimal NormalizationBridge SevenColumnProjection

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem growing_head
    (a b : Nat → Nat) (K L : Nat) (hK : 0<K) (hL : 0<L)
    (hg : DecimalDigits.carry a K=1)
    (hm : ∀ j, j<L → nextColumns a K j=b j) :
    b 0=a 0%10+1 := by
  have he := (hm 0 hL).symm.trans (folded_emission_overflow a K 0 hK hg)
  simpa only [DecimalDigits.carry,Nat.add_zero,Nat.sub_zero,
    extended,Nat.lt_irrefl,if_false,hg] using he

private theorem head_nine (a : Nat) (ha : a≤18)
    (h : 10=a%10+1) : a=9 := by omega

private theorem head_eighteen (a c : Nat) (ha : a≤18) (hc : c≤1)
    (h : 9=a%10+1) (hg : 1=(a+c)/10) : a=18 := by omega

private theorem eighteen_ne_selected (b : Nat) (hb : b<2) :
    (18 : Nat)≠1+9*b := by
  have hbCases : b=0 ∨ b=1 := by omega
  rcases hbCases with rfl | rfl <;> decide

private theorem width_nine_of_outer_difference
    (a : Nat → Nat) (K : Nat) (ha : Admissible K a)
    (hK : 8≤K) (hne : a 0≠a 7) : 9≤K := by
  by_cases h : 9≤K
  · exact h
  · have hk : K=8 := by omega
    have hs := ha.2.2.2.1 0 (by omega)
    have hi : K-1-0=7 := by omega
    rw [hi] at hs
    exact False.elim (hne hs)

theorem source_nine_selected_ninth_same_maps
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
    (hTRfour : nextColumns T L 4=9) (hP15 : P 5=15)
    (hwidth : AN+1=N) :
    P 7=0 ∧ DecimalDigits.carry P (N-7)=0 ∧
    A 7=10 ∧ DecimalDigits.carry A 8=1 ∧
    B 7=1+9*DecimalDigits.carry B (BN-7) ∧
    DecimalDigits.carry B (BN-7)<2 ∧
    DecimalDigits.carry B (BN-7)≤w ∧
    DecimalDigits.carry B 8=DecimalDigits.carry B (BN-7) ∧
    DecimalDigits.carry K (H-7)=0 ∧ K 7=9 ∧
    DecimalDigits.carry K (H-8)=0 ∧ J 7=9 ∧
    9≤BN ∧ 9≤AN ∧ 9≤N ∧ 9≤H ∧
    A 8≤11 ∧ P 8≤9 ∧ DecimalDigits.carry P (N-8)=0 ∧
    K 8=P 8 ∧ DecimalDigits.carry P 9=0 := by
  obtain ⟨hKr7,hK7,hKr8,hJ7,hPcases,hbeta,hbetaw,hBlo8,hAcases⟩ :=
    Actual196SourceNineE8LaterEighthCoupling.source_nine_later_eighth_same_maps
      B A P K J I Q W V U T BN AN N H M L p q w hB hA hP hK hJ hI hQ hW hV hU hT hBN hAN hN hH hM hL hp hq hw hBg hAg hPg hKng hJng hIng hQg hWg hVng hUng hTng hB5 hB6 hBlo6 hA5 hA6 hAlo6 hPp hKp hJp hIp hQp hWp hVp hUp hTp hBA hAP hPK hKJ hJI hIQ hQW hWV hVU hUT hTRfour hP15
  obtain ⟨hP7,hPr7,hA7,hAlo8,hB7⟩ :=
    Actual196SourceNineE8AcceptedNineTailApplication.source_nine_eighth_zero_from_correlated_cases
      B A P AN N (DecimalDigits.carry B (BN-7))
      hA hP hAN hwidth hAg hAP hA6 hAlo6 hPcases hAcases
  have hP0 : P 0=10 := by
    have he := congrArg (fun xs : List Nat => xs.getD 0 0) hPp
    exact he
  have hK0 : K 0=1 := by
    have he := congrArg (fun xs : List Nat => xs.getD 0 0) hKp
    exact he
  have hAhead := growing_head A P AN N (by omega) (by omega) hAg hAP
  rw [hP0] at hAhead
  have hA0 : A 0=9 := head_nine (A 0) (hA.2.2.1 0 (by omega)) hAhead
  have hBhead := growing_head B A BN AN (by omega) (by omega) hBg hBA
  rw [hA0] at hBhead
  have hBr := (folded_carry_transition B BN 0 (by omega) hB.2.2.2.1).2
  have hBrEq : 1=(B 0+DecimalDigits.carry B (BN-1))/10 := by
    simpa only [Nat.sub_zero,hBg] using hBr
  have hB0 : B 0=18 :=
    head_eighteen (B 0) (DecimalDigits.carry B (BN-1))
      (hB.2.2.1 0 (by omega))
      (carry_bounded B BN hB.2.2.1 (BN-1) (Nat.sub_le BN 1))
      hBhead hBrEq
  have hBN9 : 9≤BN := width_nine_of_outer_difference B BN hB hBN (by
    intro he
    exact eighteen_ne_selected (DecimalDigits.carry B (BN-7)) hbeta
      (hB0.symm.trans (he.trans hB7)))
  have hAN9 : 9≤AN := width_nine_of_outer_difference A AN hA hAN (by
    intro he
    exact (by decide : (9 : Nat)≠10) (hA0.symm.trans (he.trans hA7)))
  have hN9 : 9≤N := width_nine_of_outer_difference P N hP hN (by
    intro he
    exact (by decide : (10 : Nat)≠0) (hP0.symm.trans (he.trans hP7)))
  have hH9 : 9≤H := width_nine_of_outer_difference K H hK hH (by
    intro he
    exact (by decide : (1 : Nat)≠9) (hK0.symm.trans (he.trans hK7)))
  have hninth :=
    Actual196SourceNineE8NinthZeroPort.selected_ninth_zero_port
      B A P K BN AN N H (DecimalDigits.carry B (BN-7))
      hB hA hP hK hBN9 hAN9 hN9 hH9 hbeta hBg hAg hPg hBA hAP hPK
      hB7 hA7 hAlo8 hP7 hKr8
  exact ⟨hP7,hPr7,hA7,hAlo8,hB7,hbeta,hbetaw,hBlo8,hKr7,hK7,hKr8,hJ7,
    hBN9,hAN9,hN9,hH9,hninth⟩

#print axioms source_nine_selected_ninth_same_maps

end Actual196SourceNineE8SelectedNinthCoupling
