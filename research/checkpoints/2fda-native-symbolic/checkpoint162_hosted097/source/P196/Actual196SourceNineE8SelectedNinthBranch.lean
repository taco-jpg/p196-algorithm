import P196.Actual196SourceNineE8SelectedNinthCoupling
import P196.Actual196SourceNineE8NinthNineContinuation

/-!
SOURCE_ONLY_NATIVE_PENDING.
The original SAME-map selected-ninth hypotheses remain verbatim. The endpoint
separates P8<=8 from P8=9 and records the forced next column in the latter.
It does not remove the lower branch or assert an original first-hit entrance.
-/
namespace Actual196SourceNineE8SelectedNinthBranch

open DecimalDigits FoldedDecimal NormalizationBridge SevenColumnProjection

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem source_nine_selected_ninth_branch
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
    P 8≤8 ∨
      (P 8=9 ∧ 10≤N ∧ 10≤H ∧
        DecimalDigits.carry P (N-9)=0 ∧
        DecimalDigits.carry K (H-9)=0 ∧
        P 9=0 ∧ K 9=9 ∧
        DecimalDigits.carry K (H-10)=0 ∧
        DecimalDigits.carry P 10=0) := by
  obtain ⟨_hP7,_hPr7,_hA7,_hAlo8,_hB7,_hbeta,_hbetaw,_hBlo8,
      _hKr7,_hK7,hKr8,_hJ7,_hBN9,_hAN9,hN9,hH9,_hA8,
      hP8,hPr8,hK8,hPlo9⟩ :=
    Actual196SourceNineE8SelectedNinthCoupling.source_nine_selected_ninth_same_maps
      B A P K J I Q W V U T BN AN N H M L p q w hB hA hP hK hJ hI hQ hW hV hU hT hBN hAN hN hH hM hL hp hq hw hBg hAg hPg hKng hJng hIng hQg hWg hVng hUng hTng hB5 hB6 hBlo6 hA5 hA6 hAlo6 hPp hKp hJp hIp hQp hWp hVp hUp hTp hBA hAP hPK hKJ hJI hIQ hQW hWV hVU hUT hTRfour hP15 hwidth
  by_cases hsmall : P 8≤8
  · exact Or.inl hsmall
  · have hnine : P 8=9 := by omega
    have hP0 : P 0=10 := congrArg (fun s : List Nat => s.getD 0 0) hPp
    have hK0 : K 0=1 := congrArg (fun s : List Nat => s.getD 0 0) hKp
    exact Or.inr ⟨hnine,
      Actual196SourceNineE8NinthNineContinuation.selected_ninth_nine_continuation
        P K N H hP hK hN9 hH9 hPg hPK hP0 hK0 hnine
        (hK8.trans hnine) hPlo9 hPr8 hKr8⟩

#print axioms source_nine_selected_ninth_branch

end Actual196SourceNineE8SelectedNinthBranch
