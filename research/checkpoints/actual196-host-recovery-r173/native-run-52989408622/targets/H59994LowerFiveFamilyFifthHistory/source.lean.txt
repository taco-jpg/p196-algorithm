import P196.Actual196TwoFourteenOuterOneZeroFiveFamilyActual

/-! SOURCE_ONLY_UNCOMPILED.
Fifth-coordinate refinement of the accepted CP162 SAME three-step actual
history. No inverse query, existing history reproof or accepted object replay.
The small current fifth10*p forces e=0 and fixes all three earlier fifths. -/
namespace P196.Actual196NongrowthAdjacency.H59994LowerFiveFamilyFifthHistory
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection OverflowCarryNormalization
open Actual196TwoFourteenOuterOneZero
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def SmallFifthHistory (t L p e : Nat) (d : Nat → Nat) : Prop :=
  FiveFamilyActualHistory t L p e d ∧
  wordPrefix (columnSum d L) 5=[5,1+5*p,18-10*p,4+5*e,10*p] ∧ e=0 ∧
  p < 2 ∧ e < 2 ∧ (p = 1 → e = 0) ∧
    wordPrefix (columnSum d L) 4 = [5,1+5*p,18-10*p,4+5*e] ∧ 5 ≤ L ∧
    ∃ f g h K J M a b c n,
      Canonical (orbit 196 (t-1)) f K ∧ K = L ∧
      nextWidth (columnSum f K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum f K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum f K) K = 0 ∧
      NoOverflow [5,1+5*p,18-10*p,4+5*e] (wordPrefix (columnSum f K) 4) 0 0 ∧
      wordPrefix (columnSum f K) 4 = [2,10+3*p,18-15*p,11+3*e+p] ∧
      NineSixteenContinuationPorts (columnSum f K) K 0 1 (1-p) 1 1 (1-p) 1 (1-e-p) ∧
      Canonical (orbit 196 (t-2)) g J ∧ J = K ∧
      nextWidth (columnSum g J) J = K ∧
      (∀ i, i < K → nextColumns (columnSum g J) J i = columnSum f K i) ∧
      DecimalDigits.carry (columnSum g J) J = 0 ∧
      NoOverflow [2,10+3*p,18-15*p,11+3*e+p] (wordPrefix (columnSum g J) 4) 0 0 ∧
      wordPrefix (columnSum g J) 4 = [1,5+p,9+2*p,5+2*e+10*p] ∧
      NineSixteenContinuationPorts (columnSum g J) J 0 0 p p 0 p p (1-e) ∧
      Canonical (orbit 196 (t-3)) h M ∧ M+1 = J ∧ 4 ≤ M ∧
      nextWidth (columnSum h M) M = J ∧
      (∀ i, i < J → nextColumns (columnSum h M) M i = columnSum g J i) ∧
      DecimalDigits.carry (columnSum h M) M = 1 ∧
      a < 2 ∧ b < 2 ∧ c < 2 ∧ n < 2 ∧
      (p = 1 → b ≤ c) ∧ (p = 0 → e = 0 → c = 1 → b = 1) ∧
      wordPrefix (columnSum h M) 4 = [10,4+p+9*a,5+p+9*b,2*e+9*p+9*c] ∧
      NineSixteenContinuationPorts (columnSum h M) M 1 a b c a b c n ∧
      wordPrefix (columnSum f K) 5=[2,10+3*p,18-15*p,11+p,9-5*p] ∧
      DecimalDigits.carry (columnSum f K) (K-5)=1 ∧
      wordPrefix (columnSum g J) 5=[1,5+p,9+2*p,5+10*p,9+2*p] ∧
      DecimalDigits.carry (columnSum g J) (J-5)=1 ∧
      wordPrefix (columnSum h M) 5=[10,4+p+9*a,5+p+9*b,9*p+9*c,9-7*p+9*n] ∧
      DecimalDigits.carry (columnSum h M) 5=n ∧
      M≠8 ∧ (9≤L → 10≤L) ∧ (L=10 → n=1-p)

private theorem first_fifth
    (q : Nat → Nat) (K p e : Nat) (ad : Admissible K q) (room : 5≤K)
    (pbit : p<2) (ebit : e<2) (relation : p=1 → e=0)
    (mode : DecimalDigits.carry q K=0)
    (low4 : DecimalDigits.carry q 4=1)
    (high4 : DecimalDigits.carry q (K-4)=1-e-p)
    (output4 : nextColumns q K 4=10*p) :
    e=0 ∧ q 4=9-5*p ∧ DecimalDigits.carry q (K-5)=1 := by
  have bound := ad.2.2.1 4 (by omega)
  have cut := DecimalDigits.carry_bounded q K ad.2.2.1 (K-5) (by omega)
  have reverse := (folded_carry_transition q K 4 (by omega) ad.2.2.2.1).2
  rw [show K-1-4=K-5 by omega,high4] at reverse
  have emission := folded_emission_no_overflow q K 4 (by omega) ad.2.2.2.1 mode
  rw [output4,low4,show K-1-4=K-5 by omega] at emission
  have pcs : p=0 ∨ p=1 := by omega
  rcases pcs with zero | one
  · have ecs : e=0 ∨ e=1 := by omega
    rcases ecs with ezero | eone
    · exact ⟨ezero,by omega,by omega⟩
    · omega
  · have ezero := relation one
    exact ⟨ezero,by omega,by omega⟩

private theorem second_fifth
    (q : Nat → Nat) (K p : Nat) (ad : Admissible K q) (room : 5≤K)
    (pbit : p<2) (mode : DecimalDigits.carry q K=0)
    (low4 : DecimalDigits.carry q 4=p)
    (high4 : DecimalDigits.carry q (K-4)=1)
    (output4 : nextColumns q K 4=9-5*p) :
    DecimalDigits.carry q (K-5)=1 ∧
    ((p=0 ∧ q 4=9) ∨ (p=0 ∧ q 4=14) ∨ (p=1 ∧ q 4=11)) := by
  have bound := ad.2.2.1 4 (by omega)
  have cut := DecimalDigits.carry_bounded q K ad.2.2.1 (K-5) (by omega)
  have reverse := (folded_carry_transition q K 4 (by omega) ad.2.2.2.1).2
  rw [show K-1-4=K-5 by omega,high4] at reverse
  have emission := folded_emission_no_overflow q K 4 (by omega) ad.2.2.2.1 mode
  rw [output4,low4,show K-1-4=K-5 by omega] at emission
  have pcs : p=0 ∨ p=1 := by omega
  rcases pcs with zero | one
  · have cutOne : DecimalDigits.carry q (K-5)=1 := by omega
    refine ⟨cutOne,?_⟩
    by_cases nine : q 4=9
    · exact Or.inl ⟨zero,nine⟩
    · exact Or.inr (Or.inl ⟨zero,by omega⟩)
  · exact ⟨by omega,Or.inr (Or.inr ⟨one,by omega⟩)⟩

private theorem third_fifth
    (q : Nat → Nat) (K p c n V : Nat)
    (ad : Admissible K q) (room : 5≤K)
    (pbit : p<2) (cbit : c<2) (nbit : n<2)
    (mode : DecimalDigits.carry q K=1)
    (q3 : q 3=9*p+9*c)
    (low4 : DecimalDigits.carry q 4=c)
    (high3 : DecimalDigits.carry q (K-3)=c)
    (high4 : DecimalDigits.carry q (K-4)=n)
    (output4 : nextColumns q K 4=V)
    (choices : (p=0 ∧ V=9) ∨ (p=0 ∧ V=14) ∨ (p=1 ∧ V=11)) :
    V=9+2*p ∧ q 4=9-7*p+9*n ∧ DecimalDigits.carry q 5=n := by
  have bound := ad.2.2.1 4 (by omega)
  have cut := DecimalDigits.carry_bounded q K ad.2.2.1 (K-5) (by omega)
  have r3 := (folded_carry_transition q K 3 (by omega) ad.2.2.2.1).2
  rw [show K-1-3=K-4 by omega,high3,high4,q3] at r3
  have r4 := (folded_carry_transition q K 4 (by omega) ad.2.2.2.1).2
  rw [show K-1-4=K-5 by omega,high4] at r4
  have delay := folded_delay_update q K 3 (by omega) ad.2.2.2.1
  rw [show K-1-3=K-4 by omega,q3,high4] at delay
  have emission := folded_emission_overflow q K 4 (by omega) mode
  rw [output4,low4,delay] at emission
  have cap : p=0 → (9*p+9*c+n)%10≤1 := by
    intro zero
    omega
  have value : V=9+2*p := by
    rcases choices with ⟨zero,nine⟩ | ⟨zero,fourteen⟩ | ⟨one,eleven⟩
    · omega
    · have small := cap zero
      have digitBound : (q 4+c)%10<10 := Nat.mod_lt _ (by decide)
      omega
    · omega
  have pcs : p=0 ∨ p=1 := by omega
  have ccs : c=0 ∨ c=1 := by omega
  have ncs : n=0 ∨ n=1 := by omega
  have fifth : q 4=9-7*p+9*n := by
    rcases pcs with hp | hp <;>
      rcases ccs with hc | hc <;>
      rcases ncs with hn | hn <;> omega
  have nextCarry : DecimalDigits.carry q 5=n := by
    change (q 4+DecimalDigits.carry q 4)/10=n
    rw [fifth,low4]
    rcases pcs with hp | hp <;>
      rcases ccs with hc | hc <;>
      rcases ncs with hn | hn <;> omega
  exact ⟨value,fifth,nextCarry⟩

theorem small_fifth_forget
    (t L p e : Nat) (d : Nat → Nat) (history : SmallFifthHistory t L p e d) :
    FiveFamilyActualHistory t L p e d := by
  exact history.1

#print axioms small_fifth_forget

theorem refine_supplied_small_fifth
    (t L p e : Nat) (d : Nat → Nat) (room : 6≤L)
    (word : wordPrefix (columnSum d L) 5=[5,1+5*p,18-10*p,4+5*e,10*p])
    (history : FiveFamilyActualHistory t L p e d) :
    SmallFifthHistory t L p e d := by
  have original := history
  obtain ⟨pbit,ebit,relation,currentWord,room5,f,g,h,K,J,M,a,b,c,n,
    canF,KL,widthF,mapF,modeF,inverseF,wordF,portsF,
    canG,JK,widthG,mapG,modeG,inverseG,wordG,portsG,
    canH,MJ,roomH,widthH,mapH,modeH,abit,bbit,cbit,nbit,bc,cb,wordH,portsH⟩ := history
  let qF := columnSum f K
  let qG := columnSum g J
  let qH := columnSum h M
  have adF : Admissible K qF := canonical_admissible _ _ _ canF
  have adG : Admissible J qG := canonical_admissible _ _ _ canG
  have adH : Admissible M qH := canonical_admissible _ _ _ canH
  have current4 := congrArg (fun xs : List Nat => xs.getD 4 0) word
  change columnSum d L 4=10*p at current4
  have first := first_fifth qF K p e adF (by omega) pbit ebit relation
    modeF portsF.2.2.2.1 portsF.2.2.2.2.2.2.2.1
    ((mapF 4 (by omega)).trans current4)
  have ezero : e=0 := first.1
  have highG4 := portsG.2.2.2.2.2.2.2.1
  change DecimalDigits.carry qG (J-4)=1-e at highG4
  simp only [ezero,Nat.sub_zero] at highG4
  have second := second_fifth qG J p adG (by omega) pbit modeG
    portsG.2.2.2.1 highG4 ((mapG 4 (by omega)).trans first.2.1)
  have q3H := congrArg (fun xs : List Nat => xs.getD 3 0) wordH
  change qH 3=2*e+9*p+9*c at q3H
  simp only [ezero,Nat.mul_zero,Nat.zero_add] at q3H
  have third := third_fifth qH M p c n (qG 4) adH (by omega)
    pbit cbit nbit modeH q3H portsH.2.2.2.1
    portsH.2.2.2.2.2.2.1 portsH.2.2.2.2.2.2.2.1
    (mapH 4 (by omega)) second.2
  have valueG : qG 4=9+2*p := third.1
  have fifthH : qH 4=9-7*p+9*n := third.2.1
  have fiveF := congrArg (fun xs : List Nat => xs++[qF 4]) wordF
  change wordPrefix qF 5=[2,10+3*p,18-15*p,11+3*e+p,qF 4] at fiveF
  rw [ezero,first.2.1] at fiveF
  simp only [Nat.mul_zero,Nat.add_zero] at fiveF
  have fiveG := congrArg (fun xs : List Nat => xs++[qG 4]) wordG
  change wordPrefix qG 5=[1,5+p,9+2*p,5+2*e+10*p,qG 4] at fiveG
  rw [ezero,valueG] at fiveG
  simp only [Nat.mul_zero,Nat.add_zero] at fiveG
  have fiveH := congrArg (fun xs : List Nat => xs++[qH 4]) wordH
  change wordPrefix qH 5=[10,4+p+9*a,5+p+9*b,2*e+9*p+9*c,qH 4] at fiveH
  rw [ezero,fifthH] at fiveH
  simp only [Nat.mul_zero,Nat.zero_add] at fiveH
  have notEight : M≠8 := by
    intro eight
    have mirror := adH.2.2.2.1 3 (by omega)
    rw [show M-1-3=4 by omega] at mirror
    have low4H := portsH.2.2.2.1
    have high4H := portsH.2.2.2.2.2.2.2.1
    rw [show M-4=4 by omega] at high4H
    have same : c=n := by omega
    have pcs : p=0 ∨ p=1 := by omega
    rcases pcs with hp | hp <;> omega
  have widthImprovement : 9≤L → 10≤L := by
    intro wide
    omega
  have centerTen : L=10 → n=1-p := by
    intro ten
    have center := adH.2.2.2.2 4 (by omega) (by omega)
    rw [fifthH] at center
    have pcs : p=0 ∨ p=1 := by omega
    have ncs : n=0 ∨ n=1 := by omega
    rcases pcs with hp | hp <;> rcases ncs with hn | hn <;> omega
  exact ⟨original,word,ezero,pbit,ebit,relation,currentWord,room5,
    f,g,h,K,J,M,a,b,c,n,canF,KL,widthF,mapF,modeF,inverseF,wordF,portsF,
    canG,JK,widthG,mapG,modeG,inverseG,wordG,portsG,
    canH,MJ,roomH,widthH,mapH,modeH,abit,bbit,cbit,nbit,bc,cb,wordH,portsH,
    fiveF,first.2.2,fiveG,second.1,fiveH,third.2.2,notEight,widthImprovement,centerTen⟩

#print axioms refine_supplied_small_fifth

theorem actual_five_family_small_fifth_history
    (t L p e : Nat) (d : Nat → Nat)
    (pbit : p<2) (ebit : e<2) (relation : p=1 → e=0) (room : 6≤L)
    (can : Canonical (orbit 196 t) d L)
    (word : wordPrefix (columnSum d L) 5=[5,1+5*p,18-10*p,4+5*e,10*p]) :
    SmallFifthHistory t L p e d := by
  have four := congrArg (fun xs : List Nat => xs.take 4) word
  change wordPrefix (columnSum d L) 4=[5,1+5*p,18-10*p,4+5*e] at four
  exact refine_supplied_small_fifth t L p e d room word
    (actual_five_family_history t L p e d pbit ebit relation (by omega) can four)

#print axioms actual_five_family_small_fifth_history
end P196.Actual196NongrowthAdjacency.H59994LowerFiveFamilyFifthHistory
