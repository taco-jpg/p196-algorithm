import OneEightLow111OneUpperEntry
import NineOneTwoFourFutureEntry

namespace P196.Research.OneEightLow111OneFourOddReturn
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.OneTenEightSeventeenFullPhase
open P196.Research.NineMatchedAncestorPorts
open P196.Research.ActualAncestorPhaseClosure
open P196.Research.OneEightLow111Corridor
open P196.Research.HeadTenTransientPositiveReturn
open P196.Research.HeadTenTransientReflectedCarries
open P196.Research.OneEightLow111OneUpperEntry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

def UpperHighTRQFrame (P U : Nat → Nat) (W L s : Nat) : Prop :=
  UpperMismatch P W s ∧ carry U (s+1)=1 ∧
  carry (nextColumns U L) (s+1)=0 ∧
  carry (nextColumns (nextColumns U L) L) (s+1)=0 ∧
  carry (nextColumns U L) (L-(s+1))=1 ∧
  carry (nextColumns (nextColumns U L) L) (L-(s+1))=1 ∧
  carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(s+1))=1

def UpperHighTRQFirstReturn (P U : Nat → Nat) (W L k : Nat) : Prop :=
  ∃ finish base, k≤finish ∧ finish+1<W ∧
    1≤base ∧ base≤9 ∧ (base=5 ∨ base=7 ∨ base=9) ∧
    Matched P W (finish+1) base ∧ U (finish+1)+1=base ∧
    (∀ s, k≤s → s≤finish → UpperHighTRQFrame P U W L s)

private theorem odd_endpoint_arithmetic (m a b c d : Nat)
    (hm : m≤8) (ha : a≤1) (hb : b≤1) (hc : c≤1) (hd : d≤1) :
    let t := 2*m+1+a
    let r := t%10+(t+b)%10
    let q := r%10+(r+c)%10
    (t+b)/10=1 → (r+c)/10=1 → (q+d)/10=1 →
      m=4 ∨ m=6 ∨ m=8 := by
  dsimp only
  intro highT highR highQ
  have possibilities : m=0 ∨ m=1 ∨ m=2 ∨ m=3 ∨ m=4 ∨
      m=5 ∨ m=6 ∨ m=7 ∨ m=8 := by omega
  rcases possibilities with h | h | h | h | h | h | h | h | h <;> omega

private theorem zero_reflected_four_future_impossible (q e g : Nat)
    (hq : q≤9) (he : e≤1) (hg : g≤1)
    (highB : (q+4+e)/10=1)
    (highC : ((q+4+1)%10+(q+4+e)%10+g)/10=1) : False := by
  omega

private theorem upper_high_trq_preserved
    (P U : Nat → Nat) (W L s : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hQ : Admissible L (nextColumns (nextColumns (nextColumns U L) L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ j, j<W+1 → nextColumns P W j=U j)
    (hP0 : P 0=10)
    (hcU : carry U L=0)
    (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (room : s+1<W) (frame : UpperHighTRQFrame P U W L s)
    (edge : HeadTenTransientStep P U W s) :
    UpperHighTRQFrame P U W L (s+1) := by
  obtain ⟨upper,uLow,tLow,rLow,tBack,rBack,qBack⟩ := frame
  have lowP := upper.2.1
  have highP := upper.2.2
  have advance : UpperMismatch P W (s+1) ∧ U (s+1)=9 := by
    rcases edge with a | a | a | a | a
    · have wrong := a.1.2.1
      omega
    · have wrong := a.1.2.1
      omega
    · have wrong := a.1.2
      omega
    · have wrong := a.1.2
      omega
    · exact ⟨a.2.1,a.2.2⟩
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  have inside : s+1<L := by omega
  have index : L-1-(s+1)=L-(s+2) := by omega
  have uBack : carry U (L-(s+2))=0 := by
    simpa only [Nat.add_assoc,Nat.reduceAdd] using
      same_head_ten_upper_reflected_zero
        P U W L (s+1) hP hU hLW hGrowP hPU hP0 room advance.1
  have tNine : T (s+1)=9 := by
    simpa only [T,index,advance.2,uLow,uBack,Nat.reduceAdd,Nat.reduceMod] using
      folded_emission_no_overflow U L (s+1) inside hU.2.2.2.1 hcU
  have nextTBack : carry T (L-(s+2))=1 := by
    have bit := carry_bounded T L hT.2.2.1 (L-(s+2)) (Nat.sub_le _ _)
    have step := (folded_carry_transition T L (s+1) inside hT.2.2.2.1).2
    rw [index,tNine,tBack] at step
    omega
  have rNine : R (s+1)=9 := by
    have step := folded_emission_no_overflow T L (s+1) inside hT.2.2.2.1 hcT
    change R (s+1)=(T (s+1)+carry T (s+1))%10+
      (T (s+1)+carry T (L-1-(s+1)))%10 at step
    simpa only [index,tNine,tLow,nextTBack,Nat.reduceAdd,Nat.reduceMod] using step
  have nextRBack : carry R (L-(s+2))=1 := by
    have bit := carry_bounded R L hR.2.2.1 (L-(s+2)) (Nat.sub_le _ _)
    have step := (folded_carry_transition R L (s+1) inside hR.2.2.2.1).2
    rw [index,rNine,rBack] at step
    omega
  have qNine : Q (s+1)=9 := by
    have step := folded_emission_no_overflow R L (s+1) inside hR.2.2.2.1 hcR
    change Q (s+1)=(R (s+1)+carry R (s+1))%10+
      (R (s+1)+carry R (L-1-(s+1)))%10 at step
    simpa only [index,rNine,rLow,nextRBack,Nat.reduceAdd,Nat.reduceMod] using step
  have nextQBack : carry Q (L-(s+2))=1 := by
    have bit := carry_bounded Q L hQ.2.2.1 (L-(s+2)) (Nat.sub_le _ _)
    have step := (folded_carry_transition Q L (s+1) inside hQ.2.2.2.1).2
    rw [index,qNine,qBack] at step
    omega
  have nextU := (folded_carry_transition U L (s+1) inside hU.2.2.2.1).1
  have nextT := (folded_carry_transition T L (s+1) inside hT.2.2.2.1).1
  have nextR := (folded_carry_transition R L (s+1) inside hR.2.2.2.1).1
  refine ⟨advance.1,?_,?_,?_,?_,?_,?_⟩
  · simpa only [Nat.add_assoc,Nat.reduceAdd,advance.2,uLow,Nat.reduceDiv] using nextU
  · simpa only [Nat.add_assoc,Nat.reduceAdd,tNine,tLow,Nat.reduceDiv] using nextT
  · simpa only [Nat.add_assoc,Nat.reduceAdd,rNine,rLow,Nat.reduceDiv] using nextR
  · simpa only [T,Nat.add_assoc,Nat.reduceAdd] using nextTBack
  · simpa only [R,T,Nat.add_assoc,Nat.reduceAdd] using nextRBack
  · simpa only [Q,R,T,Nat.add_assoc,Nat.reduceAdd] using nextQBack

theorem same_upper_high_trq_finite_odd_return
    (P U : Nat → Nat) (W L k : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hQ : Admissible L (nextColumns (nextColumns (nextColumns U L) L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ j, j<W+1 → nextColumns P W j=U j)
    (hP0 : P 0=10)
    (hcU : carry U L=0)
    (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (hk : k<W) (upper : UpperMismatch P W k)
    (hLowU : carry U (k+1)=1)
    (hLowT : carry (nextColumns U L) (k+1)=0)
    (hLowR : carry (nextColumns (nextColumns U L) L) (k+1)=0)
    (hBackT : carry (nextColumns U L) (L-(k+1))=1)
    (hBackR : carry (nextColumns (nextColumns U L) L) (L-(k+1))=1)
    (hBackQ : carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=1) :
    UpperHighTRQFirstReturn P U W L k := by
  obtain ⟨finish,after,finishRoom,positive,_states,steps⟩ :=
    same_head_ten_transient_finite_positive_exit
      P U W k hP hGrowP hPU hP0 hk (Or.inr (Or.inr upper))
  have propagation : ∀ n, k+n≤finish → UpperHighTRQFrame P U W L (k+n) := by
    intro n
    induction n with
    | zero =>
      intro _bound
      simpa only [Nat.add_zero] using
        (show UpperHighTRQFrame P U W L k from
          ⟨upper,hLowU,hLowT,hLowR,hBackT,hBackR,hBackQ⟩)
    | succ n ih =>
      intro bound
      have current := ih (by omega)
      have edge := steps (k+n) (by omega) (by omega)
      have next := upper_high_trq_preserved P U W L (k+n)
        hP hU hT hR hQ hLW hGrowP hPU hP0 hcU hcT hcR (by omega) current edge
      simpa only [Nat.succ_eq_add_one,Nat.add_assoc] using next
  have endpoint := propagation (finish-k) (by omega)
  have endpointIndex : k+(finish-k)=finish := by omega
  rw [endpointIndex] at endpoint
  obtain ⟨atUpper,uLow,tLow,rLow,tBack,rBack,qBack⟩ := endpoint
  obtain ⟨base,basePositive,baseBound,matched,exitRows⟩ := positive
  have emission : U (finish+1)+1=base := by
    have lowP := atUpper.2.1
    have highP := atUpper.2.2
    rcases exitRows with lower | zero | upperExit
    · have wrong := lower.1.2.1
      omega
    · have wrong := zero.1.2
      omega
    · exact upperExit.2
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let a := carry U (L-(finish+2))
  let b := carry T (L-(finish+2))
  let c := carry R (L-(finish+2))
  let d := carry Q (L-(finish+2))
  have aBit : a≤1 := carry_bounded U L hU.2.2.1 _ (Nat.sub_le _ _)
  have bBit : b≤1 := carry_bounded T L hT.2.2.1 _ (Nat.sub_le _ _)
  have cBit : c≤1 := carry_bounded R L hR.2.2.1 _ (Nat.sub_le _ _)
  have dBit : d≤1 := carry_bounded Q L hQ.2.2.1 _ (Nat.sub_le _ _)
  have mBound : U (finish+1)≤8 := by omega
  have inside : finish+1<L := by omega
  have index : L-1-(finish+1)=L-(finish+2) := by omega
  let t := 2*U (finish+1)+1+a
  let r := t%10+(t+b)%10
  let q := r%10+(r+c)%10
  have tValue : T (finish+1)=t := by
    have step := folded_emission_no_overflow U L (finish+1) inside hU.2.2.2.1 hcU
    rw [index,uLow] at step
    change T (finish+1)=(U (finish+1)+1)%10+(U (finish+1)+a)%10 at step
    dsimp only [t]
    omega
  have rValue : R (finish+1)=r := by
    have step := folded_emission_no_overflow T L (finish+1) inside hT.2.2.2.1 hcT
    change R (finish+1)=(T (finish+1)+carry T (finish+1))%10+
      (T (finish+1)+carry T (L-1-(finish+1)))%10 at step
    simpa only [index,tValue,tLow,Nat.add_zero,b,r] using step
  have qValue : Q (finish+1)=q := by
    have step := folded_emission_no_overflow R L (finish+1) inside hR.2.2.2.1 hcR
    change Q (finish+1)=(R (finish+1)+carry R (finish+1))%10+
      (R (finish+1)+carry R (L-1-(finish+1)))%10 at step
    simpa only [index,rValue,rLow,Nat.add_zero,c,q] using step
  have tHigh : (t+b)/10=1 := by
    have step := (folded_carry_transition T L (finish+1) inside hT.2.2.2.1).2
    simpa only [index,tBack,tValue,b] using step.symm
  have rHigh : (r+c)/10=1 := by
    have step := (folded_carry_transition R L (finish+1) inside hR.2.2.2.1).2
    simpa only [index,rBack,rValue,c] using step.symm
  have qHigh : (q+d)/10=1 := by
    have step := (folded_carry_transition Q L (finish+1) inside hQ.2.2.2.1).2
    simpa only [index,qBack,qValue,d] using step.symm
  have selected := odd_endpoint_arithmetic
    (U (finish+1)) a b c d mBound aBit bBit cBit dBit tHigh rHigh qHigh
  have oddBase : base=5 ∨ base=7 ∨ base=9 := by omega
  refine ⟨finish,base,after,finishRoom,basePositive,baseBound,oddBase,matched,emission,?_⟩
  intro s lower upperBound
  have atS := propagation (s-k) (by omega)
  have atIndex : k+(s-k)=s := by omega
  simpa only [atIndex] using atS

theorem same_low111_one_q_four_finite_odd_return
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hQ : Admissible L (nextColumns (nextColumns (nextColumns U L) L) L))
    (hB : Admissible (L+1)
      (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ j, j<W+1 → nextColumns P W j=U j)
    (hP0 : P 0=10)
    (hcU : carry U L=0)
    (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (hcQ : carry (nextColumns (nextColumns (nextColumns U L) L) L) L=1)
    (hcB : carry
      (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)=0)
    (hcC : carry
      (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (L+1)=0)
    (hsmall : ∀ j, j<L+1 →
      nextColumns
        (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (L+1) j≤9)
    (hFuture : FutureBoundary (nextColumns (nextColumns (nextColumns U L) L) L) L i)
    (hExit : OneEightLow111ExitPorts P U W L i)
    (hOne : U (i+1)=1)
    (hHigh : carry U (L-(i+2))=1) :
    nextColumns (nextColumns (nextColumns U L) L) L (i+2)=4 →
      UpperHighTRQFirstReturn P U W L (i+2) := by
  intro qFour
  let k := i+2
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let B := nextColumns Q L
  let C := nextColumns B (L+1)
  change Q k=4 at qFour
  have hC : Admissible (L+1) C := by
    simpa only [C,nextWidth,hcB,if_true] using
      NormalizationBridge.admissible_next B (L+1) hB
  have entry := same_one_upper_entry
    P U W L i hP hU hT hR hQ hB hLW hGrowP hPU hP0 hcU hcT hcR hcQ hcB hcC
    hsmall hFuture hExit hOne hHigh
  obtain ⟨upper,_ten,_highU,_tZero,_rValue,_qValue,correlated,uLow,tLow,rLow,_qLow⟩ :=
    entry
  have backTR : carry T (L-(k+1))=1 ∧ carry R (L-(k+1))=1 := by
    rcases correlated with ⟨_b0,_c0,q1⟩ | ⟨_b0,_c1,q2⟩ | ⟨b1,c1,_q4⟩
    · have one : Q k=1 := q1
      omega
    · have two : Q k=2 := q2
      omega
    · exact ⟨by simpa only [k,T,Nat.add_assoc,Nat.reduceAdd] using b1,
        by simpa only [k,R,T,Nat.add_assoc,Nat.reduceAdd] using c1⟩
  have hk : k<W := hExit.2.2.1.1
  have inside : k+1<L := by omega
  have index : L-1-(k+1)=L-(k+2) := by omega
  have qNine : Q (i+1)=9 := by
    have rows := hExit.2.2.1.2.1
    rcases rows with ⟨u0,_⟩ | ⟨_u1,a0,_⟩ |
      ⟨_u1,_a1,_b0,_c0,_t4,_r9,q9⟩ | ⟨u4,_⟩ | ⟨u9,_⟩
    · omega
    · omega
    · exact q9
    · omega
    · omega
  have support := P196.Research.NineZeroLowFutureTransition.future_nine_zero_next_low_support
    Q L i hQ hB (by dsimp only [k] at hk; omega) hcQ hcB hcC hsmall
    hFuture.1 hFuture.2.1 hFuture.2.2.1 hFuture.2.2.2
  obtain ⟨_priorQLow,_priorQBack,bLow,cLow,_priorCases⟩ :=
    support.2.2.2.2.2 qNine
  have fourAt : Q ((i+1)+1)=4 := by
    simpa only [k,Nat.add_assoc,Nat.reduceAdd] using qFour
  have future := P196.Research.NineOneTwoFourFutureEntry.same_nine_one_two_four_future_entry
    Q L (i+1) hQ hB (by dsimp only [k] at hk; omega) hcQ hcB hcC hsmall
    qNine support.1
    (by simpa only [Nat.add_assoc,Nat.reduceAdd] using bLow)
    (by simpa only [Nat.add_assoc,Nat.reduceAdd] using cLow)
    (Or.inr (Or.inr fourAt))
  obtain ⟨_low,_back,_bValue,_cValue,futureCases,nextQLow,nextBLow,_nextCLow⟩ :=
    future
  have incomingBC : carry B ((L+1)-(k+1))=1 ∧ carry C ((L+1)-(k+1))=1 := by
    rcases futureCases with ⟨q1,_value⟩ | ⟨q2,_zero,_value⟩ |
      ⟨_q4,bOne,cOne,_value⟩
    · omega
    · omega
    · exact ⟨by simpa only [B,k,Nat.add_assoc,Nat.reduceAdd] using bOne,
        by simpa only [C,B,k,Nat.add_assoc,Nat.reduceAdd] using cOne⟩
  have qLow : carry Q (k+1)=0 := by
    simpa only [k,Nat.add_assoc,Nat.reduceAdd] using nextQLow
  have bLowNext : carry B (k+1)=1 := by
    simpa only [B,k,Nat.add_assoc,Nat.reduceAdd] using nextBLow
  have backQ : carry Q (L-(k+1))=1 := by
    by_cases desired : carry Q (L-(k+1))=1
    · exact desired
    · have bit := carry_bounded Q L hQ.2.2.1 (L-(k+1)) (Nat.sub_le _ _)
      have zero : carry Q (L-(k+1))=0 := by omega
      have high := (folded_carry_transition Q L (k+1) inside hQ.2.2.2.1).2
      rw [index,zero] at high
      have qSmall : Q (k+1)≤9 := by omega
      have previousIndex : L-1-k=L-(k+1) := by omega
      have reflectedDigit : extended Q L (L-(k+1))=4 := by
        have step := folded_delay_update Q L k (by omega) hQ.2.2.2.1
        simpa only [previousIndex,qFour,zero,Nat.add_zero,Nat.reduceMod] using step
      have bValue : B (k+1)=Q (k+1)+4 := by
        have step := folded_emission_overflow Q L (k+1) inside hcQ
        change B (k+1)=(Q (k+1)+carry Q (k+1))%10+
          extended Q L (L-(k+1)) at step
        rw [qLow,reflectedDigit] at step
        omega
      let e := carry B ((L+1)-(k+2))
      let g := carry C ((L+1)-(k+2))
      have eBit : e≤1 := carry_bounded B (L+1) hB.2.2.1 _ (Nat.sub_le _ _)
      have gBit : g≤1 := carry_bounded C (L+1) hC.2.2.1 _ (Nat.sub_le _ _)
      have farIndex : (L+1)-1-(k+1)=(L+1)-(k+2) := by omega
      have bHigh : (Q (k+1)+4+e)/10=1 := by
        have step := (folded_carry_transition B (L+1) (k+1) (by omega) hB.2.2.2.1).2
        simpa only [farIndex,incomingBC.1,bValue,e] using step.symm
      have cValue : C (k+1)=(Q (k+1)+4+1)%10+(Q (k+1)+4+e)%10 := by
        have step := folded_emission_no_overflow B (L+1) (k+1) (by omega) hB.2.2.2.1 hcB
        change C (k+1)=(B (k+1)+carry B (k+1))%10+
          (B (k+1)+carry B ((L+1)-1-(k+1)))%10 at step
        simpa only [farIndex,bValue,bLowNext,e] using step
      have cHigh : ((Q (k+1)+4+1)%10+(Q (k+1)+4+e)%10+g)/10=1 := by
        have step := (folded_carry_transition C (L+1) (k+1) (by omega) hC.2.2.2.1).2
        simpa only [farIndex,incomingBC.2,cValue,g] using step.symm
      exact False.elim (zero_reflected_four_future_impossible
        (Q (k+1)) e g qSmall eBit gBit bHigh cHigh)
  exact same_upper_high_trq_finite_odd_return
    P U W L k hP hU hT hR hQ hLW hGrowP hPU hP0 hcU hcT hcR hk upper
    (by simpa only [k,Nat.add_assoc,Nat.reduceAdd] using uLow)
    (by simpa only [k,Nat.add_assoc,Nat.reduceAdd] using tLow)
    (by simpa only [k,Nat.add_assoc,Nat.reduceAdd] using rLow)
    backTR.1 backTR.2 backQ

#print axioms same_upper_high_trq_finite_odd_return
#print axioms same_low111_one_q_four_finite_odd_return
end P196.Research.OneEightLow111OneFourOddReturn
