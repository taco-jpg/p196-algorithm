import OneEightLow111LowerReturn

namespace P196.Research.HeadTenTransientPositiveReturn
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.OneTenEightSeventeenNinePhase
open P196.Research.OneTenEightSeventeenFullPhase
open P196.Research.NineMatchedAncestorPorts
open P196.Research.ActualAncestorPhaseClosure
open P196.Research.EightSeventeenExitPorts
open P196.Research.EightSeventeenFourteenMatchedReturn
open P196.Research.OneEightLow111Corridor
open P196.Research.OneEightLow111LowerReturn
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

private theorem room_after_nonhead (P : Nat → Nat) (W j : Nat)
    (hP : Admissible W P) (hj : j<W) (hhead : P 0=10) (hne : P j≠10) :
    j+1<W := by
  by_cases room : j+1<W
  · exact room
  · have terminal : W=j+1 := by omega
    have reflection := hP.2.2.2.1 j hj
    have index : W-1-j=0 := by omega
    rw [index,hhead] at reflection
    exact False.elim (hne reflection)

def HeadTenTransient (P : Nat → Nat) (W i : Nat) : Prop :=
  LowerMismatch P W i ∨ Matched P W i 0 ∨ UpperMismatch P W i

def HeadTenTransientStep (P U : Nat → Nat) (W i : Nat) : Prop :=
  (LowerMismatch P W i ∧ LowerMismatch P W (i+1) ∧ U (i+1)=9) ∨
  (LowerMismatch P W i ∧ Matched P W (i+1) 0 ∧ U (i+1)=10) ∨
  (Matched P W i 0 ∧ Matched P W (i+1) 0 ∧ U (i+1)=0) ∨
  (Matched P W i 0 ∧ UpperMismatch P W (i+1) ∧ U (i+1)=10) ∨
  (UpperMismatch P W i ∧ UpperMismatch P W (i+1) ∧ U (i+1)=9)

def HeadTenPositiveExit (P U : Nat → Nat) (W i : Nat) : Prop :=
  ∃ base, 1≤base ∧ base≤9 ∧ Matched P W (i+1) base ∧
    ((LowerMismatch P W i ∧ base≤8 ∧ U (i+1)=base+10) ∨
     (Matched P W i 0 ∧ U (i+1)=base) ∨
     (UpperMismatch P W i ∧ U (i+1)+1=base))

def HeadTenPositiveFirstExit (P U : Nat → Nat) (W k : Nat) : Prop :=
  ∃ finishIndex, k≤finishIndex ∧ finishIndex+1<W ∧ HeadTenPositiveExit P U W finishIndex ∧
    (∀ s, k≤s → s≤finishIndex → HeadTenTransient P W s) ∧
    (∀ s, k≤s → s<finishIndex → HeadTenTransientStep P U W s)

private theorem transient_nonhead (P : Nat → Nat) (W i : Nat)
    (state : HeadTenTransient P W i) : P i≠10 := by
  rcases state with lower | matched | upper
  · have value := lower.1
    omega
  · have value := matched.1
    omega
  · have value := upper.1
    omega

theorem same_head_ten_transient_step
    (P U : Nat → Nat) (W i : Nat)
    (hP : Admissible W P) (hGrowP : carry P W=1)
    (hPU : ∀ s, s<W+1 → nextColumns P W s=U s)
    (hP0 : P 0=10) (hi : i<W) (state : HeadTenTransient P W i) :
    i+1<W ∧
      (HeadTenPositiveExit P U W i ∨
        (HeadTenTransient P W (i+1) ∧ HeadTenTransientStep P U W i)) := by
  have room := room_after_nonhead P W i hP hi hP0
    (transient_nonhead P W i state)
  refine ⟨room,?_⟩
  rcases state with lower | matched | upper
  · obtain ⟨_backZero,transition⟩ :=
      P196.Research.ActualAncestorPhaseClosure.same_lower_ancestor_phase_step
        P U W i hP room hGrowP hPU lower
    rcases transition with ⟨base,bound,nextMatched,emission⟩ |
      ⟨nextLower,nine,_farZero⟩
    · by_cases zero : base=0
      · have nextZero : Matched P W (i+1) 0 := by
          simpa only [zero] using nextMatched
        have ten : U (i+1)=10 := by
          simpa only [zero,Nat.zero_add] using emission
        exact Or.inr ⟨Or.inr (Or.inl nextZero),
          Or.inr (Or.inl ⟨lower,nextZero,ten⟩)⟩
      · exact Or.inl ⟨base,by omega,by omega,nextMatched,
          Or.inl ⟨lower,bound,emission⟩⟩
    · exact Or.inr ⟨Or.inl nextLower,Or.inl ⟨lower,nextLower,nine⟩⟩
  · have transition :=
      P196.Research.ActualAncestorPhaseClosure.same_matched_ancestor_phase_step
        P U W i 0 hP room hGrowP hPU (by decide) matched
    rcases transition.2 with ⟨base,bound,nextMatched,emission⟩ |
      ⟨_nextLower,impossible⟩ | ⟨nextUpper,emission⟩
    · have value : U (i+1)=base := by
        simpa only [Nat.zero_add] using emission
      by_cases zero : base=0
      · have nextZero : Matched P W (i+1) 0 := by
          simpa only [zero] using nextMatched
        have emittedZero : U (i+1)=0 := by simpa only [zero] using value
        exact Or.inr ⟨Or.inr (Or.inl nextZero),
          Or.inr (Or.inr (Or.inl ⟨matched,nextZero,emittedZero⟩))⟩
      · exact Or.inl ⟨base,by omega,bound,nextMatched,
          Or.inr (Or.inl ⟨matched,value⟩)⟩
    · omega
    · have ten : U (i+1)=10 := by
        simpa only [Nat.zero_add] using emission
      exact Or.inr ⟨Or.inr (Or.inr nextUpper),
        Or.inr (Or.inr (Or.inr (Or.inl ⟨matched,nextUpper,ten⟩)))⟩
  · obtain ⟨_backOne,transition⟩ :=
      P196.Research.ActualAncestorPhaseClosure.same_upper_ancestor_phase_step
        P U W i hP room hGrowP hPU upper
    rcases transition with ⟨base,positive,bound,nextMatched,emission⟩ |
      ⟨nextUpper,nine,_farOne⟩
    · exact Or.inl ⟨base,positive,bound,nextMatched,
        Or.inr (Or.inr ⟨upper,emission⟩)⟩
    · exact Or.inr ⟨Or.inr (Or.inr nextUpper),
        Or.inr (Or.inr (Or.inr (Or.inr ⟨upper,nextUpper,nine⟩)))⟩

theorem same_head_ten_transient_finite_positive_exit
    (P U : Nat → Nat) (W k : Nat)
    (hP : Admissible W P) (hGrowP : carry P W=1)
    (hPU : ∀ s, s<W+1 → nextColumns P W s=U s)
    (hP0 : P 0=10) (hk : k<W) (state : HeadTenTransient P W k) :
    HeadTenPositiveFirstExit P U W k := by
  have descend : ∀ fuel j, W-j=fuel → j<W →
      HeadTenTransient P W j → HeadTenPositiveFirstExit P U W j := by
    intro fuel
    induction fuel using Nat.strongRecOn with
    | ind fuel ih =>
      intro j measured inside current
      obtain ⟨room,transition⟩ :=
        same_head_ten_transient_step P U W j hP hGrowP hPU hP0 inside current
      rcases transition with positive | ⟨next,edge⟩
      · refine ⟨j,Nat.le_refl j,room,positive,?_,?_⟩
        · intro s lower upper
          have same : s=j := Nat.le_antisymm upper lower
          simpa only [same] using current
        · intro s lower upper
          omega
      · have smaller : W-(j+1)<fuel := by omega
        obtain ⟨exit,after,exitRoom,positive,states,steps⟩ :=
          ih (W-(j+1)) smaller (j+1) rfl room next
        refine ⟨exit,by omega,exitRoom,positive,?_,?_⟩
        · intro s lower upper
          by_cases same : s=j
          · simpa only [same] using current
          · exact states s (by omega) upper
        · intro s lower upper
          by_cases same : s=j
          · simpa only [same] using edge
          · exact steps s (by omega) upper
  exact descend (W-k) k rfl hk state

private theorem zero_or_one_exit_is_transient
    (P U : Nat → Nat) (W L i : Nat)
    (ports : OneEightLow111ExitPorts P U W L i)
    (value : U (i+1)=0 ∨ U (i+1)=1) :
    HeadTenTransient P W (i+1) := by
  have ancestorRows := ports.2.2.1.2.2.1
  rcases ancestorRows with ⟨_zero,lower⟩ | ⟨_one,matched⟩ |
    ⟨four,_matched⟩ | ⟨nine,_matched⟩
  · exact Or.inl lower
  · exact Or.inr (Or.inl matched)
  · rcases value with zero | one
    · have clash : (0:Nat)=4 := zero.symm.trans four
      cases clash
    · have clash : (1:Nat)=4 := one.symm.trans four
      cases clash
  · rcases value with zero | one
    · have clash : (0:Nat)=9 := zero.symm.trans nine
      cases clash
    · have clash : (1:Nat)=9 := one.symm.trans nine
      cases clash

theorem same_low111_zero_one_finite_positive_return
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hGrowP : carry P W=1)
    (hPU : ∀ s, s<W+1 → nextColumns P W s=U s)
    (hP0 : P 0=10) (ports : OneEightLow111ExitPorts P U W L i)
    (value : U (i+1)=0 ∨ U (i+1)=1) :
    HeadTenPositiveFirstExit P U W (i+1) := by
  have room : i+1<W := by
    have strictRoom := ports.2.2.1.1
    omega
  exact same_head_ten_transient_finite_positive_exit
    P U W (i+1) hP hGrowP hPU hP0 room
    (zero_or_one_exit_is_transient P U W L i ports value)

theorem same_complete_phase_b_zero_one_positive_return
    (A P U : Nat → Nat) (V W L i : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hQ : Admissible L (nextColumns (nextColumns (nextColumns U L) L) L))
    (hB : Admissible (L+1)
      (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L))
    (hWV : W=V+1) (hLW : L=W+1)
    (hGrowA : carry A V=1) (hGrowP : carry P W=1)
    (hAP : ∀ k, k<V+1 → nextColumns A V k=P k)
    (hPU : ∀ k, k<W+1 → nextColumns P W k=U k)
    (hP0 : P 0=10)
    (hcU : carry U L=0)
    (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (hcQ : carry (nextColumns (nextColumns (nextColumns U L) L) L) L=1)
    (hcB : carry
      (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)=0)
    (hcC : carry
      (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (L+1)=0)
    (hsmall : ∀ k, k<L+1 →
      nextColumns
        (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (L+1) k≤9)
    (hPhase : AncestorPhase A V i)
    (hBoundary : NineBoundary P U W L i)
    (hFuture : FutureBoundary (nextColumns (nextColumns (nextColumns U L) L) L) L i) :
    (((((((∃ j, i≤j ∧ j+1<V ∧ j+2<W ∧ U (j+1)≠9 ∧
      (∀ k, i≤k → k≤j →
        NineBoundary P U W L k ∧ AncestorPhase A V k ∧
        FutureBoundary (nextColumns (nextColumns (nextColumns U L) L) L) L k ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=
          carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+1))) ∧
      (∀ k, i<k → k≤j → TripleNine U L k) ∧
      (∀ k, i≤k → k<j → PhaseSwap (P k) (P (k+1))) ∧
      AncestorPhase A V (j+1) ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠3 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠8 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠12 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠17 ∧
      ((P j=1 ∨ P j=10) → U (j+1)=10 ∨ U (j+1)=11)) ∧
    (∃ j, i≤j ∧ j+1<V ∧ j+2<W ∧ U (j+1)≠9 ∧
      (∀ k, i≤k → k≤j →
        NineBoundary P U W L k ∧ AncestorPhase A V k ∧
        FutureBoundary (nextColumns (nextColumns (nextColumns U L) L) L) L k ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=
          carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+1))) ∧
      (∀ k, i<k → k≤j → TripleNine U L k) ∧
      (∀ k, i≤k → k<j → PhaseSwap (P k) (P (k+1))) ∧
      AncestorPhase A V (j+1) ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠3 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠8 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠12 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠17 ∧
      ((P j=1 ∨ P j=10) → U (j+1)=10 ∨ U (j+1)=11) ∧
      ((P j=8 ∨ P j=17) →
      (j+2<W ∧
    (U (j+1)=10 ∨ U (j+1)=11 ∨ U (j+1)=12 ∨ U (j+1)=14) ∧
    ((P (j+1)+8=U (j+1) ∧ carry P (W-(j+1))=0 ∧ carry P (j+2)=0) ∨
     (P (j+1)=U (j+1)+1 ∧ carry P (W-(j+1))=1 ∧ carry P (j+2)=1)) ∧
    carry U (L-(j+2))≤1 ∧
    carry (nextColumns U L) (L-(j+2))≤1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(j+2))≤1 ∧
    ExitRows (U (j+1)) (nextColumns U L (j+1))
      (nextColumns (nextColumns U L) L (j+1))
      (nextColumns (nextColumns (nextColumns U L) L) L (j+1))
      (carry U (L-(j+2))) (carry (nextColumns U L) (L-(j+2)))
      (carry (nextColumns (nextColumns U L) L) (L-(j+2))) ∧
    carry U (j+2)=1 ∧
    carry (nextColumns U L) (j+2)=(nextColumns U L (j+1)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (j+2)=
      (nextColumns (nextColumns U L) L (j+1)+1)/10)))) ∧
    (∃ j, i≤j ∧ j+1<V ∧ j+2<W ∧ U (j+1)≠9 ∧
      (∀ k, i≤k → k≤j →
        NineBoundary P U W L k ∧ AncestorPhase A V k ∧
        FutureBoundary (nextColumns (nextColumns (nextColumns U L) L) L) L k ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=
          carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+1))) ∧
      (∀ k, i<k → k≤j → TripleNine U L k) ∧
      (∀ k, i≤k → k<j → PhaseSwap (P k) (P (k+1))) ∧
      AncestorPhase A V (j+1) ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠3 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠8 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠12 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠17 ∧
      ((P j=1 ∨ P j=10) → U (j+1)=10 ∨ U (j+1)=11) ∧
      ((P j=8 ∨ P j=17) →
      (j+2<W ∧
    (U (j+1)=10 ∨ U (j+1)=11 ∨ U (j+1)=12 ∨ U (j+1)=14) ∧
    ((P (j+1)+8=U (j+1) ∧ carry P (W-(j+1))=0 ∧ carry P (j+2)=0) ∨
     (P (j+1)=U (j+1)+1 ∧ carry P (W-(j+1))=1 ∧ carry P (j+2)=1)) ∧
    carry U (L-(j+2))≤1 ∧
    carry (nextColumns U L) (L-(j+2))≤1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(j+2))≤1 ∧
    ExitRows (U (j+1)) (nextColumns U L (j+1))
      (nextColumns (nextColumns U L) L (j+1))
      (nextColumns (nextColumns (nextColumns U L) L) L (j+1))
      (carry U (L-(j+2))) (carry (nextColumns U L) (L-(j+2)))
      (carry (nextColumns (nextColumns U L) L) (L-(j+2))) ∧
    carry U (j+2)=1 ∧
    carry (nextColumns U L) (j+2)=(nextColumns U L (j+1)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (j+2)=
      (nextColumns (nextColumns U L) L (j+1)+1)/10)) ∧
      ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)=1 ∧
    (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠3 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠8 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠12 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠17 ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L) (j+1)=9 →
      carry (nextColumns (nextColumns (nextColumns U L) L) L) (j+2)=1 ∧
      carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+2))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1)) ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (j+2)=0 ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (j+2)=0 ∧
      ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1))=0 ∧
        nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L (j+1)=9 ∧
        nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1) (j+1)=9 ∧
        carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-(j+2))=1 ∧
        carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) ((L+1)-(j+2))=1) ∨
       (carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1))=1 ∧
        nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L (j+1)=0 ∧
        nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1) (j+1)=
          carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-(j+2)))))) ∧
      ((P j=8 ∨ P j=17) →
        (∃ base, (base=2 ∨ base=3 ∨ base=4 ∨ base=6) ∧
      U (j+1)=base+8 ∧ Matched P W (j+1) base ∧
      (CarryTransfer base (P ((j+1) + 1)) (carry P ((j+1) + 2)) (carry P (W - (j+1)))
      (carry P (W - ((j+1) + 1))) (carry P (W - ((j+1) + 2))) (U ((j+1) + 1)) ∧
    ((∃ nextBase, nextBase ≤ 9 ∧ Matched P W ((j+1) + 1) nextBase ∧ U ((j+1) + 1) = base + nextBase) ∨
     (LowerMismatch P W ((j+1) + 1) ∧ U ((j+1) + 1) + 1 = base) ∨
     (UpperMismatch P W ((j+1) + 1) ∧ U ((j+1) + 1) = base + 10))) ∧
      U ((j+1)+1)≤base+10))))) ∧
    (∃ j, (i≤j ∧ j+1<V ∧ j+2<W ∧ U (j+1)≠9 ∧
      (∀ k, i≤k → k≤j →
        NineBoundary P U W L k ∧ AncestorPhase A V k ∧
        FutureBoundary (nextColumns (nextColumns (nextColumns U L) L) L) L k ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=
          carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+1))) ∧
      (∀ k, i<k → k≤j → TripleNine U L k) ∧
      (∀ k, i≤k → k<j → PhaseSwap (P k) (P (k+1))) ∧
      AncestorPhase A V (j+1) ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠3 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠8 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠12 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠17 ∧
      ((P j=1 ∨ P j=10) → U (j+1)=10 ∨ U (j+1)=11) ∧
      ((P j=8 ∨ P j=17) →
      (j+2<W ∧
    (U (j+1)=10 ∨ U (j+1)=11 ∨ U (j+1)=12 ∨ U (j+1)=14) ∧
    ((P (j+1)+8=U (j+1) ∧ carry P (W-(j+1))=0 ∧ carry P (j+2)=0) ∨
     (P (j+1)=U (j+1)+1 ∧ carry P (W-(j+1))=1 ∧ carry P (j+2)=1)) ∧
    carry U (L-(j+2))≤1 ∧
    carry (nextColumns U L) (L-(j+2))≤1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(j+2))≤1 ∧
    ExitRows (U (j+1)) (nextColumns U L (j+1))
      (nextColumns (nextColumns U L) L (j+1))
      (nextColumns (nextColumns (nextColumns U L) L) L (j+1))
      (carry U (L-(j+2))) (carry (nextColumns U L) (L-(j+2)))
      (carry (nextColumns (nextColumns U L) L) (L-(j+2))) ∧
    carry U (j+2)=1 ∧
    carry (nextColumns U L) (j+2)=(nextColumns U L (j+1)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (j+2)=
      (nextColumns (nextColumns U L) L (j+1)+1)/10)) ∧
      ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)=1 ∧
    (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠3 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠8 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠12 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠17 ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L) (j+1)=9 →
      carry (nextColumns (nextColumns (nextColumns U L) L) L) (j+2)=1 ∧
      carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+2))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1)) ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (j+2)=0 ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (j+2)=0 ∧
      ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1))=0 ∧
        nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L (j+1)=9 ∧
        nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1) (j+1)=9 ∧
        carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-(j+2))=1 ∧
        carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) ((L+1)-(j+2))=1) ∨
       (carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1))=1 ∧
        nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L (j+1)=0 ∧
        nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1) (j+1)=
          carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-(j+2)))))) ∧
      ((P j=8 ∨ P j=17) →
        (∃ base, (base=2 ∨ base=3 ∨ base=4 ∨ base=6) ∧
      U (j+1)=base+8 ∧ Matched P W (j+1) base ∧
      (CarryTransfer base (P ((j+1) + 1)) (carry P ((j+1) + 2)) (carry P (W - (j+1)))
      (carry P (W - ((j+1) + 1))) (carry P (W - ((j+1) + 2))) (U ((j+1) + 1)) ∧
    ((∃ nextBase, nextBase ≤ 9 ∧ Matched P W ((j+1) + 1) nextBase ∧ U ((j+1) + 1) = base + nextBase) ∨
     (LowerMismatch P W ((j+1) + 1) ∧ U ((j+1) + 1) + 1 = base) ∨
     (UpperMismatch P W ((j+1) + 1) ∧ U ((j+1) + 1) = base + 10))) ∧
      U ((j+1)+1)≤base+10)))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 →
        ((nextColumns (nextColumns (nextColumns U L) L) L (j+1)=9 ∧
    j+3<W ∧
    FourteenSuccessorRows (U (j+2)) (nextColumns U L (j+2))
      (nextColumns (nextColumns U L) L (j+2))
      (nextColumns (nextColumns (nextColumns U L) L) L (j+2))
      (carry U (L-(j+3))) (carry (nextColumns U L) (L-(j+3)))
      (carry (nextColumns (nextColumns U L) L) (L-(j+3))) ∧
    (∃ base, (base=3 ∨ base=4 ∨ base=5 ∨ base=8) ∧
      Matched P W (j+2) base ∧ U (j+2)=6+base) ∧
    carry U (L-(j+3))≤1 ∧
    carry (nextColumns U L) (L-(j+3))≤1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(j+3))≤1 ∧
    carry U (j+3)=1 ∧
    carry (nextColumns U L) (j+3)=(nextColumns U L (j+2)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (j+3)=
      (nextColumns (nextColumns U L) L (j+2)+1)/10 ∧
    (U (j+2)=14 → ((j+2)+1<W ∧ U ((j+2)+1)=9 ∧
    nextColumns U L ((j+2)+1)=9 ∧
    nextColumns (nextColumns U L) L ((j+2)+1)=9 ∧
    nextColumns (nextColumns (nextColumns U L) L) L ((j+2)+1)=9 ∧
    Matched P W ((j+2)+1) 1 ∧
    carry U ((j+2)+2)=1 ∧ carry (nextColumns U L) ((j+2)+2)=1 ∧
    carry (nextColumns (nextColumns U L) L) ((j+2)+2)=1 ∧
    carry U (L-((j+2)+2))=0 ∧ carry (nextColumns U L) (L-((j+2)+2))=0 ∧
    carry (nextColumns (nextColumns U L) L) (L-((j+2)+2))=0 ∧
    ((j+2)+2<W ∨ W=(j+2)+2) ∧
    (W=(j+2)+2 → P ((j+2)+1)=10)))) ∧
        (carry ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)=1 ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠3 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠8 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠12 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠17 ∧
    (((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)=9 →
      carry ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+2)=1 ∧
      carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+2))=carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1)) ∧
      carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((j+1)+2)=0 ∧
      carry (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1)) ((j+1)+2)=0 ∧
      ((carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1))=0 ∧
        nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L ((j+1)+1)=9 ∧
        nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1) ((j+1)+1)=9 ∧
        carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((L+1)-((j+1)+2))=1 ∧
        carry (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1)) ((L+1)-((j+1)+2))=1) ∨
       (carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1))=1 ∧
        nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L ((j+1)+1)=0 ∧
        nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1) ((j+1)+1)=
          carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((L+1)-((j+1)+2)))))))))) ∧
    (∃ j, ((i≤j ∧ j+1<V ∧ j+2<W ∧ U (j+1)≠9 ∧
      (∀ k, i≤k → k≤j →
        NineBoundary P U W L k ∧ AncestorPhase A V k ∧
        FutureBoundary (nextColumns (nextColumns (nextColumns U L) L) L) L k ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=
          carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+1))) ∧
      (∀ k, i<k → k≤j → TripleNine U L k) ∧
      (∀ k, i≤k → k<j → PhaseSwap (P k) (P (k+1))) ∧
      AncestorPhase A V (j+1) ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠3 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠8 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠12 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠17 ∧
      ((P j=1 ∨ P j=10) → U (j+1)=10 ∨ U (j+1)=11) ∧
      ((P j=8 ∨ P j=17) →
      (j+2<W ∧
    (U (j+1)=10 ∨ U (j+1)=11 ∨ U (j+1)=12 ∨ U (j+1)=14) ∧
    ((P (j+1)+8=U (j+1) ∧ carry P (W-(j+1))=0 ∧ carry P (j+2)=0) ∨
     (P (j+1)=U (j+1)+1 ∧ carry P (W-(j+1))=1 ∧ carry P (j+2)=1)) ∧
    carry U (L-(j+2))≤1 ∧
    carry (nextColumns U L) (L-(j+2))≤1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(j+2))≤1 ∧
    ExitRows (U (j+1)) (nextColumns U L (j+1))
      (nextColumns (nextColumns U L) L (j+1))
      (nextColumns (nextColumns (nextColumns U L) L) L (j+1))
      (carry U (L-(j+2))) (carry (nextColumns U L) (L-(j+2)))
      (carry (nextColumns (nextColumns U L) L) (L-(j+2))) ∧
    carry U (j+2)=1 ∧
    carry (nextColumns U L) (j+2)=(nextColumns U L (j+1)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (j+2)=
      (nextColumns (nextColumns U L) L (j+1)+1)/10)) ∧
      ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)=1 ∧
    (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠3 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠8 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠12 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠17 ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L) (j+1)=9 →
      carry (nextColumns (nextColumns (nextColumns U L) L) L) (j+2)=1 ∧
      carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+2))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1)) ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (j+2)=0 ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (j+2)=0 ∧
      ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1))=0 ∧
        nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L (j+1)=9 ∧
        nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1) (j+1)=9 ∧
        carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-(j+2))=1 ∧
        carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) ((L+1)-(j+2))=1) ∨
       (carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1))=1 ∧
        nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L (j+1)=0 ∧
        nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1) (j+1)=
          carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-(j+2)))))) ∧
      ((P j=8 ∨ P j=17) →
        (∃ base, (base=2 ∨ base=3 ∨ base=4 ∨ base=6) ∧
      U (j+1)=base+8 ∧ Matched P W (j+1) base ∧
      (CarryTransfer base (P ((j+1) + 1)) (carry P ((j+1) + 2)) (carry P (W - (j+1)))
      (carry P (W - ((j+1) + 1))) (carry P (W - ((j+1) + 2))) (U ((j+1) + 1)) ∧
    ((∃ nextBase, nextBase ≤ 9 ∧ Matched P W ((j+1) + 1) nextBase ∧ U ((j+1) + 1) = base + nextBase) ∨
     (LowerMismatch P W ((j+1) + 1) ∧ U ((j+1) + 1) + 1 = base) ∨
     (UpperMismatch P W ((j+1) + 1) ∧ U ((j+1) + 1) = base + 10))) ∧
      U ((j+1)+1)≤base+10)))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 →
        ((nextColumns (nextColumns (nextColumns U L) L) L (j+1)=9 ∧
    j+3<W ∧
    FourteenSuccessorRows (U (j+2)) (nextColumns U L (j+2))
      (nextColumns (nextColumns U L) L (j+2))
      (nextColumns (nextColumns (nextColumns U L) L) L (j+2))
      (carry U (L-(j+3))) (carry (nextColumns U L) (L-(j+3)))
      (carry (nextColumns (nextColumns U L) L) (L-(j+3))) ∧
    (∃ base, (base=3 ∨ base=4 ∨ base=5 ∨ base=8) ∧
      Matched P W (j+2) base ∧ U (j+2)=6+base) ∧
    carry U (L-(j+3))≤1 ∧
    carry (nextColumns U L) (L-(j+3))≤1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(j+3))≤1 ∧
    carry U (j+3)=1 ∧
    carry (nextColumns U L) (j+3)=(nextColumns U L (j+2)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (j+3)=
      (nextColumns (nextColumns U L) L (j+2)+1)/10 ∧
    (U (j+2)=14 → ((j+2)+1<W ∧ U ((j+2)+1)=9 ∧
    nextColumns U L ((j+2)+1)=9 ∧
    nextColumns (nextColumns U L) L ((j+2)+1)=9 ∧
    nextColumns (nextColumns (nextColumns U L) L) L ((j+2)+1)=9 ∧
    Matched P W ((j+2)+1) 1 ∧
    carry U ((j+2)+2)=1 ∧ carry (nextColumns U L) ((j+2)+2)=1 ∧
    carry (nextColumns (nextColumns U L) L) ((j+2)+2)=1 ∧
    carry U (L-((j+2)+2))=0 ∧ carry (nextColumns U L) (L-((j+2)+2))=0 ∧
    carry (nextColumns (nextColumns U L) L) (L-((j+2)+2))=0 ∧
    ((j+2)+2<W ∨ W=(j+2)+2) ∧
    (W=(j+2)+2 → P ((j+2)+1)=10)))) ∧
        (carry ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)=1 ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠3 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠8 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠12 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠17 ∧
    (((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)=9 →
      carry ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+2)=1 ∧
      carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+2))=carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1)) ∧
      carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((j+1)+2)=0 ∧
      carry (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1)) ((j+1)+2)=0 ∧
      ((carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1))=0 ∧
        nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L ((j+1)+1)=9 ∧
        nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1) ((j+1)+1)=9 ∧
        carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((L+1)-((j+1)+2))=1 ∧
        carry (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1)) ((L+1)-((j+1)+2))=1) ∨
       (carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1))=1 ∧
        nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L ((j+1)+1)=0 ∧
        nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1) ((j+1)+1)=
          carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((L+1)-((j+1)+2))))))))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 → U (j+2)=14 → j+4<W))) ∧
    (∃ j, (((i≤j ∧ j+1<V ∧ j+2<W ∧ U (j+1)≠9 ∧
      (∀ k, i≤k → k≤j →
        NineBoundary P U W L k ∧ AncestorPhase A V k ∧
        FutureBoundary (nextColumns (nextColumns (nextColumns U L) L) L) L k ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=
          carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+1))) ∧
      (∀ k, i<k → k≤j → TripleNine U L k) ∧
      (∀ k, i≤k → k<j → PhaseSwap (P k) (P (k+1))) ∧
      AncestorPhase A V (j+1) ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠3 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠8 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠12 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠17 ∧
      ((P j=1 ∨ P j=10) → U (j+1)=10 ∨ U (j+1)=11) ∧
      ((P j=8 ∨ P j=17) →
      (j+2<W ∧
    (U (j+1)=10 ∨ U (j+1)=11 ∨ U (j+1)=12 ∨ U (j+1)=14) ∧
    ((P (j+1)+8=U (j+1) ∧ carry P (W-(j+1))=0 ∧ carry P (j+2)=0) ∨
     (P (j+1)=U (j+1)+1 ∧ carry P (W-(j+1))=1 ∧ carry P (j+2)=1)) ∧
    carry U (L-(j+2))≤1 ∧
    carry (nextColumns U L) (L-(j+2))≤1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(j+2))≤1 ∧
    ExitRows (U (j+1)) (nextColumns U L (j+1))
      (nextColumns (nextColumns U L) L (j+1))
      (nextColumns (nextColumns (nextColumns U L) L) L (j+1))
      (carry U (L-(j+2))) (carry (nextColumns U L) (L-(j+2)))
      (carry (nextColumns (nextColumns U L) L) (L-(j+2))) ∧
    carry U (j+2)=1 ∧
    carry (nextColumns U L) (j+2)=(nextColumns U L (j+1)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (j+2)=
      (nextColumns (nextColumns U L) L (j+1)+1)/10)) ∧
      ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)=1 ∧
    (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠3 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠8 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠12 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠17 ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L) (j+1)=9 →
      carry (nextColumns (nextColumns (nextColumns U L) L) L) (j+2)=1 ∧
      carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+2))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1)) ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (j+2)=0 ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (j+2)=0 ∧
      ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1))=0 ∧
        nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L (j+1)=9 ∧
        nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1) (j+1)=9 ∧
        carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-(j+2))=1 ∧
        carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) ((L+1)-(j+2))=1) ∨
       (carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1))=1 ∧
        nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L (j+1)=0 ∧
        nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1) (j+1)=
          carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-(j+2)))))) ∧
      ((P j=8 ∨ P j=17) →
        (∃ base, (base=2 ∨ base=3 ∨ base=4 ∨ base=6) ∧
      U (j+1)=base+8 ∧ Matched P W (j+1) base ∧
      (CarryTransfer base (P ((j+1) + 1)) (carry P ((j+1) + 2)) (carry P (W - (j+1)))
      (carry P (W - ((j+1) + 1))) (carry P (W - ((j+1) + 2))) (U ((j+1) + 1)) ∧
    ((∃ nextBase, nextBase ≤ 9 ∧ Matched P W ((j+1) + 1) nextBase ∧ U ((j+1) + 1) = base + nextBase) ∨
     (LowerMismatch P W ((j+1) + 1) ∧ U ((j+1) + 1) + 1 = base) ∨
     (UpperMismatch P W ((j+1) + 1) ∧ U ((j+1) + 1) = base + 10))) ∧
      U ((j+1)+1)≤base+10)))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 →
        ((nextColumns (nextColumns (nextColumns U L) L) L (j+1)=9 ∧
    j+3<W ∧
    FourteenSuccessorRows (U (j+2)) (nextColumns U L (j+2))
      (nextColumns (nextColumns U L) L (j+2))
      (nextColumns (nextColumns (nextColumns U L) L) L (j+2))
      (carry U (L-(j+3))) (carry (nextColumns U L) (L-(j+3)))
      (carry (nextColumns (nextColumns U L) L) (L-(j+3))) ∧
    (∃ base, (base=3 ∨ base=4 ∨ base=5 ∨ base=8) ∧
      Matched P W (j+2) base ∧ U (j+2)=6+base) ∧
    carry U (L-(j+3))≤1 ∧
    carry (nextColumns U L) (L-(j+3))≤1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(j+3))≤1 ∧
    carry U (j+3)=1 ∧
    carry (nextColumns U L) (j+3)=(nextColumns U L (j+2)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (j+3)=
      (nextColumns (nextColumns U L) L (j+2)+1)/10 ∧
    (U (j+2)=14 → ((j+2)+1<W ∧ U ((j+2)+1)=9 ∧
    nextColumns U L ((j+2)+1)=9 ∧
    nextColumns (nextColumns U L) L ((j+2)+1)=9 ∧
    nextColumns (nextColumns (nextColumns U L) L) L ((j+2)+1)=9 ∧
    Matched P W ((j+2)+1) 1 ∧
    carry U ((j+2)+2)=1 ∧ carry (nextColumns U L) ((j+2)+2)=1 ∧
    carry (nextColumns (nextColumns U L) L) ((j+2)+2)=1 ∧
    carry U (L-((j+2)+2))=0 ∧ carry (nextColumns U L) (L-((j+2)+2))=0 ∧
    carry (nextColumns (nextColumns U L) L) (L-((j+2)+2))=0 ∧
    ((j+2)+2<W ∨ W=(j+2)+2) ∧
    (W=(j+2)+2 → P ((j+2)+1)=10)))) ∧
        (carry ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)=1 ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠3 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠8 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠12 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠17 ∧
    (((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)=9 →
      carry ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+2)=1 ∧
      carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+2))=carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1)) ∧
      carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((j+1)+2)=0 ∧
      carry (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1)) ((j+1)+2)=0 ∧
      ((carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1))=0 ∧
        nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L ((j+1)+1)=9 ∧
        nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1) ((j+1)+1)=9 ∧
        carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((L+1)-((j+1)+2))=1 ∧
        carry (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1)) ((L+1)-((j+1)+2))=1) ∨
       (carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1))=1 ∧
        nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L ((j+1)+1)=0 ∧
        nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1) ((j+1)+1)=
          carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((L+1)-((j+1)+2))))))))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 → U (j+2)=14 → j+4<W)) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 → U (j+2)=14 →
      ∃ exit, j+3≤exit ∧ exit+1<V ∧ exit+2<W ∧ U (exit+1)≠9 ∧
      OneEightLow111ExitPorts P U W L exit ∧ AncestorPhase A V (exit+1) ∧
      (∀ k, j+3≤k → k≤exit →
        OneEightLow111CompleteState A P U V W L k ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+3+1))) ∧
      (∀ k, j+3≤k → k<exit → OneEightLow111NineStep P U W L k)))) ∧
    (∃ j, ((((i≤j ∧ j+1<V ∧ j+2<W ∧ U (j+1)≠9 ∧
      (∀ k, i≤k → k≤j →
        NineBoundary P U W L k ∧ AncestorPhase A V k ∧
        FutureBoundary (nextColumns (nextColumns (nextColumns U L) L) L) L k ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=
          carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+1))) ∧
      (∀ k, i<k → k≤j → TripleNine U L k) ∧
      (∀ k, i≤k → k<j → PhaseSwap (P k) (P (k+1))) ∧
      AncestorPhase A V (j+1) ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠3 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠8 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠12 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠17 ∧
      ((P j=1 ∨ P j=10) → U (j+1)=10 ∨ U (j+1)=11) ∧
      ((P j=8 ∨ P j=17) →
      (j+2<W ∧
    (U (j+1)=10 ∨ U (j+1)=11 ∨ U (j+1)=12 ∨ U (j+1)=14) ∧
    ((P (j+1)+8=U (j+1) ∧ carry P (W-(j+1))=0 ∧ carry P (j+2)=0) ∨
     (P (j+1)=U (j+1)+1 ∧ carry P (W-(j+1))=1 ∧ carry P (j+2)=1)) ∧
    carry U (L-(j+2))≤1 ∧
    carry (nextColumns U L) (L-(j+2))≤1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(j+2))≤1 ∧
    ExitRows (U (j+1)) (nextColumns U L (j+1))
      (nextColumns (nextColumns U L) L (j+1))
      (nextColumns (nextColumns (nextColumns U L) L) L (j+1))
      (carry U (L-(j+2))) (carry (nextColumns U L) (L-(j+2)))
      (carry (nextColumns (nextColumns U L) L) (L-(j+2))) ∧
    carry U (j+2)=1 ∧
    carry (nextColumns U L) (j+2)=(nextColumns U L (j+1)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (j+2)=
      (nextColumns (nextColumns U L) L (j+1)+1)/10)) ∧
      ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)=1 ∧
    (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠3 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠8 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠12 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠17 ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L) (j+1)=9 →
      carry (nextColumns (nextColumns (nextColumns U L) L) L) (j+2)=1 ∧
      carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+2))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1)) ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (j+2)=0 ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (j+2)=0 ∧
      ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1))=0 ∧
        nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L (j+1)=9 ∧
        nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1) (j+1)=9 ∧
        carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-(j+2))=1 ∧
        carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) ((L+1)-(j+2))=1) ∨
       (carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1))=1 ∧
        nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L (j+1)=0 ∧
        nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1) (j+1)=
          carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-(j+2)))))) ∧
      ((P j=8 ∨ P j=17) →
        (∃ base, (base=2 ∨ base=3 ∨ base=4 ∨ base=6) ∧
      U (j+1)=base+8 ∧ Matched P W (j+1) base ∧
      (CarryTransfer base (P ((j+1) + 1)) (carry P ((j+1) + 2)) (carry P (W - (j+1)))
      (carry P (W - ((j+1) + 1))) (carry P (W - ((j+1) + 2))) (U ((j+1) + 1)) ∧
    ((∃ nextBase, nextBase ≤ 9 ∧ Matched P W ((j+1) + 1) nextBase ∧ U ((j+1) + 1) = base + nextBase) ∨
     (LowerMismatch P W ((j+1) + 1) ∧ U ((j+1) + 1) + 1 = base) ∨
     (UpperMismatch P W ((j+1) + 1) ∧ U ((j+1) + 1) = base + 10))) ∧
      U ((j+1)+1)≤base+10)))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 →
        ((nextColumns (nextColumns (nextColumns U L) L) L (j+1)=9 ∧
    j+3<W ∧
    FourteenSuccessorRows (U (j+2)) (nextColumns U L (j+2))
      (nextColumns (nextColumns U L) L (j+2))
      (nextColumns (nextColumns (nextColumns U L) L) L (j+2))
      (carry U (L-(j+3))) (carry (nextColumns U L) (L-(j+3)))
      (carry (nextColumns (nextColumns U L) L) (L-(j+3))) ∧
    (∃ base, (base=3 ∨ base=4 ∨ base=5 ∨ base=8) ∧
      Matched P W (j+2) base ∧ U (j+2)=6+base) ∧
    carry U (L-(j+3))≤1 ∧
    carry (nextColumns U L) (L-(j+3))≤1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(j+3))≤1 ∧
    carry U (j+3)=1 ∧
    carry (nextColumns U L) (j+3)=(nextColumns U L (j+2)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (j+3)=
      (nextColumns (nextColumns U L) L (j+2)+1)/10 ∧
    (U (j+2)=14 → ((j+2)+1<W ∧ U ((j+2)+1)=9 ∧
    nextColumns U L ((j+2)+1)=9 ∧
    nextColumns (nextColumns U L) L ((j+2)+1)=9 ∧
    nextColumns (nextColumns (nextColumns U L) L) L ((j+2)+1)=9 ∧
    Matched P W ((j+2)+1) 1 ∧
    carry U ((j+2)+2)=1 ∧ carry (nextColumns U L) ((j+2)+2)=1 ∧
    carry (nextColumns (nextColumns U L) L) ((j+2)+2)=1 ∧
    carry U (L-((j+2)+2))=0 ∧ carry (nextColumns U L) (L-((j+2)+2))=0 ∧
    carry (nextColumns (nextColumns U L) L) (L-((j+2)+2))=0 ∧
    ((j+2)+2<W ∨ W=(j+2)+2) ∧
    (W=(j+2)+2 → P ((j+2)+1)=10)))) ∧
        (carry ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)=1 ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠3 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠8 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠12 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠17 ∧
    (((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)=9 →
      carry ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+2)=1 ∧
      carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+2))=carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1)) ∧
      carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((j+1)+2)=0 ∧
      carry (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1)) ((j+1)+2)=0 ∧
      ((carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1))=0 ∧
        nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L ((j+1)+1)=9 ∧
        nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1) ((j+1)+1)=9 ∧
        carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((L+1)-((j+1)+2))=1 ∧
        carry (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1)) ((L+1)-((j+1)+2))=1) ∨
       (carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1))=1 ∧
        nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L ((j+1)+1)=0 ∧
        nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1) ((j+1)+1)=
          carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((L+1)-((j+1)+2))))))))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 → U (j+2)=14 → j+4<W)) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 → U (j+2)=14 →
      ∃ exit, j+3≤exit ∧ exit+1<V ∧ exit+2<W ∧ U (exit+1)≠9 ∧
      OneEightLow111ExitPorts P U W L exit ∧ AncestorPhase A V (exit+1) ∧
      (∀ k, j+3≤k → k≤exit →
        OneEightLow111CompleteState A P U V W L k ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+3+1))) ∧
      (∀ k, j+3≤k → k<exit → OneEightLow111NineStep P U W L k))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 → U (j+2)=14 →
        ∃ exit, (j+3≤exit ∧ exit+1<V ∧ exit+2<W ∧ U (exit+1)≠9 ∧
      OneEightLow111ExitPorts P U W L exit ∧ AncestorPhase A V (exit+1) ∧
      (∀ k, j+3≤k → k≤exit →
        OneEightLow111CompleteState A P U V W L k ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+3+1))) ∧
      (∀ k, j+3≤k → k<exit → OneEightLow111NineStep P U W L k)) ∧
          (U (exit+1)=0 → LowerHeadTenReturn P U W (exit+1))))) ∧
    (∃ j, (((((i≤j ∧ j+1<V ∧ j+2<W ∧ U (j+1)≠9 ∧
      (∀ k, i≤k → k≤j →
        NineBoundary P U W L k ∧ AncestorPhase A V k ∧
        FutureBoundary (nextColumns (nextColumns (nextColumns U L) L) L) L k ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=
          carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+1))) ∧
      (∀ k, i<k → k≤j → TripleNine U L k) ∧
      (∀ k, i≤k → k<j → PhaseSwap (P k) (P (k+1))) ∧
      AncestorPhase A V (j+1) ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠3 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠8 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠12 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠17 ∧
      ((P j=1 ∨ P j=10) → U (j+1)=10 ∨ U (j+1)=11) ∧
      ((P j=8 ∨ P j=17) →
      (j+2<W ∧
    (U (j+1)=10 ∨ U (j+1)=11 ∨ U (j+1)=12 ∨ U (j+1)=14) ∧
    ((P (j+1)+8=U (j+1) ∧ carry P (W-(j+1))=0 ∧ carry P (j+2)=0) ∨
     (P (j+1)=U (j+1)+1 ∧ carry P (W-(j+1))=1 ∧ carry P (j+2)=1)) ∧
    carry U (L-(j+2))≤1 ∧
    carry (nextColumns U L) (L-(j+2))≤1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(j+2))≤1 ∧
    ExitRows (U (j+1)) (nextColumns U L (j+1))
      (nextColumns (nextColumns U L) L (j+1))
      (nextColumns (nextColumns (nextColumns U L) L) L (j+1))
      (carry U (L-(j+2))) (carry (nextColumns U L) (L-(j+2)))
      (carry (nextColumns (nextColumns U L) L) (L-(j+2))) ∧
    carry U (j+2)=1 ∧
    carry (nextColumns U L) (j+2)=(nextColumns U L (j+1)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (j+2)=
      (nextColumns (nextColumns U L) L (j+1)+1)/10)) ∧
      ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)=1 ∧
    (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠3 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠8 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠12 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠17 ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L) (j+1)=9 →
      carry (nextColumns (nextColumns (nextColumns U L) L) L) (j+2)=1 ∧
      carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+2))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1)) ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (j+2)=0 ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (j+2)=0 ∧
      ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1))=0 ∧
        nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L (j+1)=9 ∧
        nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1) (j+1)=9 ∧
        carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-(j+2))=1 ∧
        carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) ((L+1)-(j+2))=1) ∨
       (carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1))=1 ∧
        nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L (j+1)=0 ∧
        nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1) (j+1)=
          carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-(j+2)))))) ∧
      ((P j=8 ∨ P j=17) →
        (∃ base, (base=2 ∨ base=3 ∨ base=4 ∨ base=6) ∧
      U (j+1)=base+8 ∧ Matched P W (j+1) base ∧
      (CarryTransfer base (P ((j+1) + 1)) (carry P ((j+1) + 2)) (carry P (W - (j+1)))
      (carry P (W - ((j+1) + 1))) (carry P (W - ((j+1) + 2))) (U ((j+1) + 1)) ∧
    ((∃ nextBase, nextBase ≤ 9 ∧ Matched P W ((j+1) + 1) nextBase ∧ U ((j+1) + 1) = base + nextBase) ∨
     (LowerMismatch P W ((j+1) + 1) ∧ U ((j+1) + 1) + 1 = base) ∨
     (UpperMismatch P W ((j+1) + 1) ∧ U ((j+1) + 1) = base + 10))) ∧
      U ((j+1)+1)≤base+10)))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 →
        ((nextColumns (nextColumns (nextColumns U L) L) L (j+1)=9 ∧
    j+3<W ∧
    FourteenSuccessorRows (U (j+2)) (nextColumns U L (j+2))
      (nextColumns (nextColumns U L) L (j+2))
      (nextColumns (nextColumns (nextColumns U L) L) L (j+2))
      (carry U (L-(j+3))) (carry (nextColumns U L) (L-(j+3)))
      (carry (nextColumns (nextColumns U L) L) (L-(j+3))) ∧
    (∃ base, (base=3 ∨ base=4 ∨ base=5 ∨ base=8) ∧
      Matched P W (j+2) base ∧ U (j+2)=6+base) ∧
    carry U (L-(j+3))≤1 ∧
    carry (nextColumns U L) (L-(j+3))≤1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(j+3))≤1 ∧
    carry U (j+3)=1 ∧
    carry (nextColumns U L) (j+3)=(nextColumns U L (j+2)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (j+3)=
      (nextColumns (nextColumns U L) L (j+2)+1)/10 ∧
    (U (j+2)=14 → ((j+2)+1<W ∧ U ((j+2)+1)=9 ∧
    nextColumns U L ((j+2)+1)=9 ∧
    nextColumns (nextColumns U L) L ((j+2)+1)=9 ∧
    nextColumns (nextColumns (nextColumns U L) L) L ((j+2)+1)=9 ∧
    Matched P W ((j+2)+1) 1 ∧
    carry U ((j+2)+2)=1 ∧ carry (nextColumns U L) ((j+2)+2)=1 ∧
    carry (nextColumns (nextColumns U L) L) ((j+2)+2)=1 ∧
    carry U (L-((j+2)+2))=0 ∧ carry (nextColumns U L) (L-((j+2)+2))=0 ∧
    carry (nextColumns (nextColumns U L) L) (L-((j+2)+2))=0 ∧
    ((j+2)+2<W ∨ W=(j+2)+2) ∧
    (W=(j+2)+2 → P ((j+2)+1)=10)))) ∧
        (carry ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)=1 ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠3 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠8 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠12 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠17 ∧
    (((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)=9 →
      carry ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+2)=1 ∧
      carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+2))=carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1)) ∧
      carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((j+1)+2)=0 ∧
      carry (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1)) ((j+1)+2)=0 ∧
      ((carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1))=0 ∧
        nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L ((j+1)+1)=9 ∧
        nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1) ((j+1)+1)=9 ∧
        carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((L+1)-((j+1)+2))=1 ∧
        carry (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1)) ((L+1)-((j+1)+2))=1) ∨
       (carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1))=1 ∧
        nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L ((j+1)+1)=0 ∧
        nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1) ((j+1)+1)=
          carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((L+1)-((j+1)+2))))))))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 → U (j+2)=14 → j+4<W)) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 → U (j+2)=14 →
      ∃ exit, j+3≤exit ∧ exit+1<V ∧ exit+2<W ∧ U (exit+1)≠9 ∧
      OneEightLow111ExitPorts P U W L exit ∧ AncestorPhase A V (exit+1) ∧
      (∀ k, j+3≤k → k≤exit →
        OneEightLow111CompleteState A P U V W L k ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+3+1))) ∧
      (∀ k, j+3≤k → k<exit → OneEightLow111NineStep P U W L k))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 → U (j+2)=14 →
        ∃ exit, (j+3≤exit ∧ exit+1<V ∧ exit+2<W ∧ U (exit+1)≠9 ∧
      OneEightLow111ExitPorts P U W L exit ∧ AncestorPhase A V (exit+1) ∧
      (∀ k, j+3≤k → k≤exit →
        OneEightLow111CompleteState A P U V W L k ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+3+1))) ∧
      (∀ k, j+3≤k → k<exit → OneEightLow111NineStep P U W L k)) ∧
          (U (exit+1)=0 → LowerHeadTenReturn P U W (exit+1)))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 → U (j+2)=14 →
        ∃ exit, ((j+3≤exit ∧ exit+1<V ∧ exit+2<W ∧ U (exit+1)≠9 ∧
      OneEightLow111ExitPorts P U W L exit ∧ AncestorPhase A V (exit+1) ∧
      (∀ k, j+3≤k → k≤exit →
        OneEightLow111CompleteState A P U V W L k ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+3+1))) ∧
      (∀ k, j+3≤k → k<exit → OneEightLow111NineStep P U W L k)) ∧
          (U (exit+1)=0 → LowerHeadTenReturn P U W (exit+1))) ∧
          ((U (exit+1)=0 ∨ U (exit+1)=1) → HeadTenPositiveFirstExit P U W (exit+1)))) := by
  have previous := P196.Research.OneEightLow111LowerReturn.same_complete_phase_b_low111_zero_lower_return
    A P U V W L i hA hP hU hT hR hQ hB hWV hLW hGrowA hGrowP hAP hPU hP0 hcU hcT hcR hcQ hcB hcC hsmall hPhase hBoundary hFuture
  refine ⟨previous,?_⟩
  obtain ⟨j,witness⟩ := previous.2
  refine ⟨j,witness,?_⟩
  intro phaseB firstFourteen secondFourteen
  obtain ⟨exit,exitData⟩ := witness.2 phaseB firstFourteen secondFourteen
  refine ⟨exit,exitData,?_⟩
  intro value
  exact same_low111_zero_one_finite_positive_return
    P U W L exit hP hGrowP hPU hP0 exitData.1.2.2.2.2.1 value

end P196.Research.HeadTenTransientPositiveReturn
