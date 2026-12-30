import OneEightLow111SmallSevenLowerFour
import OneEightLow111SmallFourFiniteExit
import OneEightLow111FourMiddleSuccessor

namespace P196.Research.OneEightLow111FourCompleteSuccessor
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.NineMatchedAncestorPorts
open P196.Research.ActualAncestorPhaseClosure
open P196.Research.OneEightLow111SmallSurvivorSuccessor
open P196.Research.OneEightLow111SmallSevenLowerFour
open P196.Research.OneEightLow111SmallFourFiniteExit
open P196.Research.OneEightLow111FourMiddleSuccessor
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

/- SOURCE_ONLY_UNCOMPILED.
   Exhaustive original-Q4 successor composition on the SAME P, U, W, L, i.
   The accepted232 narrowing and accepted231 finite exit are reused.
   The reviewed240 middle successor is still a source-only dependency.
   All original228 conclusions and every retained middle Lower/Upper case remain.
   No provider proof, finite-existence proof, or scalar row classification is repeated. -/

private theorem narrowed_base_cases (base : Nat)
    (lower : 3≤base) (upper : base≤5) :
    base=3 ∨ base=4 ∨ base=5 := by
  omega

private theorem four_route_selected_three (q small : Nat)
    (four : q=4)
    (route : (q=4 ∧ small=3) ∨ (q=12 ∧ small=2)) :
    small=3 := by
  omega

def FourCompleteSuccessor
    (P U : Nat → Nat) (W L i : Nat) : Prop :=
  let j := i+1
  SmallMatchedNextRange P U W j 1 3 5 ∧
    ((Matched P W j 3 ∧ U j=4 ∧ SmallFourFiniteSupport P U W L j 3) ∨
     (Matched P W j 4 ∧ U j=5 ∧ FourMiddleSupport P U W L j 4) ∨
     (Matched P W j 5 ∧ U j=6 ∧ FourMiddleSupport P U W L j 5))

theorem same_small_low110_four_complete_successor
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ s,s<W+1 → nextColumns P W s=U s) (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (state : SmallLow110SurvivingEntry P U W L i) :
    SmallLow110NextSupport P U W L i ∧
      (nextColumns (nextColumns (nextColumns U L) L) L i=4 →
        FourCompleteSuccessor P U W L i) := by
  have narrowing := same_small_low110_seven_reduction
    P U W L i hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR state
  refine ⟨narrowing.1,?_⟩
  intro qFour
  have narrowed := narrowing.2.1 qFour
  have retained := narrowing.1
  obtain ⟨_oldBase,_oldData,room,rows,_otherParent⟩ := retained
  obtain ⟨lowU,lowT,lowR,_otherRows⟩ := rows
  dsimp only [FourCompleteSuccessor]
  refine ⟨narrowed,?_⟩
  obtain ⟨selectedBase,lower,upper,matched,emission⟩ := narrowed
  rcases narrowed_base_cases selectedBase lower upper with three | four | five
  · subst selectedBase
    have uFour : U (i+1)=4 := by
      simpa only [Nat.reduceAdd] using emission
    have finiteRoute := same_small_low110_four_finite_high_exit
      P U W L i hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR state
    obtain ⟨small,route,finite⟩ := finiteRoute.2 (Or.inl qFour) uFour
    have smallThree := four_route_selected_three
      (nextColumns (nextColumns (nextColumns U L) L) L i) small qFour route
    subst small
    exact Or.inl ⟨matched,uFour,finite⟩
  · subst selectedBase
    have uFive : U (i+1)=5 := by
      simpa only [Nat.reduceAdd] using emission
    have inlet : FourMiddleLow011Entry P U W L (i+1) 4 :=
      ⟨room,Or.inl rfl,matched,uFive,lowU,lowT,lowR⟩
    have middle := same_four_middle_low011_support P U W L (i+1) 4
      hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR inlet
    exact Or.inr (Or.inl ⟨matched,uFive,middle⟩)
  · subst selectedBase
    have uSix : U (i+1)=6 := by
      simpa only [Nat.reduceAdd] using emission
    have inlet : FourMiddleLow011Entry P U W L (i+1) 5 :=
      ⟨room,Or.inr rfl,matched,uSix,lowU,lowT,lowR⟩
    have middle := same_four_middle_low011_support P U W L (i+1) 5
      hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR inlet
    exact Or.inr (Or.inr ⟨matched,uSix,middle⟩)

#check same_small_low110_four_complete_successor
#print axioms same_small_low110_four_complete_successor

end P196.Research.OneEightLow111FourCompleteSuccessor
