import OneEightLow111ThirteenSevenContraction
import OneEightLow111ThirteenEightSuccessor
import OneEightLow111FiveThirteenNineSuccessor

namespace P196.Research.OneEightLow111ThirteenCompleteSuccessor
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.NineMatchedAncestorPorts
open P196.Research.ActualAncestorPhaseClosure
open P196.Research.OneEightLow111SmallSurvivorSuccessor
open P196.Research.OneEightLow111ThirteenSevenContraction
open P196.Research.OneEightLow111ThirteenEightSuccessor
open P196.Research.OneEightLow111FiveThirteenNineSuccessor
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

/- SOURCE_ONLY_UNCOMPILED.
   Complete SAME-original17 Q13 support by exact existing U7/U8/U9 suppliers.
   The new consequences decode the SAME matched base from the following Q
   band and classify its next phase, including Q0 and Q17 endpoints.
   No row enumeration, future premise, canonical reset or global196 claim.
   Supplier admission is tracked separately from this source-only composition. -/

private theorem survivor_thirteen_base (base : Nat)
    (survivor : SmallLow110Survivor base 13) : base=2 := by
  dsimp only [SmallLow110Survivor] at survivor
  omega

private theorem thirteen_next_u_cases (u base : Nat)
    (lower : 5≤base) (upper : base≤7) (emission : u=2+base) :
    u=7 ∨ u=8 ∨ u=9 := by
  omega

private theorem low_band_div (q : Nat) (bound : q≤5) : q/8=0 := by
  omega

private theorem middle_band_div (q : Nat) (lower : 9≤q) (upper : q≤13) :
    q/8=1 := by
  omega

private theorem high_band_div (q : Nat) (choices : q=17 ∨ q=18) :
    q/8=2 := by
  omega

private theorem seven_sum_small_base (u base : Nat)
    (emission : u=7+base) (upper : u≤7) : base=0 := by
  omega

private theorem six_not_at_least_seven (u : Nat)
    (six : u=6) (lower : 7≤u) : False := by
  omega

private theorem two_at_most_nine (base : Nat) (bound : base≤2) :
    base≤9 := by
  omega

def Q13FollowingValue (q : Nat) : Prop :=
  q≤5 ∨ (9≤q ∧ q≤13) ∨ (q=17 ∨ q=18)

def Q13MatchedNextCase (q base : Nat) : Prop :=
  FiveSevenMatchedNextCase q base ∨
  SixEightMatchedNextCase q base ∨
  (q=17 ∧ base=0) ∨ (q=18 ∧ base≤2)

def Q13NextPhase (P U : Nat → Nat) (W L i : Nat) : Prop :=
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let j := i+1
  (∃ nextBase,nextBase≤9 ∧ Matched P W j nextBase ∧
    U j=(5+Q i/8)+nextBase ∧ Q13MatchedNextCase (Q i) nextBase) ∨
  (LowerMismatch P W j ∧
    (((Q i=0 ∨ Q i=1) ∧ U j=4) ∨
     (Q i=9 ∧ U j=5) ∨ (Q i=17 ∧ U j=6))) ∨
  (UpperMismatch P W j ∧
    ((Q i=5 ∧ U j=15) ∨ (Q i=13 ∧ U j=16)))

def Q13ExistingBranchSupport
    (P U : Nat → Nat) (W L i : Nat) : Prop :=
  (U i=7 ∧ FiveSevenContractionSupport P U W L i) ∨
  (U i=8 ∧ SixEightSuccessorSupport P U W L i) ∨
  (U i=9 ∧ SevenEightNineSuccessorSupport P U W L i 7)

def Q13BranchConsequences
    (P U : Nat → Nat) (W L i : Nat) : Prop :=
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let j := i+1
  j<W ∧ SmallLow011SelectedRows U L j ∧ Q13FollowingValue (Q i) ∧
    U i=7+Q i/8 ∧ Matched P W i (5+Q i/8) ∧
    4≤U j ∧ U j≤16 ∧ Q13NextPhase P U W L i

private theorem seven_existing_consequences
    (P U : Nat → Nat) (W L i : Nat)
    (support : FiveSevenContractionSupport P U W L i) :
    Q13BranchConsequences P U W L i := by
  let Q := nextColumns (nextColumns (nextColumns U L) L) L
  let j := i+1
  obtain ⟨entry,room,_currentRows,_highU,_highT,_highR,
    _tValue,_rValue,_qBalance,qUpper,rows,uLower,uUpper,phase⟩ := support
  have matchedFive := entry.2.1
  have uSeven := entry.2.2.1
  change Q i≤5 at qUpper
  have qDiv :
      nextColumns (nextColumns (nextColumns U L) L) L i/8=0 :=
    low_band_div (Q i) qUpper
  have nextPhase : Q13NextPhase P U W L i := by
    change ((∃ nextBase,nextBase≤9 ∧ Matched P W j nextBase ∧
      U j=5+nextBase ∧ FiveSevenMatchedNextCase (Q i) nextBase) ∨
      ((Q i=0 ∨ Q i=1) ∧ LowerMismatch P W j ∧ U j=4) ∨
      (Q i=5 ∧ UpperMismatch P W j ∧ U j=15)) at phase
    rcases phase with ⟨nextBase,bound,matched,emission,selected⟩ |
      ⟨qCases,lower,four⟩ | ⟨qFive,upper,fifteen⟩
    · refine Or.inl ⟨nextBase,bound,matched,?_,Or.inl selected⟩
      simpa only [qDiv,Nat.add_zero] using emission
    · exact Or.inr (Or.inl ⟨lower,Or.inl ⟨qCases,four⟩⟩)
    · exact Or.inr (Or.inr ⟨upper,Or.inl ⟨qFive,fifteen⟩⟩)
  refine ⟨room,rows,Or.inl qUpper,?_,?_,uLower,
    Nat.le_trans uUpper (by decide),nextPhase⟩
  · simpa only [qDiv,Nat.add_zero] using uSeven
  · simpa only [qDiv,Nat.add_zero] using matchedFive

private theorem eight_existing_consequences
    (P U : Nat → Nat) (W L i : Nat)
    (support : SixEightSuccessorSupport P U W L i) :
    Q13BranchConsequences P U W L i := by
  let Q := nextColumns (nextColumns (nextColumns U L) L) L
  let j := i+1
  obtain ⟨entry,room,_currentRows,_highU,_highT,_highR,
    _tValue,_rValue,_qValue,qLower,qUpper,rows,uLower,uUpper,phase⟩ := support
  have matchedSix := entry.2.1
  have uEight := entry.2.2.1
  change 9≤Q i at qLower
  change Q i≤13 at qUpper
  have qDiv :
      nextColumns (nextColumns (nextColumns U L) L) L i/8=1 :=
    middle_band_div (Q i) qLower qUpper
  have nextPhase : Q13NextPhase P U W L i := by
    change ((∃ nextBase,nextBase≤9 ∧ Matched P W j nextBase ∧
      U j=6+nextBase ∧ SixEightMatchedNextCase (Q i) nextBase) ∨
      (Q i=9 ∧ LowerMismatch P W j ∧ U j=5) ∨
      (Q i=13 ∧ UpperMismatch P W j ∧ U j=16)) at phase
    rcases phase with ⟨nextBase,bound,matched,emission,selected⟩ |
      ⟨qNine,lower,five⟩ | ⟨qThirteen,upper,sixteen⟩
    · refine Or.inl ⟨nextBase,bound,matched,?_,Or.inr (Or.inl selected)⟩
      simpa only [qDiv,Nat.reduceAdd] using emission
    · exact Or.inr (Or.inl ⟨lower,Or.inr (Or.inl ⟨qNine,five⟩)⟩)
    · exact Or.inr (Or.inr ⟨upper,Or.inr ⟨qThirteen,sixteen⟩⟩)
  refine ⟨room,rows,Or.inr (Or.inl ⟨qLower,qUpper⟩),?_,?_,
    Nat.le_trans (by decide) uLower,uUpper,nextPhase⟩
  · simpa only [qDiv,Nat.reduceAdd] using uEight
  · simpa only [qDiv,Nat.reduceAdd] using matchedSix

private theorem nine_existing_consequences
    (P U : Nat → Nat) (W L i : Nat)
    (support : SevenEightNineSuccessorSupport P U W L i 7) :
    Q13BranchConsequences P U W L i := by
  let Q := nextColumns (nextColumns (nextColumns U L) L) L
  let j := i+1
  obtain ⟨entry,room,_tValue,_rValue,_aZero,_bOne,_cBit,_qValue,
    qChoices,rows,uLower,uUpper,qSeventeen,qEighteen,phase⟩ := support
  have matchedSeven := entry.2.2.1
  have uNine := entry.2.2.2.1
  change Q i=17 ∨ Q i=18 at qChoices
  change Q i=17 → U j≤7 at qSeventeen
  change Q i=18 → 7≤U j at qEighteen
  have qDiv :
      nextColumns (nextColumns (nextColumns U L) L) L i/8=2 :=
    high_band_div (Q i) qChoices
  have nextPhase : Q13NextPhase P U W L i := by
    change ((7=8 ∧
      ((∃ nextBase,nextBase≤1 ∧ Matched P W j nextBase ∧ U j=8+nextBase) ∨
       (LowerMismatch P W j ∧ U j=7))) ∨
      (7=7 ∧
      ((∃ nextBase,nextBase≤2 ∧ Matched P W j nextBase ∧ U j=7+nextBase) ∨
       (LowerMismatch P W j ∧ U j=6)))) at phase
    rcases phase with ⟨impossible,_unused⟩ | ⟨_seven,selectedPhase⟩
    · exact False.elim ((by decide : (7:Nat)≠8) impossible)
    · rcases selectedPhase with ⟨nextBase,bound,matched,emission⟩ | ⟨lower,six⟩
      · have selected : Q13MatchedNextCase (Q i) nextBase := by
          rcases qChoices with seventeen | eighteen
          · have zero := seven_sum_small_base (U j) nextBase emission
              (qSeventeen seventeen)
            exact Or.inr (Or.inr (Or.inl ⟨seventeen,zero⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨eighteen,bound⟩))
        refine Or.inl ⟨nextBase,two_at_most_nine nextBase bound,matched,?_,selected⟩
        simpa only [qDiv,Nat.reduceAdd] using emission
      · have seventeen : Q i=17 := by
          rcases qChoices with seventeen | eighteen
          · exact seventeen
          · exact False.elim (six_not_at_least_seven (U j) six
              (qEighteen eighteen))
        exact Or.inr (Or.inl ⟨lower,Or.inr (Or.inr ⟨seventeen,six⟩)⟩)
  refine ⟨room,rows,Or.inr (Or.inr qChoices),?_,?_,
    Nat.le_trans (by decide) uLower,Nat.le_trans uUpper (by decide),nextPhase⟩
  · simpa only [qDiv,Nat.reduceAdd] using uNine
  · simpa only [qDiv,Nat.reduceAdd] using matchedSeven

private theorem existing_branch_consequences
    (P U : Nat → Nat) (W L i : Nat)
    (branches : Q13ExistingBranchSupport P U W L i) :
    Q13BranchConsequences P U W L i := by
  rcases branches with ⟨_seven,support⟩ | ⟨_eight,support⟩ | ⟨_nine,support⟩
  · exact seven_existing_consequences P U W L i support
  · exact eight_existing_consequences P U W L i support
  · exact nine_existing_consequences P U W L i support

private theorem selected_matched_not_zero (q base : Nat)
    (selected : Q13MatchedNextCase q base) (zero : q=0) : False := by
  dsimp only [Q13MatchedNextCase,FiveSevenMatchedNextCase,
    SixEightMatchedNextCase] at selected
  omega

private theorem selected_matched_seventeen (q base : Nat)
    (selected : Q13MatchedNextCase q base) (seventeen : q=17) : base=0 := by
  dsimp only [Q13MatchedNextCase,FiveSevenMatchedNextCase,
    SixEightMatchedNextCase] at selected
  omega

private theorem zero_lower_value (q u : Nat)
    (selected : ((q=0 ∨ q=1) ∧ u=4) ∨ (q=9 ∧ u=5) ∨ (q=17 ∧ u=6))
    (zero : q=0) : u=4 := by
  omega

private theorem seventeen_lower_value (q u : Nat)
    (selected : ((q=0 ∨ q=1) ∧ u=4) ∨ (q=9 ∧ u=5) ∨ (q=17 ∧ u=6))
    (seventeen : q=17) : u=6 := by
  omega

private theorem zero_or_seventeen_not_upper (q u : Nat)
    (selected : (q=5 ∧ u=15) ∨ (q=13 ∧ u=16))
    (value : q=0 ∨ q=17) : False := by
  omega

private theorem zero_existing_endpoint
    (P U : Nat → Nat) (W L i : Nat)
    (phase : Q13NextPhase P U W L i)
    (zero : nextColumns (nextColumns (nextColumns U L) L) L i=0) :
    LowerMismatch P W (i+1) ∧ U (i+1)=4 := by
  let Q := nextColumns (nextColumns (nextColumns U L) L) L
  change Q i=0 at zero
  rcases phase with ⟨nextBase,_bound,_matched,_emission,selected⟩ |
    ⟨lower,selected⟩ | ⟨_upper,selected⟩
  · exact False.elim (selected_matched_not_zero (Q i) nextBase selected zero)
  · exact ⟨lower,zero_lower_value (Q i) (U (i+1)) selected zero⟩
  · exact False.elim (zero_or_seventeen_not_upper (Q i) (U (i+1))
      selected (Or.inl zero))

private theorem seventeen_existing_endpoint
    (P U : Nat → Nat) (W L i : Nat)
    (phase : Q13NextPhase P U W L i)
    (seventeen : nextColumns (nextColumns (nextColumns U L) L) L i=17) :
    (Matched P W (i+1) 0 ∧ U (i+1)=7) ∨
    (LowerMismatch P W (i+1) ∧ U (i+1)=6) := by
  let Q := nextColumns (nextColumns (nextColumns U L) L) L
  rcases phase with ⟨nextBase,_bound,matched,emission,selected⟩ |
    ⟨lower,selected⟩ | ⟨_upper,selected⟩
  · have zero := selected_matched_seventeen (Q i) nextBase selected seventeen
    have matchedZero : Matched P W (i+1) 0 := by
      simpa only [zero] using matched
    have seven : U (i+1)=7 := by
      simpa only [seventeen,zero,Nat.reduceDiv,Nat.reduceAdd,Nat.add_zero]
        using emission
    exact Or.inl ⟨matchedZero,seven⟩
  · exact Or.inr ⟨lower,seventeen_lower_value (Q i) (U (i+1)) selected seventeen⟩
  · exact False.elim (zero_or_seventeen_not_upper (Q i) (U (i+1))
      selected (Or.inr seventeen))

def Q13CompleteSuccessorSupport
    (P U : Nat → Nat) (W L i : Nat) : Prop :=
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let j := i+1
  let k := j+1
  SmallLow110SurvivingAt P U W L i 2 ∧ j<W ∧
    SmallLow011SelectedRows U L j ∧ Q13ExistingBranchSupport P U W L j ∧
    Q13BranchConsequences P U W L j ∧
    (Q j=0 → LowerMismatch P W k ∧ U k=4) ∧
    (Q j=17 →
      (Matched P W k 0 ∧ U k=7) ∨ (LowerMismatch P W k ∧ U k=6))

theorem same_small_low110_thirteen_complete_successor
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
      (nextColumns (nextColumns (nextColumns U L) L) L i=13 →
        Q13CompleteSuccessorSupport P U W L i) := by
  have sevenResult := same_small_low110_thirteen_seven_contraction
    P U W L i hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR state
  have eightResult := same_small_low110_thirteen_eight_successor
    P U W L i hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR state
  have nineResult := same_small_low110_five_thirteen_nine_successor
    P U W L i hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR state
  have previous := sevenResult.1
  refine ⟨previous,?_⟩
  intro qThirteen
  let Q := nextColumns (nextColumns (nextColumns U L) L) L
  let j := i+1
  change Q i=13 at qThirteen
  have retained := previous
  obtain ⟨base,data,room,rows,_q3,_q4,_q5,_q8,_q12,q13,_q14⟩ := retained
  have originalData := data
  obtain ⟨_inside,_bases,_matched,_emission,_ul,_tl,_rl,survivor⟩ := data
  change SmallLow110Survivor base (Q i) at survivor
  have survivor13 : SmallLow110Survivor base 13 := by
    simpa only [qThirteen] using survivor
  have baseTwo : base=2 := survivor_thirteen_base base survivor13
  have originalTwo : SmallLow110SurvivingAt P U W L i 2 := by
    simpa only [baseTwo] using originalData
  obtain ⟨returnedBase,lower,upper,_nextMatched,emission⟩ := q13 qThirteen
  change U j=base+returnedBase at emission
  have sumValue : U j=2+returnedBase :=
    emission.trans (congrArg (fun z : Nat => z+returnedBase) baseTwo)
  have choices := thirteen_next_u_cases (U j) returnedBase lower upper sumValue
  have branches : Q13ExistingBranchSupport P U W L j := by
    rcases choices with seven | eight | nine
    · exact Or.inl ⟨seven,sevenResult.2 qThirteen seven⟩
    · exact Or.inr (Or.inl ⟨eight,eightResult.2 qThirteen eight⟩)
    · exact Or.inr (Or.inr ⟨nine,nineResult.2.2 qThirteen nine⟩)
  have consequences := existing_branch_consequences P U W L j branches
  have nextPhase := consequences.2.2.2.2.2.2.2
  exact ⟨originalTwo,room,rows,branches,consequences,
    zero_existing_endpoint P U W L j nextPhase,
    seventeen_existing_endpoint P U W L j nextPhase⟩

#check same_small_low110_thirteen_complete_successor
#print axioms same_small_low110_thirteen_complete_successor

end P196.Research.OneEightLow111ThirteenCompleteSuccessor
