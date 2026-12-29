import OneEightLow111SmallSurvivorSuccessor

namespace P196.Research.OneEightLow111FiveThirteenNineSuccessor
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.NineMatchedAncestorPorts
open P196.Research.ActualAncestorPhaseClosure
open P196.Research.OneEightLow111SmallSurvivorSuccessor
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

/- SOURCE_ONLY_UNCOMPILED.
   Original Q5/Q13 followed by U9 has SAME matched base8/base7.
   Low011 and incoming reflected011 force T/R18/18, Q17/18,
   then a matched-small or actual lower successor. Every stated
   endpoint retains actual carries; no canonical return is claimed. -/

private theorem row_bit (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i ≤ N) : carry X i ≤ 1 :=
  carry_bounded X N hX.2.2.1 i hi

private theorem row_high (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i < N) :
    carry X (N - i) = (X i + carry X (N - (i + 1))) / 10 := by
  have hind : N - 1 - i = N - (i + 1) := by omega
  simpa only [hind] using (folded_carry_transition X N i hi hX.2.2.2.1).2

private theorem row_low (X : Nat → Nat) (i : Nat) :
    carry X (i + 1) = (X i + carry X i) / 10 := rfl

private theorem row_ng (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i < N) (hc : carry X N = 0) :
    nextColumns X N i = (X i + carry X i) % 10 +
      (X i + carry X (N - (i + 1))) % 10 := by
  have hind : N - 1 - i = N - (i + 1) := by omega
  simpa only [hind] using folded_emission_no_overflow X N i hi hX.2.2.2.1 hc

private theorem current_small_low110_scalar
    (u t r q a b c : Nat)
    (uChoices : u=7 ∨ u=8) (aBit : a≤1) (bBit : b≤1) (cBit : c≤1)
    (et : t=(u+1)%10+(u+a)%10)
    (er : r=(t+1)%10+(t+b)%10)
    (eq : q=r%10+(r+c)%10) :
    15≤t ∧ t≤18 ∧ 11≤r ∧ r≤18 ∧
    (u+1)/10=0 ∧ (t+1)/10=1 ∧ r/10=1 ∧
    q+54=8*u+4*a+2*b+c := by
  have aa : a=0 ∨ a=1 := by omega
  have bb : b=0 ∨ b=1 := by omega
  have cc : c=0 ∨ c=1 := by omega
  rcases uChoices with rfl | rfl <;>
    rcases aa with rfl | rfl <;> rcases bb with rfl | rfl <;>
    rcases cc with rfl | rfl <;> subst t r q <;> decide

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

private theorem low011_following_cut_bounds
    (u t r a b c x : Nat)
    (uLower : 6≤u) (aBit : a≤1) (bBit : b≤1) (cBit : c≤1)
    (uh : (u+a)/10=0) (th : (t+b)/10=1) (rh : (r+c)/10=x)
    (et : t=u%10+(u+a)%10)
    (er : r=(t+1)%10+(t+b)%10) :
    (x=0 → u≤7) ∧ (x=1 → 7≤u) := by
  have uSmall : u<10 := by omega
  have uaSmall : u+a<10 := by omega
  have tBalance : t=2*u+a := by
    rw [Nat.mod_eq_of_lt uSmall,Nat.mod_eq_of_lt uaSmall] at et
    omega
  have tLower : 12≤t := by omega
  have tUpper : t≤18 := by omega
  have firstDiv : (t+1)/10=1 := by omega
  have firstBalance := Nat.mod_add_div (t+1) 10
  have secondBalance := Nat.mod_add_div (t+b) 10
  rw [firstDiv] at firstBalance
  rw [th] at secondBalance
  have rBalance : r+20=2*t+1+b := by omega
  constructor
  · intro zero
    omega
  · intro one
    omega

def SevenEightNineLow011Entry
    (P U : Nat → Nat) (W L i base : Nat) : Prop :=
  let T := nextColumns U L
  let R := nextColumns T L
  i<W ∧ (base=7 ∨ base=8) ∧ Matched P W i base ∧ U i=9 ∧
    carry U i=0 ∧ carry T i=1 ∧ carry R i=1 ∧
    carry U (L-i)=0 ∧ carry T (L-i)=1 ∧ carry R (L-i)=1

def SevenEightNineNextPhase
    (P U : Nat → Nat) (W i base : Nat) : Prop :=
  let j := i+1
  (base=8 ∧
    ((∃ nextBase,nextBase≤1 ∧ Matched P W j nextBase ∧ U j=8+nextBase) ∨
     (LowerMismatch P W j ∧ U j=7))) ∨
  (base=7 ∧
    ((∃ nextBase,nextBase≤2 ∧ Matched P W j nextBase ∧ U j=7+nextBase) ∨
     (LowerMismatch P W j ∧ U j=6)))

def SevenEightNineSuccessorSupport
    (P U : Nat → Nat) (W L i base : Nat) : Prop :=
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let j := i+1
  let a := carry U (L-j)
  let b := carry T (L-j)
  let c := carry R (L-j)
  SevenEightNineLow011Entry P U W L i base ∧ j<W ∧
    T i=18 ∧ R i=18 ∧ a=0 ∧ b=1 ∧ c≤1 ∧
    Q i=17+c ∧ (Q i=17 ∨ Q i=18) ∧
    SmallLow011SelectedRows U L j ∧ 6≤U j ∧ U j≤9 ∧
    (Q i=17 → U j≤7) ∧ (Q i=18 → 7≤U j) ∧
    SevenEightNineNextPhase P U W i base

theorem same_seven_eight_nine_low011_successor
    (P U : Nat → Nat) (W L i base : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ s,s<W+1 → nextColumns P W s=U s) (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (state : SevenEightNineLow011Entry P U W L i base) :
    SevenEightNineSuccessorSupport P U W L i base := by
  have originalState := state
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let j := i+1
  let a := carry U (L-j)
  let b := carry T (L-j)
  let c := carry R (L-j)
  let d := carry U (L-(j+1))
  let e := carry T (L-(j+1))
  let f := carry R (L-(j+1))
  change Admissible L T at hT
  change Admissible L R at hR
  change carry T L=0 at hcT
  change carry R L=0 at hcR
  obtain ⟨inside,bases,matched,uNine,ul,tl,rl,uIncoming,_tIncoming,_rIncoming⟩ := state
  change carry T i=1 at tl
  change carry R i=1 at rl
  have iL : i<L := by omega
  have bBit : b≤1 := row_bit T L (L-j) hT (Nat.sub_le _ _)
  have cBit : c≤1 := row_bit R L (L-j) hR (Nat.sub_le _ _)
  have currentHighU : (U i+a)/10=0 := by
    have step := row_high U L i hU iL
    change carry U (L-i)=(U i+a)/10 at step
    rw [uIncoming] at step
    exact step.symm
  have aZero : a=0 := by omega
  have tEighteen : T i=18 := by
    have step := row_ng U L i hU iL hcU
    change T i=(U i+carry U i)%10+(U i+a)%10 at step
    simpa only [uNine,ul,aZero,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] using step
  have pBit := row_bit P W (W-i) hP (Nat.sub_le _ _)
  have pValue := matched.1
  have notHead : P i≠10 := by omega
  have room : j<W := room_after_nonhead P W i hP inside hP0 notHead
  have jL : j<L := by omega
  have nextULow : carry U j=0 := by
    have step := row_low U i
    change carry U j=(U i+carry U i)/10 at step
    simpa only [uNine,ul,Nat.reduceAdd,Nat.reduceDiv] using step
  have nextTLow : carry T j=1 := by
    have step := row_low T i
    change carry T j=(T i+carry T i)/10 at step
    simpa only [tEighteen,tl,Nat.reduceAdd,Nat.reduceDiv] using step
  have dBit : d≤1 := row_bit U L (L-(j+1)) hU (Nat.sub_le _ _)
  have eBit : e≤1 := row_bit T L (L-(j+1)) hT (Nat.sub_le _ _)
  have fBit : f≤1 := row_bit R L (L-(j+1)) hR (Nat.sub_le _ _)
  have highURow := row_high U L j hU jL
  have highTRow := row_high T L j hT jL
  have highRRow := row_high R L j hR jL
  change a=(U j+d)/10 at highURow
  change b=(T j+e)/10 at highTRow
  change c=(R j+f)/10 at highRRow
  have highUNext : (U j+d)/10=0 := by
    rw [aZero] at highURow
    exact highURow.symm
  have uUpper : U j≤9 := by omega
  have phase := (same_matched_ancestor_phase_step P U W i base
    hP room hGrowP hPU (by omega) matched).2
  change ((∃ nextBase,nextBase≤9 ∧ Matched P W j nextBase ∧ U j=base+nextBase) ∨
    (LowerMismatch P W j ∧ U j+1=base) ∨
    (UpperMismatch P W j ∧ U j=base+10)) at phase
  have uLower : 6≤U j := by
    rcases phase with ⟨nextBase,_bound,_nextMatched,emission⟩ |
      ⟨_lower,emission⟩ | ⟨_upper,emission⟩ <;> omega
  have nextT : T j=U j%10+(U j+d)%10 := by
    have step := row_ng U L j hU jL hcU
    change T j=(U j+carry U j)%10+(U j+d)%10 at step
    simpa only [nextULow,Nat.add_zero] using step
  have nextUSmall : U j<10 := by omega
  have nextSumSmall : U j+d<10 := by omega
  have nextTBalance : T j=2*U j+d := by
    have row := nextT
    rw [Nat.mod_eq_of_lt nextUSmall,Nat.mod_eq_of_lt nextSumSmall] at row
    omega
  have nextTLower : 12≤T j := by omega
  have bOne : b=1 := by omega
  have rEighteen : R i=18 := by
    have step := row_ng T L i hT iL hcT
    change R i=(T i+carry T i)%10+(T i+b)%10 at step
    simpa only [tEighteen,tl,bOne,Nat.reduceAdd,Nat.reduceMod] using step
  have qValue : Q i=17+c := by
    have step := row_ng R L i hR iL hcR
    change Q i=(R i+carry R i)%10+(R i+c)%10 at step
    have choices : c=0 ∨ c=1 := by omega
    rcases choices with zero | one
    · simpa only [rEighteen,rl,zero,Nat.reduceAdd,Nat.reduceMod] using step
    · simpa only [rEighteen,rl,one,Nat.reduceAdd,Nat.reduceMod] using step
  have qChoices : Q i=17 ∨ Q i=18 := by omega
  have nextRLow : carry R j=1 := by
    have step := row_low R i
    change carry R j=(R i+carry R i)/10 at step
    simpa only [rEighteen,rl,Nat.reduceAdd,Nat.reduceDiv] using step
  have nextR : R j=(T j+1)%10+(T j+e)%10 := by
    have step := row_ng T L j hT jL hcT
    change R j=(T j+carry T j)%10+(T j+e)%10 at step
    simpa only [nextTLow] using step
  have nextQ : Q j=(R j+1)%10+(R j+f)%10 := by
    have step := row_ng R L j hR jL hcR
    change Q j=(R j+carry R j)%10+(R j+f)%10 at step
    simpa only [nextRLow] using step
  have physical : SmallLow011SelectedRows U L j :=
    ⟨nextULow,nextTLow,nextRLow,dBit,eBit,fBit,
      nextT,nextR,nextQ,highURow,highTRow,highRRow⟩
  have highTNext : (T j+e)/10=1 := by
    rw [bOne] at highTRow
    exact highTRow.symm
  have cutBounds := low011_following_cut_bounds (U j) (T j) (R j) d e f c
    uLower dBit eBit fBit highUNext highTNext highRRow.symm nextT nextR
  have qSeventeen : Q i=17 → U j≤7 := by
    intro seventeen
    have cZero : c=0 := by omega
    exact cutBounds.1 cZero
  have qEighteen : Q i=18 → 7≤U j := by
    intro eighteen
    have cOne : c=1 := by omega
    exact cutBounds.2 cOne
  have nextPhase : SevenEightNineNextPhase P U W i base := by
    rcases bases with seven | eight
    · refine Or.inr ⟨seven,?_⟩
      rcases phase with ⟨nextBase,_bound,nextMatched,emission⟩ |
        ⟨nextLower,emission⟩ | ⟨_nextUpper,emission⟩
      · refine Or.inl ⟨nextBase,by omega,nextMatched,?_⟩
        simpa only [seven] using emission
      · exact Or.inr ⟨nextLower,
          Nat.add_right_cancel (show U j+1=6+1 from emission.trans seven)⟩
      · omega
    · refine Or.inl ⟨eight,?_⟩
      rcases phase with ⟨nextBase,_bound,nextMatched,emission⟩ |
        ⟨nextLower,emission⟩ | ⟨_nextUpper,emission⟩
      · refine Or.inl ⟨nextBase,by omega,nextMatched,?_⟩
        simpa only [eight] using emission
      · exact Or.inr ⟨nextLower,
          Nat.add_right_cancel (show U j+1=7+1 from emission.trans eight)⟩
      · omega
  exact ⟨originalState,room,tEighteen,rEighteen,aZero,bOne,cBit,qValue,
    qChoices,physical,uLower,uUpper,qSeventeen,qEighteen,nextPhase⟩

theorem same_small_low110_five_thirteen_nine_successor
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
      (nextColumns (nextColumns (nextColumns U L) L) L i=5 →
        U (i+1)=9 → SevenEightNineSuccessorSupport P U W L (i+1) 8) ∧
      (nextColumns (nextColumns (nextColumns U L) L) L i=13 →
        U (i+1)=9 → SevenEightNineSuccessorSupport P U W L (i+1) 7) := by
  have previous := same_small_low110_surviving_next_support
    P U W L i hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR state
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let j := i+1
  let a := carry U (L-j)
  let b := carry T (L-j)
  let c := carry R (L-j)
  change Admissible L T at hT
  change Admissible L R at hR
  change carry T L=0 at hcT
  change carry R L=0 at hcR
  have retained := previous
  obtain ⟨oldBase,data,room,rows,_q3,_q4,q5,_q8,_q12,q13,_q14⟩ := retained
  obtain ⟨inside,bases,_matched,uEmission,ul,tl,rl,_survivors⟩ := data
  change carry T i=1 at tl
  change carry R i=0 at rl
  have uChoices : U i=7 ∨ U i=8 := by omega
  have iL : i<L := by omega
  have aBit : a≤1 := row_bit U L (L-j) hU (Nat.sub_le _ _)
  have bBit : b≤1 := row_bit T L (L-j) hT (Nat.sub_le _ _)
  have cBit : c≤1 := row_bit R L (L-j) hR (Nat.sub_le _ _)
  have currentT : T i=(U i+1)%10+(U i+a)%10 := by
    have step := row_ng U L i hU iL hcU
    change T i=(U i+carry U i)%10+(U i+a)%10 at step
    simpa only [ul] using step
  have currentR : R i=(T i+1)%10+(T i+b)%10 := by
    have step := row_ng T L i hT iL hcT
    change R i=(T i+carry T i)%10+(T i+b)%10 at step
    simpa only [tl] using step
  have currentQ : Q i=R i%10+(R i+c)%10 := by
    have step := row_ng R L i hR iL hcR
    change Q i=(R i+carry R i)%10+(R i+c)%10 at step
    simpa only [rl,Nat.add_zero] using step
  obtain ⟨_tLower,_tUpper,_rLower,_rUpper,_uDiv,_tDiv,_rDiv,balance⟩ :=
    current_small_low110_scalar (U i) (T i) (R i) (Q i) a b c
      uChoices aBit bBit cBit currentT currentR currentQ
  obtain ⟨nextLowU,nextLowT,nextLowR,_restRows⟩ := rows
  change carry T j=1 at nextLowT
  change carry R j=1 at nextLowR
  have advance : ∀ returnedBase,
      ((Q i=5 ∧ returnedBase=8) ∨ (Q i=13 ∧ returnedBase=7)) →
      U j=9 → SevenEightNineSuccessorSupport P U W L j returnedBase := by
    intro returnedBase selected nine
    have reflected : a=0 ∧ b=1 ∧ c=1 := by omega
    have returnedChoices : returnedBase=7 ∨ returnedBase=8 := by omega
    have nextMatched : Matched P W j returnedBase := by
      rcases selected with ⟨five,eight⟩ | ⟨thirteen,seven⟩
      · have oldOne : oldBase=1 := by omega
        obtain ⟨nextBase,_lower,_upper,nextMatched,emission⟩ := q5 five
        change U j=oldBase+nextBase at emission
        have sameBase : nextBase=returnedBase := by omega
        simpa only [sameBase] using nextMatched
      · have oldTwo : oldBase=2 := by omega
        obtain ⟨nextBase,_lower,_upper,nextMatched,emission⟩ := q13 thirteen
        change U j=oldBase+nextBase at emission
        have sameBase : nextBase=returnedBase := by omega
        simpa only [sameBase] using nextMatched
    have inlet : SevenEightNineLow011Entry P U W L j returnedBase :=
      ⟨room,returnedChoices,nextMatched,nine,nextLowU,nextLowT,nextLowR,
        reflected.1,reflected.2.1,reflected.2.2⟩
    exact same_seven_eight_nine_low011_successor P U W L j returnedBase
      hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR inlet
  refine ⟨previous,?_,?_⟩
  · intro five nine
    change Q i=5 at five
    exact advance 8 (Or.inl ⟨five,rfl⟩) nine
  · intro thirteen nine
    change Q i=13 at thirteen
    exact advance 7 (Or.inr ⟨thirteen,rfl⟩) nine

#check same_seven_eight_nine_low011_successor
#print axioms same_seven_eight_nine_low011_successor
#check same_small_low110_five_thirteen_nine_successor
#print axioms same_small_low110_five_thirteen_nine_successor

end P196.Research.OneEightLow111FiveThirteenNineSuccessor
