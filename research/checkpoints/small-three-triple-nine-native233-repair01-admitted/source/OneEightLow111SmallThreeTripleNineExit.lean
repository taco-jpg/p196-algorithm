import OneEightLow111SmallSurvivorSuccessor

namespace P196.Research.OneEightLow111SmallThreeTripleNineExit
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.NineMatchedAncestorPorts
open P196.Research.ActualAncestorPhaseClosure
open P196.Research.OneEightLow111SmallSurvivorSuccessor
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

/- SOURCE_ONLY_UNCOMPILED.
   Q3/following-U4 retains Q0 or15/16/17/18. The Q0 route has a
   SAME first high exit, possibly immediately. Later nine rows are
   low011 triple-nine and alternate matched3/6. No canonical reset. -/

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

private theorem low011_high101_range
    (u t r q a b c : Nat)
    (aBit : a≤1) (bBit : b≤1) (cBit : c≤1)
    (uh : (u+a)/10=1) (th : (t+b)/10=0) (rh : (r+c)/10=1)
    (et : t=u%10+(u+a)%10)
    (er : r=(t+1)%10+(t+b)%10)
    (eq : q=(r+1)%10+(r+c)%10) :
    (u=9 ∧ t=9 ∧ r=9 ∧ q=0 ∧ a=1 ∧ b=0 ∧ c=1) ∨
      (12≤u ∧ u≤14) := by
  have uLower : 9≤u := by omega
  by_cases nine : u=9
  · have aOne : a=1 := by omega
    have tNine : t=9 := by
      simpa only [nine,aOne,Nat.reduceAdd,Nat.reduceMod] using et
    have bZero : b=0 := by omega
    have rNine : r=9 := by
      simpa only [tNine,bZero,Nat.reduceAdd,Nat.reduceMod] using er
    have cOne : c=1 := by omega
    have qZero : q=0 := by
      simpa only [rNine,cOne,Nat.reduceAdd,Nat.reduceMod] using eq
    exact Or.inl ⟨nine,tNine,rNine,qZero,aOne,bZero,cOne⟩
  · have uDiv : u/10=1 := by omega
    have firstBalance := Nat.mod_add_div u 10
    have secondBalance := Nat.mod_add_div (u+a) 10
    rw [uDiv] at firstBalance
    rw [uh] at secondBalance
    have tBalance : t+20=2*u+a := by omega
    have tSmall : t<10 := by omega
    have upper : u≤14 := by omega
    have lower : 12≤u := by
      by_cases tNine : t=9
      · omega
      · have tlSmall : t+1<10 := by omega
        have trSmall : t+b<10 := by omega
        have rBalance : r=2*t+1+b := by
          rw [Nat.mod_eq_of_lt tlSmall,Nat.mod_eq_of_lt trSmall] at er
          omega
        omega
    exact Or.inr ⟨lower,upper⟩

private theorem four_low011_high01_choices
    (t r q a b c : Nat)
    (aBit : a≤1) (bBit : b≤1) (cBit : c≤1)
    (th : (t+b)/10=0) (rh : (r+c)/10=1)
    (et : t=4%10+(4+a)%10)
    (er : r=(t+1)%10+(t+b)%10)
    (eq : q=(r+1)%10+(r+c)%10) :
    (q=0 ∨ q=15 ∨ q=16 ∨ q=17 ∨ q=18) ∧
      (q=0 → t=9 ∧ r=9 ∧ a=1 ∧ b=0 ∧ c=1) := by
  have alternatives : a=0 ∨ a=1 := by omega
  rcases alternatives with aZero | aOne
  · have tEight : t=8 := by
      simpa only [aZero,Nat.reduceAdd,Nat.reduceMod] using et
    have smallB : 8+b<10 := by omega
    have rValue : r=17+b := by
      have row := er
      rw [tEight] at row
      simp only [Nat.reduceAdd,Nat.reduceMod,Nat.mod_eq_of_lt smallB] at row
      omega
    have firstDiv : (r+1)/10=1 := by omega
    have firstBalance := Nat.mod_add_div (r+1) 10
    have secondBalance := Nat.mod_add_div (r+c) 10
    rw [firstDiv] at firstBalance
    rw [rh] at secondBalance
    have qValue : q=15+2*b+c := by omega
    refine ⟨by omega,?_⟩
    intro zero
    omega
  · have tNine : t=9 := by
      simpa only [aOne,Nat.reduceAdd,Nat.reduceMod] using et
    have bZero : b=0 := by omega
    have rNine : r=9 := by
      simpa only [tNine,bZero,Nat.reduceAdd,Nat.reduceMod] using er
    have cOne : c=1 := by omega
    have qZero : q=0 := by
      simpa only [rNine,cOne,Nat.reduceAdd,Nat.reduceMod] using eq
    exact ⟨Or.inl qZero,fun _ => ⟨tNine,rNine,aOne,bZero,cOne⟩⟩

def ThreeSixRunState (P U : Nat → Nat) (W L i : Nat) : Prop :=
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  i<W ∧ (∃ base,(base=3 ∨ base=6) ∧ Matched P W i base) ∧
    (U i=4 ∨ U i=9) ∧ T i=9 ∧ R i=9 ∧
    carry U i=0 ∧ carry T i=1 ∧ carry R i=1 ∧
    carry U (L-(i+1))=1 ∧ carry T (L-(i+1))=0 ∧
    carry R (L-(i+1))=1 ∧ Q i=0

def ThreeSixNineEdge (P : Nat → Nat) (W i : Nat) : Prop :=
  ∃ base nextBase,(base=3 ∨ base=6) ∧ base+nextBase=9 ∧
    Matched P W i base ∧ Matched P W (i+1) nextBase

def ThreeSixHighExit (P U : Nat → Nat) (W L i : Nat) : Prop :=
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let j := i+1
  let a := carry U (L-(j+1))
  let b := carry T (L-(j+1))
  let c := carry R (L-(j+1))
  j+1<W ∧
  ∃ base,(base=3 ∨ base=6) ∧ Matched P W i base ∧
    12≤U j ∧ U j≤14 ∧
    carry U j=0 ∧ carry T j=1 ∧ carry R j=1 ∧
    carry U (L-j)=1 ∧ carry T (L-j)=0 ∧ carry R (L-j)=1 ∧
    a≤1 ∧ b≤1 ∧ c≤1 ∧
    T j=U j%10+(U j+a)%10 ∧
    R j=(T j+1)%10+(T j+b)%10 ∧
    Q j=(R j+1)%10+(R j+c)%10 ∧
    (U j+a)/10=1 ∧ (T j+b)/10=0 ∧ (R j+c)/10=1 ∧
    ((base=3 ∧
       ((Matched P W j 9 ∧ U j=12) ∨
        (UpperMismatch P W j ∧ U j=13))) ∨
     (base=6 ∧ ∃ nextBase,6≤nextBase ∧ nextBase≤8 ∧
       Matched P W j nextBase ∧ U j=6+nextBase))

def ThreeSixFirstHighExit (P U : Nat → Nat) (W L start : Nat) : Prop :=
  ∃ finish,start≤finish ∧ finish+2<W ∧
    (∀ s,start≤s → s≤finish → ThreeSixRunState P U W L s) ∧
    (∀ s,start<s → s≤finish → U s=9) ∧
    (∀ s,start≤s → s<finish → ThreeSixNineEdge P W s) ∧
    ThreeSixHighExit P U W L finish

def FourMatchedThreeLow011Entry
    (P U : Nat → Nat) (W L i : Nat) : Prop :=
  let T := nextColumns U L
  let R := nextColumns T L
  i<W ∧ Matched P W i 3 ∧ U i=4 ∧
    carry U i=0 ∧ carry T i=1 ∧ carry R i=1 ∧
    carry T (L-i)=0 ∧ carry R (L-i)=1

def FourMatchedThreeZeroOrHighSupport
    (P U : Nat → Nat) (W L i : Nat) : Prop :=
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let a := carry U (L-(i+1))
  let b := carry T (L-(i+1))
  let c := carry R (L-(i+1))
  FourMatchedThreeLow011Entry P U W L i ∧ carry U (L-i)=0 ∧
    a≤1 ∧ b≤1 ∧ c≤1 ∧
    T i=4%10+(4+a)%10 ∧
    R i=(T i+1)%10+(T i+b)%10 ∧
    Q i=(R i+1)%10+(R i+c)%10 ∧
    (T i+b)/10=0 ∧ (R i+c)/10=1 ∧
    (Q i=0 ∨ Q i=15 ∨ Q i=16 ∨ Q i=17 ∨ Q i=18) ∧
    (Q i=0 → T i=9 ∧ R i=9 ∧ a=1 ∧ b=0 ∧ c=1 ∧
      ThreeSixFirstHighExit P U W L i)

private theorem three_six_complement_scalar (base nextBase : Nat)
    (choices : base=3 ∨ base=6) (sum : base+nextBase=9) :
    nextBase=3 ∨ nextBase=6 := by
  rcases choices with h | h
  · right
    omega
  · left
    omega

private theorem three_six_run_step
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ s,s<W+1 → nextColumns P W s=U s) (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (state : ThreeSixRunState P U W L i) :
    (U (i+1)=9 ∧ ThreeSixRunState P U W L (i+1) ∧ ThreeSixNineEdge P W i) ∨
      ThreeSixHighExit P U W L i := by
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let j := i+1
  let a := carry U (L-(j+1))
  let b := carry T (L-(j+1))
  let c := carry R (L-(j+1))
  change Admissible L T at hT
  change Admissible L R at hR
  change carry T L=0 at hcT
  change carry R L=0 at hcR
  obtain ⟨inside,selected,uChoices,tNine,rNine,ul,tl,rl,uh,th,rh,_qCurrent⟩ := state
  obtain ⟨base,baseChoices,matched⟩ := selected
  change T i=9 at tNine
  change R i=9 at rNine
  change carry T i=1 at tl
  change carry R i=1 at rl
  change carry U (L-j)=1 at uh
  change carry T (L-j)=0 at th
  change carry R (L-j)=1 at rh
  have pBit := row_bit P W (W-i) hP (Nat.sub_le _ _)
  have pValue := matched.1
  have notHead : P i≠10 := by omega
  have room : j<W := room_after_nonhead P W i hP inside hP0 notHead
  have jL : j<L := by omega
  have aBit : a≤1 := row_bit U L (L-(j+1)) hU (Nat.sub_le _ _)
  have bBit : b≤1 := row_bit T L (L-(j+1)) hT (Nat.sub_le _ _)
  have cBit : c≤1 := row_bit R L (L-(j+1)) hR (Nat.sub_le _ _)
  have nextULow : carry U j=0 := by
    rcases uChoices with four | nine
    · simpa only [four,ul,Nat.reduceAdd,Nat.reduceDiv] using row_low U i
    · simpa only [nine,ul,Nat.reduceAdd,Nat.reduceDiv] using row_low U i
  have nextTLow : carry T j=1 := by
    simpa only [tNine,tl,Nat.reduceAdd,Nat.reduceDiv] using row_low T i
  have nextRLow : carry R j=1 := by
    simpa only [rNine,rl,Nat.reduceAdd,Nat.reduceDiv] using row_low R i
  have highU : (U j+a)/10=1 := by
    have step := row_high U L j hU jL
    change carry U (L-j)=(U j+a)/10 at step
    rw [uh] at step
    exact step.symm
  have highT : (T j+b)/10=0 := by
    have step := row_high T L j hT jL
    change carry T (L-j)=(T j+b)/10 at step
    rw [th] at step
    exact step.symm
  have highR : (R j+c)/10=1 := by
    have step := row_high R L j hR jL
    change carry R (L-j)=(R j+c)/10 at step
    rw [rh] at step
    exact step.symm
  have nextT : T j=U j%10+(U j+a)%10 := by
    have step := row_ng U L j hU jL hcU
    change T j=(U j+carry U j)%10+(U j+a)%10 at step
    simpa only [nextULow,Nat.add_zero] using step
  have nextR : R j=(T j+1)%10+(T j+b)%10 := by
    have step := row_ng T L j hT jL hcT
    change R j=(T j+carry T j)%10+(T j+b)%10 at step
    simpa only [nextTLow] using step
  have nextQ : Q j=(R j+1)%10+(R j+c)%10 := by
    have step := row_ng R L j hR jL hcR
    change Q j=(R j+carry R j)%10+(R j+c)%10 at step
    simpa only [nextRLow] using step
  have ranges := low011_high101_range
    (U j) (T j) (R j) (Q j) a b c aBit bBit cBit
      highU highT highR nextT nextR nextQ
  have phase := (same_matched_ancestor_phase_step P U W i base
    hP room hGrowP hPU (by omega) matched).2
  change ((∃ nextBase,nextBase≤9 ∧ Matched P W j nextBase ∧ U j=base+nextBase) ∨
    (LowerMismatch P W j ∧ U j+1=base) ∨
    (UpperMismatch P W j ∧ U j=base+10)) at phase
  rcases ranges with ⟨nine,nextTNine,nextRNine,qZero,aOne,bZero,cOne⟩ | ⟨large,upper⟩
  · have normal : ∃ nextBase,nextBase≤9 ∧ Matched P W j nextBase ∧ U j=base+nextBase := by
      rcases phase with normal | ⟨_lower,emission⟩ | ⟨_upper,emission⟩
      · exact normal
      · omega
      · omega
    obtain ⟨nextBase,_bound,nextMatched,emission⟩ := normal
    have nextChoices : nextBase=3 ∨ nextBase=6 :=
      three_six_complement_scalar base nextBase baseChoices
        (emission.symm.trans nine)
    have nextState : ThreeSixRunState P U W L j :=
      ⟨room,⟨nextBase,nextChoices,nextMatched⟩,Or.inr nine,
        nextTNine,nextRNine,nextULow,nextTLow,nextRLow,aOne,bZero,cOne,qZero⟩
    have edge : ThreeSixNineEdge P W i :=
      ⟨base,nextBase,baseChoices,emission.symm.trans nine,matched,nextMatched⟩
    exact Or.inl ⟨nine,nextState,edge⟩
  · have support :
        ((base=3 ∧
          ((Matched P W j 9 ∧ U j=12) ∨ (UpperMismatch P W j ∧ U j=13))) ∨
         (base=6 ∧ ∃ nextBase,6≤nextBase ∧ nextBase≤8 ∧
           Matched P W j nextBase ∧ U j=6+nextBase)) := by
      rcases baseChoices with three | six
      · refine Or.inl ⟨three,?_⟩
        rcases phase with ⟨nextBase,bound,nextMatched,emission⟩ |
          ⟨_lower,emission⟩ | ⟨nextUpper,emission⟩
        · have nextNine : nextBase=9 := by omega
          have matchedNine : Matched P W j 9 := by
            simpa only [nextNine] using nextMatched
          exact Or.inl ⟨matchedNine,by omega⟩
        · omega
        · exact Or.inr ⟨nextUpper,by omega⟩
      · refine Or.inr ⟨six,?_⟩
        rcases phase with ⟨nextBase,_bound,nextMatched,emission⟩ |
          ⟨_lower,emission⟩ | ⟨_upper,emission⟩
        · refine ⟨nextBase,by omega,by omega,nextMatched,?_⟩
          simpa only [six] using emission
        · omega
        · omega
    have nextPBit := row_bit P W (W-j) hP (Nat.sub_le _ _)
    have nextNotHead : P j≠10 := by
      rcases support with ⟨_three,normalOrUpper⟩ |
        ⟨_six,nextBase,lower,bound,nextMatched,_emission⟩
      · rcases normalOrUpper with ⟨nextMatched,_emission⟩ | ⟨nextUpper,_emission⟩
        · have nextValue := nextMatched.1
          omega
        · have nextValue := nextUpper.1
          omega
      · have nextValue := nextMatched.1
        omega
    have nextRoom : j+1<W := room_after_nonhead P W j hP room hP0 nextNotHead
    exact Or.inr ⟨nextRoom,base,baseChoices,matched,large,upper,
      nextULow,nextTLow,nextRLow,uh,th,rh,aBit,bBit,cBit,
      nextT,nextR,nextQ,highU,highT,highR,support⟩

theorem same_three_six_low011_has_finite_first_high_exit
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ s,s<W+1 → nextColumns P W s=U s) (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (state : ThreeSixRunState P U W L i) :
    ThreeSixFirstHighExit P U W L i := by
  have descend : ∀ fuel k,W-k=fuel →
      ThreeSixRunState P U W L k → ThreeSixFirstHighExit P U W L k := by
    intro fuel
    induction fuel using Nat.strongRecOn with
    | ind fuel ih =>
      intro k measured current
      have retainedCurrent := current
      have step := three_six_run_step P U W L k
        hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR current
      rcases step with ⟨nextNine,next,edge⟩ | exit
      · have nextInside : k+1<W := next.1
        have smaller : W-(k+1)<fuel := by omega
        obtain ⟨finish,after,room,states,nines,edges,finalPorts⟩ :=
          ih (W-(k+1)) smaller (k+1) rfl next
        refine ⟨finish,by omega,room,?_,?_,?_,finalPorts⟩
        · intro s startBound endBound
          by_cases first : s=k
          · simpa only [first] using retainedCurrent
          · exact states s (by omega) endBound
        · intro s startBound endBound
          by_cases first : s=k+1
          · simpa only [first] using nextNine
          · exact nines s (by omega) endBound
        · intro s startBound endBound
          by_cases first : s=k
          · simpa only [first] using edge
          · exact edges s (by omega) endBound
      · have room : k+2<W := by
          have saved := exit.1
          omega
        refine ⟨k,Nat.le_refl k,room,?_,?_,?_,exit⟩
        · intro s lower upper
          have equal : s=k := by omega
          simpa only [equal] using retainedCurrent
        · intro s lower upper
          omega
        · intro s lower upper
          omega
  exact descend (W-i) i rfl state

theorem same_matched_three_low_four_zero_or_high_support
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ s,s<W+1 → nextColumns P W s=U s) (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (state : FourMatchedThreeLow011Entry P U W L i) :
    FourMatchedThreeZeroOrHighSupport P U W L i := by
  have originalState := state
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let a := carry U (L-(i+1))
  let b := carry T (L-(i+1))
  let c := carry R (L-(i+1))
  change Admissible L T at hT
  change Admissible L R at hR
  change carry T L=0 at hcT
  change carry R L=0 at hcR
  obtain ⟨inside,matched,uFour,ul,tl,rl,tIncoming,rIncoming⟩ := state
  change carry T i=1 at tl
  change carry R i=1 at rl
  change carry T (L-i)=0 at tIncoming
  change carry R (L-i)=1 at rIncoming
  have iL : i<L := by omega
  have aBit : a≤1 := row_bit U L (L-(i+1)) hU (Nat.sub_le _ _)
  have bBit : b≤1 := row_bit T L (L-(i+1)) hT (Nat.sub_le _ _)
  have cBit : c≤1 := row_bit R L (L-(i+1)) hR (Nat.sub_le _ _)
  have currentT : T i=4%10+(4+a)%10 := by
    have step := row_ng U L i hU iL hcU
    change T i=(U i+carry U i)%10+(U i+a)%10 at step
    simpa only [uFour,ul,Nat.add_zero] using step
  have currentR : R i=(T i+1)%10+(T i+b)%10 := by
    have step := row_ng T L i hT iL hcT
    change R i=(T i+carry T i)%10+(T i+b)%10 at step
    simpa only [tl] using step
  have currentQ : Q i=(R i+1)%10+(R i+c)%10 := by
    have step := row_ng R L i hR iL hcR
    change Q i=(R i+carry R i)%10+(R i+c)%10 at step
    simpa only [rl] using step
  have currentHighU : carry U (L-i)=0 := by
    have step := row_high U L i hU iL
    change carry U (L-i)=(U i+a)/10 at step
    have uDiv : (U i+a)/10=0 := by omega
    rw [uDiv] at step
    exact step
  have highT : (T i+b)/10=0 := by
    have step := row_high T L i hT iL
    change carry T (L-i)=(T i+b)/10 at step
    rw [tIncoming] at step
    exact step.symm
  have highR : (R i+c)/10=1 := by
    have step := row_high R L i hR iL
    change carry R (L-i)=(R i+c)/10 at step
    rw [rIncoming] at step
    exact step.symm
  have choices := four_low011_high01_choices (T i) (R i) (Q i) a b c
    aBit bBit cBit highT highR currentT currentR currentQ
  refine ⟨originalState,currentHighU,aBit,bBit,cBit,currentT,currentR,
    currentQ,highT,highR,choices.1,?_⟩
  intro zero
  change Q i=0 at zero
  obtain ⟨tNine,rNine,aOne,bZero,cOne⟩ := choices.2 zero
  have startState : ThreeSixRunState P U W L i :=
    ⟨inside,⟨3,Or.inl rfl,matched⟩,Or.inl uFour,tNine,rNine,
      ul,tl,rl,aOne,bZero,cOne,zero⟩
  have finite := same_three_six_low011_has_finite_first_high_exit P U W L i
    hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR startState
  exact ⟨tNine,rNine,aOne,bZero,cOne,finite⟩

theorem same_small_low110_three_four_first_exit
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
      (nextColumns (nextColumns (nextColumns U L) L) L i=3 →
        U (i+1)=4 → FourMatchedThreeZeroOrHighSupport P U W L (i+1)) := by
  have previous := same_small_low110_surviving_next_support
    P U W L i hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR state
  refine ⟨previous,?_⟩
  intro qThree four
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
  change Q i=3 at qThree
  change U j=4 at four
  have retained := previous
  obtain ⟨base,data,room,rows,q3,_q4,_q5,_q8,_q12,_q13,_q14⟩ := retained
  obtain ⟨inside,bases,_matched,uEmission,ul,tl,rl,survivors⟩ := data
  change carry T i=1 at tl
  change carry R i=0 at rl
  change SmallLow110Survivor base (Q i) at survivors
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
  have bZero : b=0 := by omega
  have cOne : c=1 := by omega
  have baseOne : base=1 := by
    dsimp only [SmallLow110Survivor] at survivors
    omega
  obtain ⟨nextBase,_lower,_upper,nextMatched,emission⟩ := q3 qThree
  change U j=base+nextBase at emission
  have three : nextBase=3 := by omega
  have matchedThree : Matched P W j 3 := by
    simpa only [three] using nextMatched
  obtain ⟨nextLowU,nextLowT,nextLowR,_otherRows⟩ := rows
  have inlet : FourMatchedThreeLow011Entry P U W L j :=
    ⟨room,matchedThree,four,nextLowU,nextLowT,nextLowR,bZero,cOne⟩
  exact same_matched_three_low_four_zero_or_high_support P U W L j
    hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR inlet

#check same_three_six_low011_has_finite_first_high_exit
#print axioms same_three_six_low011_has_finite_first_high_exit
#check same_matched_three_low_four_zero_or_high_support
#print axioms same_matched_three_low_four_zero_or_high_support
#check same_small_low110_three_four_first_exit
#print axioms same_small_low110_three_four_first_exit

end P196.Research.OneEightLow111SmallThreeTripleNineExit
