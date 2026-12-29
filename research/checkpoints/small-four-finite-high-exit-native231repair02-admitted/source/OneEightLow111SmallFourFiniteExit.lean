import OneEightLow111SmallSurvivorSuccessor

namespace P196.Research.OneEightLow111SmallFourFiniteExit
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.NineMatchedAncestorPorts
open P196.Research.ActualAncestorPhaseClosure
open P196.Research.OneEightLow111SmallSurvivorSuccessor
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

/- SOURCE_ONLY_UNCOMPILED.
   SAME-P/U finite first high exit for the Q4/Q12, following-U4 route.
   The repeated-nine pairs are2/7 and3/6. High exits, including upper16/17,
   are retained. No canonical future boundary or original26 transport. -/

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

private theorem reflected_eleven_low01_range
    (u t r q a b c oldC : Nat)
    (uBound : u≤18) (aBit : a≤1) (bBit : b≤1) (cBit : c≤1)
    (uh : (u+a)/10=1) (th : (t+b)/10=1)
    (rh : (r+c)/10=oldC) (qEq : q=1+oldC)
    (et : t=u%10+(u+a)%10)
    (er : r=(t+1)%10+(t+b)%10) :
    ((u=9 ∧ t=9 ∧ r=0) ∨ (14≤u ∧ u≤18)) ∧
      (q=2 → 17≤u) := by
  have uLower : 9≤u := by omega
  by_cases nine : u=9
  · have aOne : a=1 := by omega
    have tNine : t=9 := by
      simpa only [nine,aOne,Nat.reduceAdd,Nat.reduceMod] using et
    have bOne : b=1 := by omega
    have rZero : r=0 := by
      simpa only [tNine,bOne,Nat.reduceAdd,Nat.reduceMod] using er
    refine ⟨Or.inl ⟨nine,tNine,rZero⟩,?_⟩
    intro qTwo
    omega
  · have uDiv : u/10=1 := by omega
    have ul := Nat.mod_add_div u 10
    have ur := Nat.mod_add_div (u+a) 10
    rw [uDiv] at ul
    rw [uh] at ur
    have tBalance : t+20=2*u+a := by omega
    have tRange : 9≤t ∧ t≤17 := by omega
    have tlDiv : (t+1)/10=1 := by omega
    have tl := Nat.mod_add_div (t+1) 10
    have tr := Nat.mod_add_div (t+b) 10
    rw [tlDiv] at tl
    rw [th] at tr
    have rBalance : r+20=2*t+b+1 := by omega
    refine ⟨Or.inr ⟨by omega,uBound⟩,?_⟩
    intro qTwo
    omega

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


def SmallPairAt (P : Nat → Nat) (W i small : Nat) : Prop :=
  ∃ base,(base=small ∨ base+small=9) ∧ Matched P W i base

def SmallPairNineFrame
    (P U : Nat → Nat) (W L i small : Nat) : Prop :=
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  i<W ∧ (small=2 ∨ small=3) ∧ SmallPairAt P W i small ∧
    U i=9 ∧ T i=9 ∧ R i=0 ∧
    carry U i=0 ∧ carry T i=1 ∧ carry R i=0 ∧
    carry U (L-(i+1))=1 ∧ carry T (L-(i+1))=1 ∧
    Q i=carry R (L-(i+1)) ∧ carry R (L-(i+1))≤1

def SmallPairNineEdge (P : Nat → Nat) (W i small : Nat) : Prop :=
  ∃ base nextBase,(base=small ∨ base+small=9) ∧ base+nextBase=9 ∧
    Matched P W i base ∧ Matched P W (i+1) nextBase

def SmallPairHighExit
    (P U : Nat → Nat) (W L i small : Nat) : Prop :=
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let j := i+1
  let a := carry U (L-(j+1))
  let b := carry T (L-(j+1))
  let c := carry R (L-(j+1))
  j+1<W ∧
  ∃ base,base+small=9 ∧ Matched P W i base ∧
    14≤U j ∧ U j≤17 ∧
    carry U j=0 ∧ carry T j=1 ∧ carry R j=0 ∧
    carry U (L-j)=1 ∧ carry T (L-j)=1 ∧
    a≤1 ∧ b≤1 ∧ c≤1 ∧
    T j+20=2*U j+a ∧
    R j=(T j+1)%10+(T j+b)%10 ∧
    Q j=R j%10+(R j+c)%10 ∧
    (U j+a)/10=1 ∧ (T j+b)/10=1 ∧
    carry R (L-j)=(R j+c)/10 ∧
    ((∃ nextBase,small+5≤nextBase ∧ nextBase≤9 ∧
        Matched P W j nextBase ∧ U j=base+nextBase) ∨
      (UpperMismatch P W j ∧ U j=base+10)) ∧
    (Q i=1 → small=2 ∧ UpperMismatch P W j ∧ U j=17)

def SmallPairFirstHighExit
    (P U : Nat → Nat) (W L start small : Nat) : Prop :=
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  ∃ finish,start≤finish ∧ finish+2<W ∧
    (∀ s,start≤s → s≤finish → SmallPairNineFrame P U W L s small) ∧
    (∀ s,start≤s → s<finish → SmallPairNineEdge P W s small ∧ Q s=0) ∧
    SmallPairHighExit P U W L finish small ∧
    Q finish=(R (finish+1)+carry R (L-((finish+1)+1)))/10

def SmallFourLow011Entry
    (P U : Nat → Nat) (W L i small : Nat) : Prop :=
  let T := nextColumns U L
  let R := nextColumns T L
  i<W ∧ (small=2 ∨ small=3) ∧ Matched P W i small ∧ U i=4 ∧
    carry U i=0 ∧ carry T i=1 ∧ carry R i=1 ∧ carry T (L-i)=1

def SmallFourFiniteSupport
    (P U : Nat → Nat) (W L i small : Nat) : Prop :=
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  SmallFourLow011Entry P U W L i small ∧
    T i=9 ∧ R i=0 ∧ Q i=1 ∧
    carry U (L-(i+1))=1 ∧ carry T (L-(i+1))=1 ∧
    carry R (L-(i+1))=0 ∧
    SmallPairNineFrame P U W L (i+1) small ∧
    (∃ nextBase,nextBase+small=9 ∧ Matched P W (i+1) nextBase) ∧
    SmallPairFirstHighExit P U W L (i+1) small

private theorem small_pair_repair_nine_bases
    (base nextBase small : Nat)
    (bases : base=small ∨ base+small=9)
    (total : base+nextBase=9) :
    nextBase=small ∨ nextBase+small=9 := by
  rcases bases with same | complement
  · exact Or.inr (by simpa only [same,Nat.add_comm] using total)
  · exact Or.inl (Nat.add_left_cancel (total.trans complement.symm))

private theorem small_pair_repair_high_base
    (base small u : Nat)
    (choices : small=2 ∨ small=3)
    (bases : base=small ∨ base+small=9)
    (lower : 14≤u) (upper : u≤base+10) : base+small=9 := by
  omega

private theorem small_pair_repair_route_b_one
    (u q a b c : Nat)
    (bBit : b≤1) (cBit : c≤1) (route : q=4 ∨ q=12)
    (balance : q+54=8*u+4*a+2*b+c) : b=1 := by
  omega

private theorem small_pair_raw_step
    (P U : Nat → Nat) (W L i small : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ s,s<W+1 → nextColumns P W s=U s) (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (state : SmallPairNineFrame P U W L i small) :
    (nextColumns (nextColumns (nextColumns U L) L) L i=0 ∧
      SmallPairNineFrame P U W L (i+1) small ∧
      SmallPairNineEdge P W i small) ∨
    (SmallPairHighExit P U W L i small ∧
      nextColumns (nextColumns (nextColumns U L) L) L i=
        (nextColumns (nextColumns U L) L (i+1)+
          carry (nextColumns (nextColumns U L) L) (L-((i+1)+1)))/10) := by
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let j := i+1
  let oldC := carry R (L-j)
  let a := carry U (L-(j+1))
  let b := carry T (L-(j+1))
  let c := carry R (L-(j+1))
  change Admissible L T at hT
  change Admissible L R at hR
  change carry T L=0 at hcT
  change carry R L=0 at hcR
  obtain ⟨inside,smallChoices,selected,uNine,tNine,rZero,ul,tl,rl,
    uh,th,qCurrent,_oldCBit⟩ := state
  obtain ⟨base,bases,matched⟩ := selected
  change T i=9 at tNine
  change R i=0 at rZero
  change carry T i=1 at tl
  change carry R i=0 at rl
  change carry T (L-j)=1 at th
  change Q i=oldC at qCurrent
  have baseBound : base≤7 := by omega
  have pBit := row_bit P W (W-i) hP (Nat.sub_le _ _)
  have pValue := matched.1
  have notHead : P i≠10 := by omega
  have room : j<W := room_after_nonhead P W i hP inside hP0 notHead
  have jL : j<L := by omega
  have aBit : a≤1 := row_bit U L (L-(j+1)) hU (Nat.sub_le _ _)
  have bBit : b≤1 := row_bit T L (L-(j+1)) hT (Nat.sub_le _ _)
  have cBit : c≤1 := row_bit R L (L-(j+1)) hR (Nat.sub_le _ _)
  have nextULow : carry U j=0 := by
    simpa only [uNine,ul,Nat.add_zero,Nat.reduceDiv] using row_low U i
  have nextTLow : carry T j=1 := by
    simpa only [tNine,tl,Nat.reduceAdd,Nat.reduceDiv] using row_low T i
  have nextRLow : carry R j=0 := by
    simpa only [rZero,rl,Nat.reduceAdd,Nat.reduceDiv] using row_low R i
  have uIncoming : carry U (L-j)=1 := uh
  have tIncoming : carry T (L-j)=1 := th
  have highU : (U j+a)/10=1 := by
    have step := row_high U L j hU jL
    rw [uIncoming] at step
    exact step.symm
  have highT : (T j+b)/10=1 := by
    have step := row_high T L j hT jL
    rw [tIncoming] at step
    exact step.symm
  have highR : (R j+c)/10=oldC := (row_high R L j hR jL).symm
  have nextT : T j=U j%10+(U j+a)%10 := by
    have step := row_ng U L j hU jL hcU
    simpa only [nextULow,Nat.add_zero] using step
  have nextR : R j=(T j+1)%10+(T j+b)%10 := by
    have step := row_ng T L j hT jL hcT
    simpa only [nextTLow] using step
  have nextQ : Q j=R j%10+(R j+c)%10 := by
    have step := row_ng R L j hR jL hcR
    simpa only [nextRLow,Nat.add_zero] using step
  have phase := (same_matched_ancestor_phase_step P U W i base
    hP room hGrowP hPU (by omega) matched).2
  change ((∃ nextBase,nextBase≤9 ∧ Matched P W j nextBase ∧
    U j=base+nextBase) ∨
    (LowerMismatch P W j ∧ U j+1=base) ∨
    (UpperMismatch P W j ∧ U j=base+10)) at phase
  have nextBound : U j≤base+10 := by
    rcases phase with ⟨nextBase,bound,_matched,emission⟩ |
      ⟨_lower,emission⟩ | ⟨_upper,emission⟩ <;> omega
  have upper : U j≤17 := by omega
  have ranges := reflected_eleven_low01_range
    (U j) (T j) (R j) (1+oldC) a b c oldC (by omega)
    aBit bBit cBit highU highT highR rfl nextT nextR
  by_cases nine : U j=9
  · have normal : ∃ nextBase,nextBase≤9 ∧ Matched P W j nextBase ∧
        U j=base+nextBase := by
      rcases phase with normal | ⟨_lower,emission⟩ | ⟨_upper,emission⟩
      · exact normal
      · omega
      · omega
    obtain ⟨nextBase,_nextBound,nextMatched,emission⟩ := normal
    have aOne : a=1 := by omega
    have nextTNine : T j=9 := by
      simpa only [nine,aOne,Nat.reduceAdd,Nat.reduceMod] using nextT
    have bOne : b=1 := by omega
    have nextRZero : R j=0 := by
      simpa only [nextTNine,bOne,Nat.reduceAdd,Nat.reduceMod] using nextR
    have oldCZero : oldC=0 := by omega
    have qZero : Q i=0 := by omega
    have qNext : Q j=c := by
      have smallC : c<10 := by omega
      simpa only [nextRZero,Nat.zero_add,Nat.reduceMod,
        Nat.mod_eq_of_lt smallC] using nextQ
    have baseNextNine : base+nextBase=9 := emission.symm.trans nine
    have nextBases : nextBase=small ∨ nextBase+small=9 :=
      small_pair_repair_nine_bases base nextBase small bases baseNextNine
    have nextFrame : SmallPairNineFrame P U W L j small :=
      ⟨room,smallChoices,⟨nextBase,nextBases,nextMatched⟩,
        nine,nextTNine,nextRZero,nextULow,nextTLow,nextRLow,
        aOne,bOne,qNext,cBit⟩
    have edge : SmallPairNineEdge P W i small :=
      ⟨base,nextBase,bases,baseNextNine,matched,nextMatched⟩
    exact Or.inl ⟨qZero,nextFrame,edge⟩
  · have large : 14≤U j := by
      rcases ranges.1 with ⟨same,_t,_r⟩ | bounds
      · omega
      · exact bounds.1
    have highBase : base+small=9 :=
      small_pair_repair_high_base base small (U j) smallChoices bases large nextBound
    have support :
        ((∃ nextBase,small+5≤nextBase ∧ nextBase≤9 ∧
          Matched P W j nextBase ∧ U j=base+nextBase) ∨
         (UpperMismatch P W j ∧ U j=base+10)) := by
      rcases phase with ⟨nextBase,bound,nextMatched,emission⟩ |
        ⟨_lower,emission⟩ | upperCase
      · exact Or.inl ⟨nextBase,by omega,bound,nextMatched,emission⟩
      · omega
      · exact Or.inr upperCase
    have nextPBit := row_bit P W (W-j) hP (Nat.sub_le _ _)
    have nextNotHead : P j≠10 := by
      rcases support with ⟨nextBase,lower,bound,nextMatched,_emission⟩ |
        ⟨upperNext,_emission⟩
      · have nextValue := nextMatched.1
        omega
      · have nextValue := upperNext.1
        omega
    have nextRoom : j+1<W := room_after_nonhead P W j hP room hP0 nextNotHead
    have uDiv : U j/10=1 := by omega
    have firstBalance := Nat.mod_add_div (U j) 10
    have secondBalance := Nat.mod_add_div (U j+a) 10
    rw [uDiv] at firstBalance
    rw [highU] at secondBalance
    have tBalance : T j+20=2*U j+a := by omega
    have qFormula : Q i=(R j+c)/10 := by
      rw [qCurrent]
      exact highR.symm
    have oneForcesUpper : Q i=1 → small=2 ∧ UpperMismatch P W j ∧ U j=17 := by
      intro one
      have scalarTwo : 1+oldC=2 := by omega
      have seventeenLower := ranges.2 scalarTwo
      have seventeen : U j=17 := by omega
      rcases support with ⟨nextBase,_lower,bound,_matched,emission⟩ |
        ⟨upperNext,emission⟩
      · omega
      · exact ⟨by omega,upperNext,seventeen⟩
    have exit : SmallPairHighExit P U W L i small :=
      ⟨nextRoom,base,highBase,matched,large,upper,
        nextULow,nextTLow,nextRLow,uIncoming,tIncoming,
        aBit,bBit,cBit,tBalance,nextR,nextQ,highU,highT,highR.symm,
        support,oneForcesUpper⟩
    exact Or.inr ⟨exit,qFormula⟩

theorem same_small_pair_low010_finite_high_exit
    (P U : Nat → Nat) (W L i small : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ s,s<W+1 → nextColumns P W s=U s) (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (state : SmallPairNineFrame P U W L i small) :
    SmallPairFirstHighExit P U W L i small := by
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  have descend : ∀ fuel k,W-k=fuel →
      SmallPairNineFrame P U W L k small →
      SmallPairFirstHighExit P U W L k small := by
    intro fuel
    induction fuel using Nat.strongRecOn with
    | ind fuel ih =>
      intro k measured current
      have retainedCurrent := current
      have step := small_pair_raw_step P U W L k small
        hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR current
      rcases step with ⟨qZero,next,edge⟩ | ⟨exit,qExit⟩
      · have nextInside : k+1<W := next.1
        have smaller : W-(k+1)<fuel := by omega
        obtain ⟨finish,after,room,states,edges,finalPorts,finalQ⟩ :=
          ih (W-(k+1)) smaller (k+1) rfl next
        refine ⟨finish,by omega,room,?_,?_,finalPorts,finalQ⟩
        · intro s startBound endBound
          by_cases first : s=k
          · simpa only [first] using retainedCurrent
          · exact states s (by omega) endBound
        · intro s startBound endBound
          by_cases first : s=k
          · simpa only [first] using And.intro edge qZero
          · exact edges s (by omega) endBound
      · have room : k+2<W := by
          have saved := exit.1
          omega
        have finalQ : Q k=(R (k+1)+carry R (L-((k+1)+1)))/10 := qExit
        refine ⟨k,Nat.le_refl k,room,?_,?_,exit,finalQ⟩
        · intro s lower upper
          have equal : s=k := by omega
          simpa only [equal] using retainedCurrent
        · intro s lower upper
          omega
  exact descend (W-i) i rfl state

private theorem small_four_repair_index (W L i : Nat)
    (hLW : L=W+1) (inside : i<W) : i<L := by
  omega

private theorem small_four_repair_small_bound (small : Nat)
    (choices : small=2 ∨ small=3) : small≤9 := by
  omega

private theorem small_four_repair_four_bit_lt_ten (a : Nat)
    (bit : a≤1) : 4+a<10 := by
  omega

private theorem small_four_repair_bit_lt_ten (a : Nat)
    (bit : a≤1) : a<10 := by
  omega

private theorem small_four_repair_current (t a b : Nat)
    (aBit : a≤1) (bBit : b≤1)
    (row : t=4+(4+a)) (high : (t+b)/10=1) :
    t=9 ∧ a=1 ∧ b=1 := by
  omega

private theorem small_four_repair_nonhead
    (P : Nat → Nat) (W i small : Nat)
    (choices : small=2 ∨ small=3)
    (matched : Matched P W i small)
    (_bit : carry P (W-i)≤1) : P i≠10 := by
  have value := matched.1
  omega

private theorem small_four_repair_normal_bound (small u base : Nat)
    (choices : small=2 ∨ small=3) (bound : base≤9)
    (emission : u=small+base) : u≤13 := by
  omega

private theorem small_four_repair_lower_bound (small u : Nat)
    (choices : small=2 ∨ small=3) (emission : u+1=small) : u≤13 := by
  omega

private theorem small_four_repair_upper_bound (small u : Nat)
    (choices : small=2 ∨ small=3) (emission : u=small+10) : u≤13 := by
  omega

private theorem small_four_repair_bound_eighteen (u : Nat)
    (bound : u≤13) : u≤18 := by
  omega

private theorem small_four_repair_nines (u t r : Nat)
    (bound : u≤13)
    (alternatives : (u=9 ∧ t=9 ∧ r=0) ∨ (14≤u ∧ u≤18)) :
    u=9 ∧ t=9 ∧ r=0 := by
  rcases alternatives with nines | high
  · exact nines
  · omega

private theorem small_four_repair_zero_quotient (r bit quotient : Nat)
    (zero : r=0) (bounded : bit≤1) (high : (r+bit)/10=quotient) :
    quotient=0 := by
  omega

private theorem small_four_repair_nine_carry (u a : Nat)
    (nine : u=9) (bit : a≤1) (high : (u+a)/10=1) : a=1 := by
  omega

private theorem small_four_repair_not_lower (small u : Nat)
    (choices : small=2 ∨ small=3) (nine : u=9)
    (emission : u+1=small) : False := by
  omega

private theorem small_four_repair_not_upper (small u : Nat)
    (_choices : small=2 ∨ small=3) (nine : u=9)
    (emission : u=small+10) : False := by
  omega

theorem same_small_four_low011_finite_support
    (P U : Nat → Nat) (W L i small : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ s,s<W+1 → nextColumns P W s=U s) (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (state : SmallFourLow011Entry P U W L i small) :
    SmallFourFiniteSupport P U W L i small := by
  have originalState := state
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
  obtain ⟨inside,smallChoices,matched,uFour,ul,tl,rl,tIncoming⟩ := state
  change carry T i=1 at tl
  change carry R i=1 at rl
  change carry T (L-i)=1 at tIncoming
  have iL : i<L := small_four_repair_index W L i hLW inside
  have aBit : a≤1 := row_bit U L (L-j) hU (Nat.sub_le _ _)
  have bBit : b≤1 := row_bit T L (L-j) hT (Nat.sub_le _ _)
  have cBit : c≤1 := row_bit R L (L-j) hR (Nat.sub_le _ _)
  have currentT : T i=4+(4+a) := by
    have step := row_ng U L i hU iL hcU
    change T i=(U i+carry U i)%10+(U i+a)%10 at step
    have smallA : 4+a<10 := small_four_repair_four_bit_lt_ten a aBit
    simpa only [uFour,ul,Nat.reduceAdd,Nat.reduceMod,
      Nat.mod_eq_of_lt smallA] using step
  have currentTHigh : (T i+b)/10=1 := by
    have step := row_high T L i hT iL
    rw [tIncoming] at step
    exact step.symm
  obtain ⟨tNine,aOne,bOne⟩ :=
    small_four_repair_current (T i) a b aBit bBit currentT currentTHigh
  have currentR : R i=(T i+1)%10+(T i+b)%10 := by
    have step := row_ng T L i hT iL hcT
    simpa only [tl] using step
  have rZero : R i=0 := by
    simpa only [tNine,bOne,Nat.reduceAdd,Nat.reduceMod] using currentR
  have currentQ : Q i=1+c := by
    have step := row_ng R L i hR iL hcR
    change Q i=(R i+carry R i)%10+(R i+c)%10 at step
    have smallC : c<10 := small_four_repair_bit_lt_ten c cBit
    simpa only [rZero,rl,Nat.reduceAdd,Nat.reduceMod,Nat.zero_add,
      Nat.mod_eq_of_lt smallC] using step
  have pBit := row_bit P W (W-i) hP (Nat.sub_le _ _)
  have notHead : P i≠10 :=
    small_four_repair_nonhead P W i small smallChoices matched pBit
  have room : j<W := room_after_nonhead P W i hP inside hP0 notHead
  have jL : j<L := small_four_repair_index W L j hLW room
  let na := carry U (L-(j+1))
  let nb := carry T (L-(j+1))
  let nc := carry R (L-(j+1))
  have naBit : na≤1 := row_bit U L (L-(j+1)) hU (Nat.sub_le _ _)
  have nbBit : nb≤1 := row_bit T L (L-(j+1)) hT (Nat.sub_le _ _)
  have ncBit : nc≤1 := row_bit R L (L-(j+1)) hR (Nat.sub_le _ _)
  have nextULow : carry U j=0 := by
    simpa only [uFour,ul,Nat.reduceAdd,Nat.reduceDiv] using row_low U i
  have nextTLow : carry T j=1 := by
    simpa only [tNine,tl,Nat.reduceAdd,Nat.reduceDiv] using row_low T i
  have nextRLow : carry R j=0 := by
    simpa only [rZero,rl,Nat.reduceAdd,Nat.reduceDiv] using row_low R i
  have highU : (U j+na)/10=1 := by
    have step := row_high U L j hU jL
    change a=(U j+na)/10 at step
    rw [aOne] at step
    exact step.symm
  have highT : (T j+nb)/10=1 := by
    have step := row_high T L j hT jL
    change b=(T j+nb)/10 at step
    rw [bOne] at step
    exact step.symm
  have highR : (R j+nc)/10=c := (row_high R L j hR jL).symm
  have nextT : T j=U j%10+(U j+na)%10 := by
    have step := row_ng U L j hU jL hcU
    simpa only [nextULow,Nat.add_zero] using step
  have nextR : R j=(T j+1)%10+(T j+nb)%10 := by
    have step := row_ng T L j hT jL hcT
    simpa only [nextTLow] using step
  have nextQ : Q j=R j%10+(R j+nc)%10 := by
    have step := row_ng R L j hR jL hcR
    simpa only [nextRLow,Nat.add_zero] using step
  have phase := (same_matched_ancestor_phase_step P U W i small
    hP room hGrowP hPU (small_four_repair_small_bound small smallChoices) matched).2
  change ((∃ nextBase,nextBase≤9 ∧ Matched P W j nextBase ∧ U j=small+nextBase) ∨
    (LowerMismatch P W j ∧ U j+1=small) ∨
    (UpperMismatch P W j ∧ U j=small+10)) at phase
  have nextBound : U j≤13 := by
    rcases phase with ⟨nextBase,bound,_matched,emission⟩ |
      ⟨_lower,emission⟩ | ⟨_upper,emission⟩
    · exact small_four_repair_normal_bound small (U j) nextBase
        smallChoices bound emission
    · exact small_four_repair_lower_bound small (U j) smallChoices emission
    · exact small_four_repair_upper_bound small (U j) smallChoices emission
  have ranges := reflected_eleven_low01_range
    (U j) (T j) (R j) (Q i) na nb nc c
      (small_four_repair_bound_eighteen (U j) nextBound)
    naBit nbBit ncBit highU highT highR currentQ nextT nextR
  have nextNines : U j=9 ∧ T j=9 ∧ R j=0 :=
    small_four_repair_nines (U j) (T j) (R j) nextBound ranges.1
  obtain ⟨uNine,nextTNine,nextRZero⟩ := nextNines
  have cZero : c=0 :=
    small_four_repair_zero_quotient (R j) nc c nextRZero ncBit highR
  have qOne : Q i=1 := by
    simpa only [cZero,Nat.add_zero] using currentQ
  have naOne : na=1 :=
    small_four_repair_nine_carry (U j) na uNine naBit highU
  have nbOne : nb=1 :=
    small_four_repair_nine_carry (T j) nb nextTNine nbBit highT
  have qNext : Q j=nc := by
    have smallNC : nc<10 := small_four_repair_bit_lt_ten nc ncBit
    simpa only [nextRZero,Nat.zero_add,Nat.reduceMod,
      Nat.mod_eq_of_lt smallNC] using nextQ
  have normal : ∃ nextBase,nextBase≤9 ∧ Matched P W j nextBase ∧ U j=small+nextBase := by
    rcases phase with normal | ⟨_lower,emission⟩ | ⟨_upper,emission⟩
    · exact normal
    · exact False.elim (small_four_repair_not_lower small (U j) smallChoices uNine emission)
    · exact False.elim (small_four_repair_not_upper small (U j) smallChoices uNine emission)
  obtain ⟨nextBase,_nextBound,nextMatched,emission⟩ := normal
  have baseBalance : nextBase+small=9 :=
    (Nat.add_comm nextBase small).trans (emission.symm.trans uNine)
  have nextFrame : SmallPairNineFrame P U W L j small :=
    ⟨room,smallChoices,⟨nextBase,Or.inr baseBalance,nextMatched⟩,
      uNine,nextTNine,nextRZero,nextULow,nextTLow,nextRLow,naOne,nbOne,qNext,ncBit⟩
  have finite := same_small_pair_low010_finite_high_exit P U W L j small
    hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR nextFrame
  exact ⟨originalState,tNine,rZero,qOne,aOne,bOne,cZero,
    nextFrame,⟨nextBase,baseBalance,nextMatched⟩,finite⟩

theorem same_small_low110_four_finite_high_exit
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
      ((nextColumns (nextColumns (nextColumns U L) L) L i=4 ∨
        nextColumns (nextColumns (nextColumns U L) L) L i=12) →
        U (i+1)=4 →
        ∃ small,((nextColumns (nextColumns (nextColumns U L) L) L i=4 ∧ small=3) ∨
          (nextColumns (nextColumns (nextColumns U L) L) L i=12 ∧ small=2)) ∧
          SmallFourFiniteSupport P U W L (i+1) small) := by
  have previous := same_small_low110_surviving_next_support
    P U W L i hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR state
  refine ⟨previous,?_⟩
  intro qRoute four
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
  change Q i=4 ∨ Q i=12 at qRoute
  change U j=4 at four
  have retained := previous
  obtain ⟨base,data,room,rows,_q3,q4,_q5,_q8,q12,_q13,_q14⟩ := retained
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
    simpa only [ul] using step
  have currentR : R i=(T i+1)%10+(T i+b)%10 := by
    have step := row_ng T L i hT iL hcT
    simpa only [tl] using step
  have currentQ : Q i=R i%10+(R i+c)%10 := by
    have step := row_ng R L i hR iL hcR
    change Q i=(R i+carry R i)%10+(R i+c)%10 at step
    simpa only [rl,Nat.add_zero] using step
  obtain ⟨_tLower,_tUpper,_rLower,_rUpper,_uDiv,_tDiv,_rDiv,balance⟩ :=
    current_small_low110_scalar (U i) (T i) (R i) (Q i) a b c
      uChoices aBit bBit cBit currentT currentR currentQ
  have bOne : b=1 :=
    small_pair_repair_route_b_one (U i) (Q i) a b c bBit cBit qRoute balance
  have selected : ∃ small,((Q i=4 ∧ small=3) ∨ (Q i=12 ∧ small=2)) ∧
      (small=2 ∨ small=3) ∧ Matched P W j small := by
    rcases qRoute with qFour | qTwelve
    · have baseOne : base=1 := by
        dsimp only [SmallLow110Survivor] at survivors
        omega
      obtain ⟨nextBase,_lower,_upper,nextMatched,emission⟩ := q4 qFour
      change U j=base+nextBase at emission
      have three : nextBase=3 := by omega
      refine ⟨3,Or.inl ⟨qFour,rfl⟩,Or.inr rfl,?_⟩
      simpa only [three] using nextMatched
    · have baseTwo : base=2 := by
        dsimp only [SmallLow110Survivor] at survivors
        omega
      obtain ⟨nextBase,_lower,_upper,nextMatched,emission⟩ := q12 qTwelve
      change U j=base+nextBase at emission
      have two : nextBase=2 := by omega
      refine ⟨2,Or.inr ⟨qTwelve,rfl⟩,Or.inl rfl,?_⟩
      simpa only [two] using nextMatched
  obtain ⟨small,route,smallChoices,nextMatched⟩ := selected
  obtain ⟨nextLowU,nextLowT,nextLowR,_otherRows⟩ := rows
  have inlet : SmallFourLow011Entry P U W L j small :=
    ⟨room,smallChoices,nextMatched,four,nextLowU,nextLowT,nextLowR,bOne⟩
  have finite := same_small_four_low011_finite_support P U W L j small
    hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR inlet
  exact ⟨small,route,finite⟩

#check same_small_pair_low010_finite_high_exit
#print axioms same_small_pair_low010_finite_high_exit
#check same_small_four_low011_finite_support
#print axioms same_small_four_low011_finite_support
#check same_small_low110_four_finite_high_exit
#print axioms same_small_low110_four_finite_high_exit

end P196.Research.OneEightLow111SmallFourFiniteExit
