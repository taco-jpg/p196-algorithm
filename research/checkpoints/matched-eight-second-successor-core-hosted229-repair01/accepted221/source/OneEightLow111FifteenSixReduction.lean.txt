import OneEightLow111ZeroNineFiniteRun

namespace P196.Research.OneEightLow111FifteenSixReduction
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.NineMatchedAncestorPorts
open P196.Research.ActualAncestorPhaseClosure
open P196.Research.OneEightLow111ZeroNineFiniteRun
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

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

private theorem zero_nine_raw_step
    (P U : Nat → Nat) (W L i base low : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ j, j<W+1 → nextColumns P W j=U j) (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (hi : i<W) (bases : base=0 ∨ base=9) (lowBit : low≤1)
    (matched : Matched P W i base)
    (uNine : U i=9) (tNine : nextColumns U L i=9)
    (rZero : nextColumns (nextColumns U L) L i=0)
    (uLow : carry U i=0) (tLow : carry (nextColumns U L) i=1)
    (rLow : carry (nextColumns (nextColumns U L) L) i=low)
    (uHigh : carry U (L-(i+1))=1)
    (tHigh : carry (nextColumns U L) (L-(i+1))=1) :
    (nextColumns (nextColumns (nextColumns U L) L) L i=low ∧
      ZeroNineAlternatingFrame P U W L (i+1) ∧
      ZeroNineAlternatingEdge P W i) ∨
    (Matched P W i 9 ∧ ZeroNineHighExit P U W L (i+1) ∧
      nextColumns (nextColumns (nextColumns U L) L) L i=
        low+(nextColumns (nextColumns U L) L (i+1)+
          carry (nextColumns (nextColumns U L) L) (L-((i+1)+1)))/10) := by
  let j := i+1
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let a := carry U (L-(j+1))
  let b := carry T (L-(j+1))
  let c := carry R (L-(j+1))
  change Admissible L T at hT
  change Admissible L R at hR
  change carry T L=0 at hcT
  change carry R L=0 at hcR
  change T i=9 at tNine
  change R i=0 at rZero
  change carry T i=1 at tLow
  change carry R i=low at rLow
  change carry T (L-j)=1 at tHigh
  have pBit := row_bit P W (W-i) hP (Nat.sub_le _ _)
  have pValue := matched.1
  have notHead : P i≠10 := by omega
  have nextInside : j<W := room_after_nonhead P W i hP hi hP0 notHead
  have jL : j<L := by omega
  have aBit : a≤1 := row_bit U L (L-(j+1)) hU (Nat.sub_le _ _)
  have bBit : b≤1 := row_bit T L (L-(j+1)) hT (Nat.sub_le _ _)
  have cBit : c≤1 := row_bit R L (L-(j+1)) hR (Nat.sub_le _ _)
  have nextULow : carry U j=0 := by
    simpa only [uNine,uLow,Nat.add_zero,Nat.reduceDiv] using row_low U i
  have nextTLow : carry T j=1 := by
    simpa only [tNine,tLow,Nat.reduceAdd,Nat.reduceDiv] using row_low T i
  have nextRLow : carry R j=0 := by
    have step := row_low R i
    rw [rZero,rLow,Nat.zero_add] at step
    change carry R j = low / 10 at step
    omega
  have uIncoming : carry U (L-j)=1 := uHigh
  have tIncoming : carry T (L-j)=1 := tHigh
  have uEquation : (U j+a)/10=1 := by
    have step := row_high U L j hU jL
    rw [uIncoming] at step
    exact step.symm
  have tEquation : (T j+b)/10=1 := by
    have step := row_high T L j hT jL
    rw [tIncoming] at step
    exact step.symm
  have uLower : 9≤U j := by omega
  have uUpper := hU.2.2.1 j jL
  have tEmission : T j=U j%10+(U j+a)%10 := by
    have step := row_ng U L j hU jL hcU
    simpa only [nextULow,Nat.add_zero] using step
  have rEmission : R j=(T j+1)%10+(T j+b)%10 := by
    have step := row_ng T L j hT jL hcT
    simpa only [nextTLow] using step
  have qEmission : Q j=R j%10+(R j+c)%10 := by
    have step := row_ng R L j hR jL hcR
    simpa only [nextRLow,Nat.add_zero] using step
  have notTen : U j≠10 := by
    intro ten
    have emitted := tEmission
    simp only [ten,Nat.reduceMod,Nat.zero_add] at emitted
    have div : (10+a)/10=1 := by simpa only [ten] using uEquation
    have balance := Nat.mod_add_div (10+a) 10
    rw [div] at balance
    omega
  have phase := (same_matched_ancestor_phase_step P U W i base hP nextInside
    hGrowP hPU (by omega) matched).2
  have normal : ∃ nextBase, nextBase≤9 ∧ Matched P W j nextBase ∧
      U j=base+nextBase := by
    rcases phase with normal | ⟨_lower,emitted⟩ | ⟨_upper,emitted⟩
    · exact normal
    · change U j + 1 = base at emitted
      omega
    · change U j = base + 10 at emitted
      rcases bases with zero | nine
      · have ten : U j=10 := by omega
        exact False.elim (notTen ten)
      · omega
  obtain ⟨nextBase,nextBound,nextMatch,nextEmit⟩ := normal
  have rIncomingBit := row_bit R L (L-j) hR (Nat.sub_le _ _)
  have rIncomingEquation : carry R (L-j)=(R j+c)/10 :=
    row_high R L j hR jL
  have qCurrent : Q i=low+carry R (L-j) := by
    have emitted := row_ng R L i hR (by omega) hcR
    change Q i = (R i + carry R i) % 10 +
      (R i + carry R (L-j)) % 10 at emitted
    have lowSmall : low<10 := by omega
    have incomingSmall : carry R (L-j)<10 := by omega
    simpa only [rZero,rLow,Nat.zero_add,Nat.mod_eq_of_lt lowSmall,
      Nat.mod_eq_of_lt incomingSmall] using emitted
  by_cases nine : U j=9
  · have aOne : a=1 := by omega
    have nextTNine : T j=9 := by
      simpa only [nine,aOne,Nat.reduceAdd,Nat.reduceMod] using tEmission
    have bOne : b=1 := by omega
    have nextRZero : R j=0 := by
      simpa only [nextTNine,bOne,Nat.reduceAdd,Nat.reduceMod] using rEmission
    have incomingZero : carry R (L-j)=0 := by omega
    have qCurrentLow : Q i=low := by omega
    have qNext : Q j=c := by
      have small : c<10 := by omega
      simpa only [nextRZero,Nat.zero_add,Nat.reduceMod,Nat.mod_eq_of_lt small]
        using qEmission
    have alternating : ZeroNineAlternatingEdge P W i := by
      rcases bases with zero | nineBase
      · have nextNine : nextBase=9 := by omega
        exact Or.inl ⟨by simpa only [zero] using matched,
          by simpa only [nextNine] using nextMatch⟩
      · have nextZero : nextBase=0 := by omega
        exact Or.inr ⟨by simpa only [nineBase] using matched,
          by simpa only [nextZero] using nextMatch⟩
    have nextAlternatives : Matched P W j 0 ∨ Matched P W j 9 := by
      rcases alternating with ⟨_here,next⟩ | ⟨_here,next⟩
      · exact Or.inr next
      · exact Or.inl next
    exact Or.inl ⟨qCurrentLow,
      ⟨nextInside,nextAlternatives,nine,nextTNine,nextRZero,nextULow,nextTLow,
        nextRLow,aOne,bOne,qNext,cBit⟩,alternating⟩
  · have baseNine : base=9 := by
      rcases bases with zero | nineBase
      · have forced : U j=9 := by omega
        exact False.elim (nine forced)
      · exact nineBase
    have currentNine : Matched P W i 9 := by simpa only [baseNine] using matched
    have uDiv : U j/10=1 := by omega
    have firstBalance := Nat.mod_add_div (U j) 10
    rw [uDiv] at firstBalance
    have secondBalance := Nat.mod_add_div (U j+a) 10
    rw [uEquation] at secondBalance
    have tBalance : T j+20=2*U j+a := by omega
    have tLower : 9≤T j := by omega
    have uFourteen : 14≤U j := by omega
    have nextFive : 5≤nextBase := by omega
    have nextPBit := row_bit P W (W-j) hP (Nat.sub_le _ _)
    have nextPValue := nextMatch.1
    have nextNotHead : P j≠10 := by omega
    have nextRoom : j+1<W := room_after_nonhead P W j hP nextInside hP0 nextNotHead
    have emitted : U j=9+nextBase := by simpa only [baseNine] using nextEmit
    have qFormula : Q i=low+(R j+c)/10 := by
      rw [rIncomingEquation] at qCurrent
      exact qCurrent
    exact Or.inr ⟨currentNine,
      ⟨nextRoom,nextBase,nextFive,nextBound,nextMatch,emitted,nextULow,nextTLow,
        nextRLow,uIncoming,tIncoming,aBit,bBit,cBit,tBalance,rEmission,qEmission,
        uEquation,tEquation⟩,qFormula⟩

private theorem current_six_scalar (t r a b c : Nat)
    (aBit : a≤1) (bBit : b≤1) (cBit : c≤1)
    (et : t=15%10+(15+a)%10)
    (er : r=(t+1)%10+(t+b)%10)
    (eq : (r+1)%10+(r+c)%10=6) :
    t=10 ∧ r=2 ∧ a=0 ∧ b=1 ∧ c=1 := by
  have modA : (15+a)%10=5+a := by omega
  have tValue : t=10+a := by
    simp only [Nat.reduceMod,modA] at et
    omega
  have tDiv : (t+1)/10=1 := by omega
  have tbDiv : (t+b)/10=1 := by omega
  have l := Nat.mod_add_div (t+1) 10
  have h := Nat.mod_add_div (t+b) 10
  rw [tDiv] at l
  rw [tbDiv] at h
  have rValue : r=1+2*a+b := by omega
  have rSmall : r+1<10 := by omega
  have rcSmall : r+c<10 := by omega
  rw [Nat.mod_eq_of_lt rSmall,Nat.mod_eq_of_lt rcSmall] at eq
  omega


private theorem low110_high011_bounds (u t r a b c : Nat)
    (aBit : a≤1) (bBit : b≤1) (cBit : c≤1)
    (uHigh : (u+a)/10=0) (tHigh : (t+b)/10=1) (rHigh : (r+c)/10=1)
    (et : t=(u+1)%10+(u+a)%10)
    (er : r=(t+1)%10+(t+b)%10) :
    6≤u ∧ u≤8 ∧ (u=6 → a=1 ∧ t=14 ∧ r=9+b) := by
  have uBound : u≤9 := by omega
  have tLower : 9≤t := by omega
  have rLower : 9≤r := by omega
  have notNine : u≠9 := by
    intro nine
    have aZero : a=0 := by omega
    have tNine : t=9 := by
      simpa only [nine,aZero,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] using et
    have bOne : b=1 := by omega
    have rZero : r=0 := by
      simpa only [tNine,bOne,Nat.reduceAdd,Nat.reduceMod] using er
    omega
  have uEight : u≤8 := by omega
  have lowSmall : u+1<10 := by omega
  have highSmall : u+a<10 := by omega
  rw [Nat.mod_eq_of_lt lowSmall,Nat.mod_eq_of_lt highSmall] at et
  have tValue : t=2*u+1+a := by omega
  have tBound : t≤18 := by omega
  have tDiv : (t+1)/10=1 := by omega
  have leftT := Nat.mod_add_div (t+1) 10
  have rightT := Nat.mod_add_div (t+b) 10
  rw [tDiv] at leftT
  rw [tHigh] at rightT
  have rBalance : r+20=2*t+1+b := by omega
  have tFourteen : 14≤t := by omega
  refine ⟨by omega,uEight,?_⟩
  intro six
  have aOne : a=1 := by omega
  have tFourteenExact : t=14 := by omega
  exact ⟨aOne,tFourteenExact,by omega⟩

private theorem zero_high110_scalar (u t r a b : Nat)
    (uBound : u≤10) (aBit : a≤1) (bBit : b≤1)
    (uHigh : (u+a)/10=1) (tHigh : (t+b)/10=1)
    (et : t=u%10+(u+a)%10)
    (er : r=(t+1)%10+(t+b)%10) :
    u=9 ∧ a=1 ∧ t=9 ∧ b=1 ∧ r=0 := by
  have uLower : 9≤u := by omega
  have notTen : u≠10 := by
    intro ten
    have modA : (10+a)%10=a := by omega
    have tSmall : t=a := by
      simpa only [ten,modA,Nat.reduceMod,Nat.zero_add] using et
    omega
  have nine : u=9 := by omega
  have aOne : a=1 := by omega
  have tNine : t=9 := by
    simpa only [nine,aOne,Nat.reduceAdd,Nat.reduceMod] using et
  have bOne : b=1 := by omega
  have rZero : r=0 := by
    simpa only [tNine,bOne,Nat.reduceAdd,Nat.reduceMod] using er
  exact ⟨nine,aOne,tNine,bOne,rZero⟩

private theorem zero_high101_scalar (u t r a b c : Nat)
    (uBound : u≤10) (aBit : a≤1) (bBit : b≤1) (cBit : c≤1)
    (uHigh : (u+a)/10=1) (tHigh : (t+b)/10=0) (rHigh : (r+c)/10=1)
    (et : t=u%10+(u+a)%10)
    (er : r=(t+1)%10+(t+b)%10) :
    u=9 ∧ a=1 ∧ t=9 ∧ b=0 ∧ r=9 ∧ c=1 := by
  have uLower : 9≤u := by omega
  have notTen : u≠10 := by
    intro ten
    have modA : (10+a)%10=a := by omega
    have tSmall : t=a := by
      simpa only [ten,modA,Nat.reduceMod,Nat.zero_add] using et
    have lowSmall : t+1<10 := by omega
    have highSmall : t+b<10 := by omega
    rw [Nat.mod_eq_of_lt lowSmall,Nat.mod_eq_of_lt highSmall] at er
    omega
  have nine : u=9 := by omega
  have aOne : a=1 := by omega
  have tNine : t=9 := by
    simpa only [nine,aOne,Nat.reduceAdd,Nat.reduceMod] using et
  have bZero : b=0 := by omega
  have rNine : r=9 := by
    simpa only [tNine,bZero,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] using er
  exact ⟨nine,aOne,tNine,bZero,rNine,by omega⟩

def FifteenLow011SixEntry (P U : Nat → Nat) (W L i : Nat) : Prop :=
  let T := nextColumns U L
  let R := nextColumns T L
  i<W ∧ Matched P W i 6 ∧ U i=15 ∧
    carry U i=0 ∧ carry T i=1 ∧ carry R i=1

def MatchedNineLow011Entry (P U : Nat → Nat) (W L i : Nat) : Prop :=
  let T := nextColumns U L
  let R := nextColumns T L
  i<W ∧ Matched P W i 9 ∧ U i=9 ∧ T i=9 ∧ R i=0 ∧
    carry U i=0 ∧ carry T i=1 ∧ carry R i=1 ∧
    carry U (L-(i+1))=1 ∧ carry T (L-(i+1))=1

def MatchedNineLow011HighExit (P U : Nat → Nat) (W L i : Nat) : Prop :=
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  MatchedNineLow011Entry P U W L i ∧
    ((Q i=1 ∧ ZeroNineAlternatingFrame P U W L (i+1) ∧
      Matched P W (i+1) 0 ∧ ZeroNineFirstExit P U W L (i+1)) ∨
     (ZeroNineHighExit P U W L (i+1) ∧
      Q i=1+(R (i+1)+carry R (L-((i+1)+1)))/10))

def MatchedNineLow010TripleNine (P U : Nat → Nat) (W L i : Nat) : Prop :=
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  i+1<W ∧ Matched P W i 9 ∧
    U i=9 ∧ T i=9 ∧ R i=9 ∧ Q i=9 ∧
    carry U i=0 ∧ carry T i=1 ∧ carry R i=0 ∧
    carry U (L-(i+1))=1 ∧ carry T (L-(i+1))=0 ∧
    carry R (L-(i+1))=1

def FifteenSixSuccessorReduction (P U : Nat → Nat) (W L i : Nat) : Prop :=
  let j := i+1
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let a := carry U (L-(j+1))
  let b := carry T (L-(j+1))
  let c := carry R (L-(j+1))
  T i=10 ∧ R i=2 ∧
    carry U (L-(i+1))=0 ∧ carry T (L-(i+1))=1 ∧ carry R (L-(i+1))=1 ∧
    j<W ∧ ∃ nextBase, nextBase≤2 ∧ Matched P W j nextBase ∧ U j=6+nextBase ∧
    carry U j=1 ∧ carry T j=1 ∧ carry R j=0 ∧
    a≤1 ∧ b≤1 ∧ c≤1 ∧
    T j=(U j+1)%10+(U j+a)%10 ∧
    R j=(T j+1)%10+(T j+b)%10 ∧
    Q j=R j%10+(R j+c)%10 ∧
    (U j+a)/10=0 ∧ (T j+b)/10=1 ∧ (R j+c)/10=1 ∧
    (nextBase=0 →
      ((U j=6 ∧ T j=14 ∧ R j=10 ∧ Q j=0 ∧ a=1 ∧ b=1 ∧ c=0 ∧
        MatchedNineLow011HighExit P U W L (j+1)) ∨
       (U j=6 ∧ T j=14 ∧ R j=9 ∧ Q j=9 ∧ a=1 ∧ b=0 ∧ c=1 ∧
        MatchedNineLow010TripleNine P U W L (j+1))))

theorem same_matched_nine_low011_finite_high_exit
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ j,j<W+1 → nextColumns P W j=U j) (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (state : MatchedNineLow011Entry P U W L i) :
    MatchedNineLow011HighExit P U W L i := by
  have retained := state
  obtain ⟨inside,matched,uNine,tNine,rZero,ul,tl,rl,uh,th⟩ := state
  have step := zero_nine_raw_step P U W L i 9 1 hP hU hT hR hLW hGrowP hPU hP0
    hcU hcT hcR inside (Or.inr rfl) (by decide) matched uNine tNine rZero ul tl rl uh th
  refine ⟨retained,?_⟩
  rcases step with ⟨qOne,next,alternating⟩ | ⟨_matched,exit,qExit⟩
  · have nextZero : Matched P W (i+1) 0 := by
      rcases alternating with ⟨wrong,_next⟩ | ⟨_here,result⟩
      · have nineValue := matched.1
        have zeroValue := wrong.1
        omega
      · exact result
    exact Or.inl ⟨qOne,next,nextZero,
      same_zero_nine_low010_has_finite_first_exit P U W L (i+1)
        hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR next⟩
  · exact Or.inr ⟨exit,qExit⟩

private theorem same_zero_six_split
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ j,j<W+1 → nextColumns P W j=U j) (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (inside : i<W) (matched : Matched P W i 0)
    (uSix : U i=6) (tFourteen : nextColumns U L i=14)
    (ul : carry U i=1) (tl : carry (nextColumns U L) i=1)
    (rl : carry (nextColumns (nextColumns U L) L) i=0)
    (uh : carry U (L-(i+1))=1)
    (rValue : nextColumns (nextColumns U L) L i=
      9+carry (nextColumns U L) (L-(i+1)))
    (rHigh : (nextColumns (nextColumns U L) L i+
      carry (nextColumns (nextColumns U L) L) (L-(i+1)))/10=1) :
    ((nextColumns (nextColumns U L) L i=10 ∧
      nextColumns (nextColumns (nextColumns U L) L) L i=0 ∧
      carry (nextColumns U L) (L-(i+1))=1 ∧
      carry (nextColumns (nextColumns U L) L) (L-(i+1))=0 ∧
      MatchedNineLow011HighExit P U W L (i+1)) ∨
     (nextColumns (nextColumns U L) L i=9 ∧
      nextColumns (nextColumns (nextColumns U L) L) L i=9 ∧
      carry (nextColumns U L) (L-(i+1))=0 ∧
      carry (nextColumns (nextColumns U L) L) (L-(i+1))=1 ∧
      MatchedNineLow010TripleNine P U W L (i+1))) := by
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let j := i+1
  let bCurrent := carry T (L-j)
  let cCurrent := carry R (L-j)
  let a := carry U (L-(j+1))
  let b := carry T (L-(j+1))
  let c := carry R (L-(j+1))
  change Admissible L T at hT
  change Admissible L R at hR
  change carry T L=0 at hcT
  change carry R L=0 at hcR
  change T i=14 at tFourteen
  change carry T i=1 at tl
  change carry R i=0 at rl
  change R i=9+bCurrent at rValue
  change (R i+cCurrent)/10=1 at rHigh
  have pBit := row_bit P W (W-i) hP (Nat.sub_le _ _)
  have pValue := matched.1
  have notHead : P i≠10 := by omega
  have room : j<W := room_after_nonhead P W i hP inside hP0 notHead
  have jL : j<L := by omega
  have bCurrentBit : bCurrent≤1 := row_bit T L (L-j) hT (Nat.sub_le _ _)
  have cCurrentBit : cCurrent≤1 := row_bit R L (L-j) hR (Nat.sub_le _ _)
  have aBit : a≤1 := row_bit U L (L-(j+1)) hU (Nat.sub_le _ _)
  have bBit : b≤1 := row_bit T L (L-(j+1)) hT (Nat.sub_le _ _)
  have cBit : c≤1 := row_bit R L (L-(j+1)) hR (Nat.sub_le _ _)
  have nextULow : carry U j=0 := by
    have step := row_low U i
    change carry U j=(U i+carry U i)/10 at step
    simpa only [uSix,ul,Nat.reduceAdd,Nat.reduceDiv] using step
  have nextTLow : carry T j=1 := by
    have step := row_low T i
    change carry T j=(T i+carry T i)/10 at step
    simpa only [tFourteen,tl,Nat.reduceAdd,Nat.reduceDiv] using step
  have uEquation : (U j+a)/10=1 := by
    have step := row_high U L j hU jL
    change carry U (L-(i+1))=(U j+a)/10 at step
    rw [uh] at step
    exact step.symm
  have tEquation : (T j+b)/10=bCurrent := by
    have step := row_high T L j hT jL
    change bCurrent=(T j+b)/10 at step
    exact step.symm
  have rEquation : (R j+c)/10=cCurrent := by
    have step := row_high R L j hR jL
    change cCurrent=(R j+c)/10 at step
    exact step.symm
  have et : T j=U j%10+(U j+a)%10 := by
    have step := row_ng U L j hU jL hcU
    change T j=(U j+carry U j)%10+(U j+a)%10 at step
    simpa only [nextULow,Nat.add_zero] using step
  have er : R j=(T j+1)%10+(T j+b)%10 := by
    have step := row_ng T L j hT jL hcT
    change R j=(T j+carry T j)%10+(T j+b)%10 at step
    simpa only [nextTLow] using step
  have phase := (same_matched_ancestor_phase_step P U W i 0 hP room
    hGrowP hPU (by decide) matched).2
  change (∃ nextBase,nextBase≤9 ∧ Matched P W j nextBase ∧ U j=0+nextBase) ∨
    (LowerMismatch P W j ∧ U j+1=0) ∨
    (UpperMismatch P W j ∧ U j=0+10) at phase
  have boundAndMatch : U j≤10 ∧ (U j=9 → Matched P W j 9) := by
    rcases phase with ⟨nextBase,bounded,nextMatched,emission⟩ |
      ⟨_lower,emission⟩ | ⟨_upper,emission⟩
    · refine ⟨by omega,?_⟩
      intro nine
      have baseNine : nextBase=9 := by omega
      simpa only [baseNine] using nextMatched
    · omega
    · refine ⟨by omega,?_⟩
      intro nine
      omega
  have casesB : bCurrent=0 ∨ bCurrent=1 := by omega
  rcases casesB with bZero | bOne
  · have rNine : R i=9 := by omega
    have cOne : cCurrent=1 := by omega
    have th : (T j+b)/10=0 := tEquation.trans bZero
    have rh : (R j+c)/10=1 := rEquation.trans cOne
    obtain ⟨uNine,aOne,tNine,nextBZero,nextRNine,nextCOne⟩ :=
      zero_high101_scalar (U j) (T j) (R j) a b c boundAndMatch.1
        aBit bBit cBit uEquation th rh et er
    have nextRLow : carry R j=0 := by
      have step := row_low R i
      change carry R j=(R i+carry R i)/10 at step
      simpa only [rNine,rl,Nat.add_zero,Nat.reduceDiv] using step
    have qNine : Q i=9 := by
      have step := row_ng R L i hR (by omega) hcR
      change Q i=(R i+carry R i)%10+(R i+cCurrent)%10 at step
      simpa only [rNine,rl,cOne,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] using step
    have nextQNine : Q j=9 := by
      have step := row_ng R L j hR jL hcR
      change Q j=(R j+carry R j)%10+(R j+c)%10 at step
      simpa only [nextRNine,nextRLow,nextCOne,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] using step
    have nextMatch := boundAndMatch.2 uNine
    have nextPBit := row_bit P W (W-j) hP (Nat.sub_le _ _)
    have nextPValue := nextMatch.1
    have nextNotHead : P j≠10 := by omega
    have extra : j+1<W := room_after_nonhead P W j hP room hP0 nextNotHead
    exact Or.inr ⟨rNine,qNine,bZero,cOne,
      ⟨extra,nextMatch,uNine,tNine,nextRNine,nextQNine,
        nextULow,nextTLow,nextRLow,aOne,nextBZero,nextCOne⟩⟩
  · have rTen : R i=10 := by omega
    have th : (T j+b)/10=1 := tEquation.trans bOne
    obtain ⟨uNine,aOne,tNine,nextBOne,nextRZero⟩ :=
      zero_high110_scalar (U j) (T j) (R j) a b boundAndMatch.1
        aBit bBit uEquation th et er
    have cZero : cCurrent=0 := by omega
    have nextRLow : carry R j=1 := by
      have step := row_low R i
      change carry R j=(R i+carry R i)/10 at step
      simpa only [rTen,rl,Nat.add_zero,Nat.reduceDiv] using step
    have qZero : Q i=0 := by
      have step := row_ng R L i hR (by omega) hcR
      change Q i=(R i+carry R i)%10+(R i+cCurrent)%10 at step
      simpa only [rTen,rl,cZero,Nat.add_zero,Nat.reduceMod] using step
    have nextMatch := boundAndMatch.2 uNine
    have nextEntry : MatchedNineLow011Entry P U W L j :=
      ⟨room,nextMatch,uNine,tNine,nextRZero,nextULow,nextTLow,nextRLow,aOne,nextBOne⟩
    exact Or.inl ⟨rTen,qZero,bOne,cZero,
      same_matched_nine_low011_finite_high_exit P U W L j
        hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR nextEntry⟩

theorem same_matched_six_fifteen_current_six_reduction
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ j,j<W+1 → nextColumns P W j=U j) (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (entry : FifteenLow011SixEntry P U W L i)
    (qSix : nextColumns (nextColumns (nextColumns U L) L) L i=6) :
    FifteenSixSuccessorReduction P U W L i := by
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
  change Q i=6 at qSix
  change i<W ∧ Matched P W i 6 ∧ U i=15 ∧
    carry U i=0 ∧ carry T i=1 ∧ carry R i=1 at entry
  obtain ⟨inside,matched,uFifteen,ul,tl,rl⟩ := entry
  have iL : i<L := by omega
  have currentT : T i=15%10+(15+carry U (L-(i+1)))%10 := by
    have step := row_ng U L i hU iL hcU
    change T i=(U i+carry U i)%10+(U i+carry U (L-(i+1)))%10 at step
    simpa only [uFifteen,ul,Nat.add_zero] using step
  have currentR : R i=(T i+1)%10+(T i+carry T (L-(i+1)))%10 := by
    have step := row_ng T L i hT iL hcT
    change R i=(T i+carry T i)%10+(T i+carry T (L-(i+1)))%10 at step
    simpa only [tl] using step
  have currentQ : (R i+1)%10+(R i+carry R (L-(i+1)))%10=6 := by
    have step := row_ng R L i hR iL hcR
    change Q i=(R i+carry R i)%10+(R i+carry R (L-(i+1)))%10 at step
    rw [qSix,rl] at step
    exact step.symm
  obtain ⟨tTen,rTwo,uh,th,rh⟩ := current_six_scalar
    (T i) (R i) (carry U (L-(i+1))) (carry T (L-(i+1))) (carry R (L-(i+1)))
    (row_bit U L (L-(i+1)) hU (Nat.sub_le _ _))
    (row_bit T L (L-(i+1)) hT (Nat.sub_le _ _))
    (row_bit R L (L-(i+1)) hR (Nat.sub_le _ _))
    currentT currentR currentQ
  have pBit := row_bit P W (W-i) hP (Nat.sub_le _ _)
  have pValue := matched.1
  have different : P i≠10 := by omega
  have jInside : j<W := room_after_nonhead P W i hP inside hP0 different
  have jL : j<L := by omega
  have jlU : carry U j=1 := by
    have step := row_low U i
    change carry U j=(U i+carry U i)/10 at step
    simpa only [uFifteen,ul,Nat.reduceAdd,Nat.reduceDiv] using step
  have jlT : carry T j=1 := by
    have step := row_low T i
    change carry T j=(T i+carry T i)/10 at step
    simpa only [tTen,tl,Nat.reduceAdd,Nat.reduceDiv] using step
  have jlR : carry R j=0 := by
    have step := row_low R i
    change carry R j=(R i+carry R i)/10 at step
    simpa only [rTwo,rl,Nat.reduceAdd,Nat.reduceDiv] using step
  have aBit : a≤1 := row_bit U L (L-(j+1)) hU (Nat.sub_le _ _)
  have bBit : b≤1 := row_bit T L (L-(j+1)) hT (Nat.sub_le _ _)
  have cBit : c≤1 := row_bit R L (L-(j+1)) hR (Nat.sub_le _ _)
  have uHigh : (U j+a)/10=0 := by
    have step := row_high U L j hU jL
    change carry U (L-(i+1))=(U j+a)/10 at step
    rw [uh] at step
    exact step.symm
  have tHigh : (T j+b)/10=1 := by
    have step := row_high T L j hT jL
    change carry T (L-(i+1))=(T j+b)/10 at step
    rw [th] at step
    exact step.symm
  have rHigh : (R j+c)/10=1 := by
    have step := row_high R L j hR jL
    change carry R (L-(i+1))=(R j+c)/10 at step
    rw [rh] at step
    exact step.symm
  have et : T j=(U j+1)%10+(U j+a)%10 := by
    have step := row_ng U L j hU jL hcU
    change T j=(U j+carry U j)%10+(U j+a)%10 at step
    simpa only [jlU] using step
  have er : R j=(T j+1)%10+(T j+b)%10 := by
    have step := row_ng T L j hT jL hcT
    change R j=(T j+carry T j)%10+(T j+b)%10 at step
    simpa only [jlT] using step
  have eq : Q j=R j%10+(R j+c)%10 := by
    have step := row_ng R L j hR jL hcR
    change Q j=(R j+carry R j)%10+(R j+c)%10 at step
    simpa only [jlR,Nat.add_zero] using step
  obtain ⟨uLower,uUpper,atSix⟩ := low110_high011_bounds
    (U j) (T j) (R j) a b c aBit bBit cBit uHigh tHigh rHigh et er
  have phase := (same_matched_ancestor_phase_step P U W i 6 hP jInside
    hGrowP hPU (by decide) matched).2
  change (∃ nextBase,nextBase≤9 ∧ Matched P W j nextBase ∧ U j=6+nextBase) ∨
    (LowerMismatch P W j ∧ U j+1=6) ∨
    (UpperMismatch P W j ∧ U j=6+10) at phase
  have selected : ∃ nextBase,nextBase≤2 ∧ Matched P W j nextBase ∧ U j=6+nextBase := by
    rcases phase with ⟨nextBase,_bounded,nextMatched,emission⟩ |
      ⟨_lower,emission⟩ | ⟨_upper,emission⟩
    · exact ⟨nextBase,by omega,nextMatched,emission⟩
    · omega
    · omega
  obtain ⟨nextBase,bounded,nextMatched,emission⟩ := selected
  refine ⟨tTen,rTwo,uh,th,rh,jInside,nextBase,bounded,nextMatched,emission,
    jlU,jlT,jlR,aBit,bBit,cBit,et,er,eq,uHigh,tHigh,rHigh,?_⟩
  intro zero
  have uSix : U j=6 := by omega
  obtain ⟨aOne,tFourteen,rValue⟩ := atSix uSix
  have matchedZero : Matched P W j 0 := by
    simpa only [zero] using nextMatched
  have split := same_zero_six_split P U W L j hP hU hT hR hLW hGrowP hPU hP0
    hcU hcT hcR jInside matchedZero uSix tFourteen jlU jlT jlR aOne rValue rHigh
  rcases split with ⟨rTen,qZero,bOne,cZero,ports⟩ | ⟨rNine,qNine,bZero,cOne,ports⟩
  · exact Or.inl ⟨uSix,tFourteen,rTen,qZero,aOne,bOne,cZero,ports⟩
  · exact Or.inr ⟨uSix,tFourteen,rNine,qNine,aOne,bZero,cOne,ports⟩

#check same_matched_nine_low011_finite_high_exit
#print axioms same_matched_nine_low011_finite_high_exit
#check same_matched_six_fifteen_current_six_reduction
#print axioms same_matched_six_fifteen_current_six_reduction

end P196.Research.OneEightLow111FifteenSixReduction
