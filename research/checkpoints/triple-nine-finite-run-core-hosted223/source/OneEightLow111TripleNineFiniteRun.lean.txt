import OneEightLow111ZeroNineFiniteRun

namespace P196.Research.OneEightLow111TripleNineFiniteRun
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

private theorem low010_high101_scalar (u t r q a b c : Nat)
    (uBound : u≤18) (aBit : a≤1) (bBit : b≤1) (cBit : c≤1)
    (uHigh : (u+a)/10=1) (tHigh : (t+b)/10=0) (rHigh : (r+c)/10=1)
    (et : t=u%10+(u+a)%10)
    (er : r=(t+1)%10+(t+b)%10)
    (eq : q=r%10+(r+c)%10) :
    (u=9 ∧ a=1 ∧ t=9 ∧ b=0 ∧ r=9 ∧ c=1 ∧ q=9) ∨
    (12≤u ∧ u≤14) := by
  have uLower : 9≤u := by omega
  by_cases nine : u=9
  · have aOne : a=1 := by omega
    have tNine : t=9 := by
      simpa only [nine,aOne,Nat.reduceAdd,Nat.reduceMod] using et
    have bZero : b=0 := by omega
    have rNine : r=9 := by
      simpa only [tNine,bZero,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] using er
    have cOne : c=1 := by omega
    have qNine : q=9 := by
      simpa only [rNine,cOne,Nat.reduceAdd,Nat.reduceMod] using eq
    exact Or.inl ⟨nine,aOne,tNine,bZero,rNine,cOne,qNine⟩
  · have uTen : 10≤u := by omega
    have uDiv : u/10=1 := by omega
    have leftU := Nat.mod_add_div u 10
    have rightU := Nat.mod_add_div (u+a) 10
    rw [uDiv] at leftU
    rw [uHigh] at rightU
    have tBalance : t+20=2*u+a := by omega
    have tBound : t≤9 := by omega
    have tFour : 4≤t := by
      by_cases enough : 4≤t
      · exact enough
      · have lowSmall : t+1<10 := by omega
        have highSmall : t+b<10 := by omega
        rw [Nat.mod_eq_of_lt lowSmall,Nat.mod_eq_of_lt highSmall] at er
        omega
    exact Or.inr ⟨by omega,by omega⟩

def TripleNineAlternatingFrame (P U : Nat → Nat) (W L i : Nat) : Prop :=
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  i<W ∧ (Matched P W i 0 ∨ Matched P W i 9) ∧
    U i=9 ∧ T i=9 ∧ R i=9 ∧ Q i=9 ∧
    carry U i=0 ∧ carry T i=1 ∧ carry R i=0 ∧
    carry U (L-(i+1))=1 ∧ carry T (L-(i+1))=0 ∧
    carry R (L-(i+1))=1

def TripleNineHighExit (P U : Nat → Nat) (W L j : Nat) : Prop :=
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let a := carry U (L-(j+1))
  let b := carry T (L-(j+1))
  let c := carry R (L-(j+1))
  j+1<W ∧
    ∃ exitBase, 3≤exitBase ∧ exitBase≤5 ∧ Matched P W j exitBase ∧ U j=9+exitBase ∧
    carry U j=0 ∧ carry T j=1 ∧ carry R j=0 ∧
    carry U (L-j)=1 ∧ carry T (L-j)=0 ∧ carry R (L-j)=1 ∧
    a≤1 ∧ b≤1 ∧ c≤1 ∧
    T j=U j%10+(U j+a)%10 ∧
    R j=(T j+1)%10+(T j+b)%10 ∧
    Q j=R j%10+(R j+c)%10 ∧
    (U j+a)/10=1 ∧ (T j+b)/10=0 ∧ (R j+c)/10=1

def TripleNineFirstExit (P U : Nat → Nat) (W L i : Nat) : Prop :=
  ∃ finish, i≤finish ∧ finish+2<W ∧
    (∀ s, i≤s → s≤finish → TripleNineAlternatingFrame P U W L s) ∧
    (∀ s, i≤s → s<finish → ZeroNineAlternatingEdge P W s) ∧
    Matched P W finish 9 ∧ TripleNineHighExit P U W L (finish+1)

theorem same_triple_nine_low010_step
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ j, j<W+1 → nextColumns P W j=U j) (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (state : TripleNineAlternatingFrame P U W L i) :
    (TripleNineAlternatingFrame P U W L (i+1) ∧ ZeroNineAlternatingEdge P W i) ∨
    (Matched P W i 9 ∧ TripleNineHighExit P U W L (i+1)) := by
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
  change i<W ∧ (Matched P W i 0 ∨ Matched P W i 9) ∧
    U i=9 ∧ T i=9 ∧ R i=9 ∧ Q i=9 ∧
    carry U i=0 ∧ carry T i=1 ∧ carry R i=0 ∧
    carry U (L-(i+1))=1 ∧ carry T (L-(i+1))=0 ∧
    carry R (L-(i+1))=1 at state
  obtain ⟨inside,alternatives,uNine,tNine,rNine,_qNine,ul,tl,rl,uh,th,rh⟩ := state
  have selectedBase : ∃ base, (base=0 ∨ base=9) ∧ Matched P W i base := by
    rcases alternatives with zero | nine
    · exact ⟨0,Or.inl rfl,zero⟩
    · exact ⟨9,Or.inr rfl,nine⟩
  obtain ⟨base,bases,matched⟩ := selectedBase
  have baseBound : base≤9 := by rcases bases with zero | nine <;> omega
  have pBit := row_bit P W (W-i) hP (Nat.sub_le _ _)
  have pValue := matched.1
  have different : P i≠10 := by rcases bases with zero | nine <;> omega
  have room : j<W := room_after_nonhead P W i hP inside hP0 different
  have jL : j<L := by omega
  have nextULow : carry U j=0 := by
    have equation := row_low U i
    change carry U j=(U i+carry U i)/10 at equation
    simpa only [uNine,ul,Nat.add_zero,Nat.reduceDiv] using equation
  have nextTLow : carry T j=1 := by
    have equation := row_low T i
    change carry T j=(T i+carry T i)/10 at equation
    simpa only [tNine,tl,Nat.reduceAdd,Nat.reduceDiv] using equation
  have nextRLow : carry R j=0 := by
    have equation := row_low R i
    change carry R j=(R i+carry R i)/10 at equation
    simpa only [rNine,rl,Nat.add_zero,Nat.reduceDiv] using equation
  have aBit : a≤1 := row_bit U L (L-(j+1)) hU (Nat.sub_le _ _)
  have bBit : b≤1 := row_bit T L (L-(j+1)) hT (Nat.sub_le _ _)
  have cBit : c≤1 := row_bit R L (L-(j+1)) hR (Nat.sub_le _ _)
  have uBound : U j≤18 := by
    have bound := hU.2.2.1 j jL
    omega
  have uHigh : (U j+a)/10=1 := by
    have equation := row_high U L j hU jL
    change carry U (L-(i+1))=(U j+a)/10 at equation
    rw [uh] at equation
    exact equation.symm
  have tHigh : (T j+b)/10=0 := by
    have equation := row_high T L j hT jL
    change carry T (L-(i+1))=(T j+b)/10 at equation
    rw [th] at equation
    exact equation.symm
  have rHigh : (R j+c)/10=1 := by
    have equation := row_high R L j hR jL
    change carry R (L-(i+1))=(R j+c)/10 at equation
    rw [rh] at equation
    exact equation.symm
  have et : T j=U j%10+(U j+a)%10 := by
    have equation := row_ng U L j hU jL hcU
    change T j=(U j+carry U j)%10+(U j+a)%10 at equation
    simpa only [nextULow,Nat.add_zero] using equation
  have er : R j=(T j+1)%10+(T j+b)%10 := by
    have equation := row_ng T L j hT jL hcT
    change R j=(T j+carry T j)%10+(T j+b)%10 at equation
    simpa only [nextTLow] using equation
  have eq : Q j=R j%10+(R j+c)%10 := by
    have equation := row_ng R L j hR jL hcR
    change Q j=(R j+carry R j)%10+(R j+c)%10 at equation
    simpa only [nextRLow,Nat.add_zero] using equation
  have scalar := low010_high101_scalar (U j) (T j) (R j) (Q j) a b c
    uBound aBit bBit cBit uHigh tHigh rHigh et er eq
  have uLower : 9≤U j := by omega
  have phase := (same_matched_ancestor_phase_step P U W i base hP room
    hGrowP hPU baseBound matched).2
  change (∃ nextBase, nextBase≤9 ∧ Matched P W j nextBase ∧ U j=base+nextBase) ∨
    (LowerMismatch P W j ∧ U j+1=base) ∨
    (UpperMismatch P W j ∧ U j=base+10) at phase
  have selected : ∃ nextBase, nextBase≤9 ∧ Matched P W j nextBase ∧ U j=base+nextBase := by
    rcases phase with normal | ⟨_lower,emission⟩ | ⟨_upper,emission⟩
    · exact normal
    · omega
    · rcases bases with zero | nine
      · rcases scalar with ⟨value,_ports⟩ | ⟨lower,_upperBound⟩ <;> omega
      · omega
  obtain ⟨nextBase,bounded,nextMatched,emission⟩ := selected
  rcases scalar with ⟨nextNine,aOne,nextTNine,bZero,nextRNine,cOne,nextQNine⟩ |
    ⟨highLower,highUpper⟩
  · have edge : ZeroNineAlternatingEdge P W i := by
      rcases bases with zero | nine
      · have nextBaseNine : nextBase=9 := by omega
        exact Or.inl ⟨by simpa only [zero] using matched,
          by simpa only [nextBaseNine] using nextMatched⟩
      · have nextBaseZero : nextBase=0 := by omega
        exact Or.inr ⟨by simpa only [nine] using matched,
          by simpa only [nextBaseZero] using nextMatched⟩
    have nextAlternatives : Matched P W j 0 ∨ Matched P W j 9 := by
      rcases edge with ⟨_current,next⟩ | ⟨_current,next⟩
      · exact Or.inr next
      · exact Or.inl next
    exact Or.inl ⟨⟨room,nextAlternatives,nextNine,nextTNine,nextRNine,nextQNine,
      nextULow,nextTLow,nextRLow,aOne,bZero,cOne⟩,edge⟩
  · have baseNine : base=9 := by rcases bases with zero | nine <;> omega
    have currentNine : Matched P W i 9 := by simpa only [baseNine] using matched
    have exitLower : 3≤nextBase := by omega
    have exitUpper : nextBase≤5 := by omega
    have exitEmission : U j=9+nextBase := by omega
    have nextPBit := row_bit P W (W-j) hP (Nat.sub_le _ _)
    have nextPValue := nextMatched.1
    have nextDifferent : P j≠10 := by omega
    have extra : j+1<W := room_after_nonhead P W j hP room hP0 nextDifferent
    exact Or.inr ⟨currentNine,⟨extra,nextBase,exitLower,exitUpper,nextMatched,exitEmission,
      nextULow,nextTLow,nextRLow,uh,th,rh,aBit,bBit,cBit,et,er,eq,uHigh,tHigh,rHigh⟩⟩

theorem same_triple_nine_low010_has_finite_first_exit
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ j, j<W+1 → nextColumns P W j=U j) (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (state : TripleNineAlternatingFrame P U W L i) :
    TripleNineFirstExit P U W L i := by
  have descend : ∀ fuel k, W-k=fuel →
      TripleNineAlternatingFrame P U W L k → TripleNineFirstExit P U W L k := by
    intro fuel
    induction fuel using Nat.strongRecOn with
    | ind fuel ih =>
      intro k measured current
      have retainedCurrent := current
      have step := same_triple_nine_low010_step P U W L k
        hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR current
      rcases step with ⟨next,edge⟩ | ⟨currentNine,exit⟩
      · have nextInside : k+1<W := next.1
        have smaller : W-(k+1)<fuel := by omega
        obtain ⟨finish,after,room,states,edges,atNine,finalPorts⟩ :=
          ih (W-(k+1)) smaller (k+1) rfl next
        refine ⟨finish,by omega,room,?_,?_,atNine,finalPorts⟩
        · intro s startBound endBound
          by_cases first : s=k
          · simpa only [first] using retainedCurrent
          · exact states s (by omega) endBound
        · intro s startBound endBound
          by_cases first : s=k
          · simpa only [first] using edge
          · exact edges s (by omega) endBound
      · have room : k+2<W := by
          have saved := exit.1
          omega
        refine ⟨k,Nat.le_refl k,room,?_,?_,currentNine,exit⟩
        · intro s lower upper
          have equal : s=k := by omega
          simpa only [equal] using retainedCurrent
        · intro s lower upper
          omega
  exact descend (W-i) i rfl state

theorem same_matched_nine_triple_nine_has_finite_first_exit
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ j, j<W+1 → nextColumns P W j=U j) (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (state : ((i)+1<W ∧ (P (i)=9+9*carry P (W-(i)) ∧ carry P ((i)+1)=carry P (W-(i))) ∧
U (i)=9 ∧
(nextColumns U L) (i)=9 ∧
(nextColumns (nextColumns U L) L) (i)=9 ∧
(nextColumns (nextColumns (nextColumns U L) L) L) (i)=9 ∧
carry U (i)=0 ∧
carry (nextColumns U L) (i)=1 ∧
carry (nextColumns (nextColumns U L) L) (i)=0 ∧
carry U (L-((i)+1))=1 ∧
carry (nextColumns U L) (L-((i)+1))=0 ∧
carry (nextColumns (nextColumns U L) L) (L-((i)+1))=1 )) :
    TripleNineFirstExit P U W L i := by
  obtain ⟨room,matched,uNine,tNine,rNine,qNine,ul,tl,rl,uh,th,rh⟩ := state
  have current : TripleNineAlternatingFrame P U W L i :=
    ⟨by omega,Or.inr matched,uNine,tNine,rNine,qNine,ul,tl,rl,uh,th,rh⟩
  exact same_triple_nine_low010_has_finite_first_exit
    P U W L i hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR current

#check same_triple_nine_low010_step
#print axioms same_triple_nine_low010_step
#check same_triple_nine_low010_has_finite_first_exit
#print axioms same_triple_nine_low010_has_finite_first_exit
#check same_matched_nine_triple_nine_has_finite_first_exit
#print axioms same_matched_nine_triple_nine_has_finite_first_exit
end P196.Research.OneEightLow111TripleNineFiniteRun

namespace P196.Research.OneEightLow111TripleNineLocalCompatibility
set_option autoImplicit false

/-
These are two scalar-row compatibility witnesses only. They refute the
proposed local implication "next U must be 9" at a matched9 predecessor.
They do not construct an Admissible reflected word or a global orbit.
No canonical future-boundary premise is asserted.
-/
example :
    (12 : Nat)≤18 ∧ (0 : Nat)≤1 ∧ (0 : Nat)≤1 ∧ (1 : Nat)≤1 ∧
    (12+0)/10=1 ∧ (4+0)/10=0 ∧ (9+1)/10=1 ∧
    4=12%10+(12+0)%10 ∧
    9=(4+1)%10+(4+0)%10 ∧
    9=9%10+(9+1)%10 ∧
    12=9+3 ∧ (12 : Nat)≠9 := by decide

example :
    (12 : Nat)≤18 ∧ (1 : Nat)≤1 ∧ (0 : Nat)≤1 ∧ (0 : Nat)≤1 ∧
    (12+1)/10=1 ∧ (5+0)/10=0 ∧ (11+0)/10=1 ∧
    5=12%10+(12+1)%10 ∧
    11=(5+1)%10+(5+0)%10 ∧
    2=11%10+(11+0)%10 ∧
    12=9+3 ∧ (12 : Nat)≠9 := by decide

end P196.Research.OneEightLow111TripleNineLocalCompatibility
