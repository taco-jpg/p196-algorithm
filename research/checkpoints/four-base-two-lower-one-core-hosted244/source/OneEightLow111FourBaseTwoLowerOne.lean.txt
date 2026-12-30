import OneEightLow111FourLowerFiniteExit

namespace P196.Research.OneEightLow111FourBaseTwoLowerOne
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.NineMatchedAncestorPorts
open P196.Research.ActualAncestorPhaseClosure
open P196.Research.OneEightLow111SmallSurvivorSuccessor
open P196.Research.OneEightLow111FourLowerFiniteExit
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

/- SOURCE_ONLY_UNCOMPILED.
   Refine the SAME selected matched-base2 exit of source242.
   The next phase is forced LowerMismatch/U1, with actual outgoing lows000.
   One head10-derived future row excludes Q12/13/14 at that U1 row.
   Q15/16/17/18 retain their distinct actual reflected bits011/100/101/110.
   The Q15 branch retains its actual Lower-U9/T18/R16-or17 successor.
   No canonical reset, unqualified corridor reentry, or native admission is claimed.
   The five row/room helpers immediately below are exact source242 copies:
   they receive no new proof credit. -/

private theorem row_bit (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i ≤ N) : carry X i ≤ 1 :=
  carry_bounded X N hX.2.2.1 i hi

private theorem row_high (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i < N) :
    carry X (N-i) = (X i+carry X (N-(i+1)))/10 := by
  have index : N-1-i=N-(i+1) := by omega
  simpa only [index] using (folded_carry_transition X N i hi hX.2.2.2.1).2

private theorem row_low (X : Nat → Nat) (i : Nat) :
    carry X (i+1)=(X i+carry X i)/10 := rfl

private theorem row_ng (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i<N) (hc : carry X N=0) :
    nextColumns X N i=(X i+carry X i)%10+
      (X i+carry X (N-(i+1)))%10 := by
  have index : N-1-i=N-(i+1) := by omega
  simpa only [index] using folded_emission_no_overflow X N i hi hX.2.2.2.1 hc

private theorem room_after_nonhead (P : Nat → Nat) (W i : Nat)
    (hP : Admissible W P) (inside : i<W) (head : P 0=10) (other : P i≠10) :
    i+1<W := by
  by_cases room : i+1<W
  · exact room
  · have terminal : W=i+1 := by omega
    have reflection := hP.2.2.2.1 i inside
    have index : W-1-i=0 := by omega
    rw [index,head] at reflection
    exact False.elim (other reflection)


private theorem inside_extended (W L k : Nat) (width : L=W+1) (inside : k<W) :
    k<L := by omega

private theorem base_of_twelve (base u : Nat) (sum : u=base+10) (value : u=12) :
    base=2 := by omega

private theorem two_not_small (base : Nat) (two : base=2) (small : base=0 ∨ base=1) :
    False := by omega

private theorem two_not_four (base : Nat) (two : base=2) (four : base=4) :
    False := by omega

private theorem matched_two_positive (u base : Nat) (sum : u=2+base) :
    1≤u := by omega

private theorem lower_two_positive (u : Nat) (sum : u+1=2) :
    1≤u := by omega

private theorem upper_two_positive (u : Nat) (value : u=2+10) :
    1≤u := by omega

private theorem one_not_matched_two (u base : Nat) (one : u=1) (sum : u=2+base) :
    False := by omega

private theorem one_not_upper_two (u : Nat) (one : u=1) (value : u=2+10) :
    False := by omega

private theorem low100_high000_forces_one
    (u t r q a b c : Nat) (positive : 1≤u)
    (highU : (u+a)/10=0) (highT : (t+b)/10=0) (highR : (r+c)/10=0)
    (tRow : t=(u+1)%10+(u+a)%10)
    (rRow : r=t%10+(t+b)%10)
    (qRow : q=r%10+(r+c)%10) :
    u=1 ∧ t=3+a ∧ r=6+2*a+b ∧ q=12+4*a+2*b+c ∧ r+c<10 ∧
      (u+1)/10=0 ∧ t/10=0 ∧ r/10=0 := by
  have uaSmall : u+a<10 := by omega
  have tbSmall : t+b<10 := by omega
  have rcSmall : r+c<10 := by omega
  have tSmall : t<10 := by omega
  have rSmall : r<10 := by omega
  have rForm : r=2*t+b := by
    rw [Nat.mod_eq_of_lt tSmall,Nat.mod_eq_of_lt tbSmall] at rRow
    omega
  have tBound : t≤4 := by omega
  have uBound : u≤9 := by omega
  have uOne : u=1 := by
    by_cases nine : u=9
    · have aZero : a=0 := by omega
      rw [nine,aZero] at tRow
      simp only [Nat.reduceAdd,Nat.reduceMod] at tRow
      omega
    · have uNextSmall : u+1<10 := by omega
      rw [Nat.mod_eq_of_lt uNextSmall,Nat.mod_eq_of_lt uaSmall] at tRow
      omega
  have tForm : t=3+a := by
    have uNextSmall : u+1<10 := by omega
    rw [Nat.mod_eq_of_lt uNextSmall,Nat.mod_eq_of_lt uaSmall] at tRow
    omega
  have qForm : q=2*r+c := by
    rw [Nat.mod_eq_of_lt rSmall,Nat.mod_eq_of_lt rcSmall] at qRow
    omega
  refine ⟨uOne,tForm,by omega,by omega,rcSmall,?_,
    Nat.div_eq_of_lt tSmall,Nat.div_eq_of_lt rSmall⟩
  rw [uOne]

private theorem ten_sum_not_zero_high (u base x : Nat)
    (sum : u=base+10) (high : (u+x)/10=0) : False := by omega

private theorem nine_zero_low_future
    (t r q x y z b c : Nat) (_xBit : x≤1) (yBit : y≤1) (zBit : z≤1)
    (highU : (9+x)/10=0) (highT : (t+y)/10=b) (highR : (r+z)/10=c)
    (tRow : t=9%10+(9+x)%10)
    (rRow : r=t%10+(t+y)%10)
    (qRow : q=r%10+(r+z)%10) :
    x=0 ∧ b=1 ∧ c=1 ∧ t=18 ∧ r=16+y ∧ q=12+2*y+z ∧
      t/10=1 ∧ r/10=1 := by
  have xZero : x=0 := by omega
  have tEighteen : t=18 := by
    simpa only [xZero,Nat.reduceAdd,Nat.reduceMod] using tRow
  have tDiv : t/10=1 := by omega
  have tyDiv : (t+y)/10=1 := by omega
  have bOne : b=1 := highT.symm.trans tyDiv
  have rForm : r=16+y := by
    have tRemainder := Nat.mod_add_div t 10
    have tyRemainder := Nat.mod_add_div (t+y) 10
    rw [tDiv] at tRemainder
    rw [tyDiv] at tyRemainder
    omega
  have rDiv : r/10=1 := by omega
  have rzDiv : (r+z)/10=1 := by omega
  have cOne : c=1 := highR.symm.trans rzDiv
  have qForm : q=12+2*y+z := by
    have rRemainder := Nat.mod_add_div r 10
    have rzRemainder := Nat.mod_add_div (r+z) 10
    rw [rDiv] at rRemainder
    rw [rzDiv] at rzRemainder
    omega
  exact ⟨xZero,bOne,cOne,tEighteen,rForm,qForm,tDiv,rDiv⟩

private theorem lower_one_future_cases
    (t r q a b c : Nat) (aBit : a≤1) (bBit : b≤1) (cBit : c≤1)
    (tForm : t=3+a) (rForm : r=6+2*a+b) (qForm : q=12+4*a+2*b+c)
    (rcSmall : r+c<10) (zeroFuture : a=0 → b=1 ∧ c=1) :
    (a=0 ∧ b=1 ∧ c=1 ∧ t=3 ∧ r=7 ∧ q=15) ∨
    (a=1 ∧ b=0 ∧ c=0 ∧ t=4 ∧ r=8 ∧ q=16) ∨
    (a=1 ∧ b=0 ∧ c=1 ∧ t=4 ∧ r=8 ∧ q=17) ∨
    (a=1 ∧ b=1 ∧ c=0 ∧ t=4 ∧ r=9 ∧ q=18) := by
  have aCases : a=0 ∨ a=1 := by omega
  rcases aCases with aZero | aOne
  · obtain ⟨bOne,cOne⟩ := zeroFuture aZero
    exact Or.inl ⟨aZero,bOne,cOne,by omega,by omega,by omega⟩
  · have bCases : b=0 ∨ b=1 := by omega
    rcases bCases with bZero | bOne
    · have cCases : c=0 ∨ c=1 := by omega
      rcases cCases with cZero | cOne
      · exact Or.inr (Or.inl ⟨aOne,bZero,cZero,by omega,by omega,by omega⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨aOne,bZero,cOne,by omega,by omega,by omega⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨aOne,bOne,by omega,by omega,by omega,by omega⟩))

def LowerOneZeroReflectedFuture
    (P U : Nat → Nat) (W L k : Nat) : Prop :=
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let n := k+1
  let x := carry U (L-(n+1))
  let y := carry T (L-(n+1))
  let z := carry R (L-(n+1))
  n+1<W ∧ LowerMismatch P W n ∧ U n=9 ∧ T n=18 ∧
    R n=16+y ∧ Q n=12+2*y+z ∧
    carry U n=0 ∧ carry T n=0 ∧ carry R n=0 ∧
    carry U (L-n)=0 ∧ carry T (L-n)=1 ∧ carry R (L-n)=1 ∧
    x=0 ∧ y≤1 ∧ z≤1 ∧
    carry U (n+1)=0 ∧ carry T (n+1)=1 ∧ carry R (n+1)=1

def BaseTwoLowerOneSupport
    (P U : Nat → Nat) (W L j : Nat) : Prop :=
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let k := j+1
  let a := carry U (L-(k+1))
  let b := carry T (L-(k+1))
  let c := carry R (L-(k+1))
  k+1<W ∧ LowerMismatch P W k ∧ U k=1 ∧
    carry U k=1 ∧ carry T k=0 ∧ carry R k=0 ∧
    carry U (L-k)=0 ∧ carry T (L-k)=0 ∧ carry R (L-k)=0 ∧
    carry U (k+1)=0 ∧ carry T (k+1)=0 ∧ carry R (k+1)=0 ∧
    a≤1 ∧ b≤1 ∧ c≤1 ∧ T k=3+a ∧ R k=6+2*a+b ∧
    Q k=12+4*a+2*b+c ∧
    ((a=0 ∧ b=1 ∧ c=1 ∧ T k=3 ∧ R k=7 ∧ Q k=15) ∨
      (a=1 ∧ b=0 ∧ c=0 ∧ T k=4 ∧ R k=8 ∧ Q k=16) ∨
      (a=1 ∧ b=0 ∧ c=1 ∧ T k=4 ∧ R k=8 ∧ Q k=17) ∨
      (a=1 ∧ b=1 ∧ c=0 ∧ T k=4 ∧ R k=9 ∧ Q k=18)) ∧
    (a=0 → LowerOneZeroReflectedFuture P U W L k)

def LowerFourFirstMatchedExitWithBaseTwo
    (P U : Nat → Nat) (W L start : Nat) : Prop :=
  ∃ finish,start≤finish ∧ finish+2<W ∧
    (∀ s,start≤s → s≤finish → LowerFourRunState P U W L s) ∧
    (∀ s,start<s → s≤finish → U s=9) ∧
    LowerFourMatchedExit P U W L finish ∧
    (U (finish+1)=12 → BaseTwoLowerOneSupport P U W L (finish+1))

private theorem lower_zero_low_zero_reflected_future
    (P U : Nat → Nat) (W L k : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ s,s<W+1 → nextColumns P W s=U s) (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (room : k+1<W) (lower : LowerMismatch P W k)
    (lowU : carry U (k+1)=0)
    (lowT : carry (nextColumns U L) (k+1)=0)
    (lowR : carry (nextColumns (nextColumns U L) L) (k+1)=0)
    (zeroHigh : carry U (L-(k+1))=0) :
    carry (nextColumns U L) (L-(k+1))=1 ∧
      carry (nextColumns (nextColumns U L) L) (L-(k+1))=1 ∧
      LowerOneZeroReflectedFuture P U W L k := by
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let n := k+1
  let x := carry U (L-(n+1))
  let y := carry T (L-(n+1))
  let z := carry R (L-(n+1))
  change Admissible L T at hT
  change Admissible L R at hR
  change carry T L=0 at hcT
  change carry R L=0 at hcR
  change carry U n=0 at lowU
  change carry T n=0 at lowT
  change carry R n=0 at lowR
  change carry U (L-n)=0 at zeroHigh
  have nL : n<L := inside_extended W L n hLW room
  have xBit : x≤1 := row_bit U L (L-(n+1)) hU (Nat.sub_le _ _)
  have yBit : y≤1 := row_bit T L (L-(n+1)) hT (Nat.sub_le _ _)
  have zBit : z≤1 := row_bit R L (L-(n+1)) hR (Nat.sub_le _ _)
  have highU : (U n+x)/10=0 := by
    have step := row_high U L n hU nL
    change carry U (L-n)=(U n+x)/10 at step
    rw [zeroHigh] at step
    exact step.symm
  have phase := same_lower_ancestor_phase_step P U W k hP room hGrowP hPU lower
  have actual : LowerMismatch P W n ∧ U n=9 := by
    rcases phase.2 with matched | continued
    · obtain ⟨base,_bound,_matched,emission⟩ := matched
      exact False.elim (ten_sum_not_zero_high (U n) base x emission highU)
    · exact ⟨continued.1,continued.2.1⟩
  obtain ⟨atLower,uNine⟩ := actual
  have highT : (T n+y)/10=carry T (L-n) := by
    exact (row_high T L n hT nL).symm
  have highR : (R n+z)/10=carry R (L-n) := by
    exact (row_high R L n hR nL).symm
  have tRow : T n=9%10+(9+x)%10 := by
    simpa only [lowU,uNine,Nat.add_zero] using row_ng U L n hU nL hcU
  have rRow : R n=T n%10+(T n+y)%10 := by
    simpa only [lowT,Nat.add_zero] using row_ng T L n hT nL hcT
  have qRow : Q n=R n%10+(R n+z)%10 := by
    simpa only [lowR,Nat.add_zero] using row_ng R L n hR nL hcR
  have highNine : (9+x)/10=0 := by simpa only [uNine] using highU
  obtain ⟨xZero,bOne,cOne,tEighteen,rForm,qForm,tDiv,rDiv⟩ :=
    nine_zero_low_future (T n) (R n) (Q n) x y z
      (carry T (L-n)) (carry R (L-n)) xBit yBit zBit
      highNine highT highR tRow rRow qRow
  have pNotHead : P n≠10 := by
    rw [atLower.1]
    decide
  have nextRoom : n+1<W := room_after_nonhead P W n hP room hP0 pNotHead
  have nextULow : carry U (n+1)=0 := by
    simpa only [uNine,lowU,Nat.add_zero,Nat.reduceDiv] using row_low U n
  have nextTLow : carry T (n+1)=1 := by
    simpa only [lowT,Nat.add_zero,tDiv] using row_low T n
  have nextRLow : carry R (n+1)=1 := by
    simpa only [lowR,Nat.add_zero,rDiv] using row_low R n
  refine ⟨bOne,cOne,?_⟩
  exact ⟨nextRoom,atLower,uNine,tEighteen,rForm,qForm,
    lowU,lowT,lowR,zeroHigh,bOne,cOne,xZero,yBit,zBit,
    nextULow,nextTLow,nextRLow⟩

theorem same_lower_four_base_two_existing_exit
    (P U : Nat → Nat) (W L finish : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ s,s<W+1 → nextColumns P W s=U s) (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (state : LowerFourMatchedExit P U W L finish) :
    LowerFourMatchedExit P U W L finish ∧
      (U (finish+1)=12 → BaseTwoLowerOneSupport P U W L (finish+1)) := by
  refine ⟨state,?_⟩
  intro uTwelve
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let j := finish+1
  let k := j+1
  let a := carry U (L-(k+1))
  let b := carry T (L-(k+1))
  let c := carry R (L-(k+1))
  change Admissible L T at hT
  change Admissible L R at hR
  change carry T L=0 at hcT
  change carry R L=0 at hcR
  obtain ⟨room,base,_baseChoices,matched,_pBase,_pNext,_pBack,uSum,
    _ul,_tl,_rl,_uh,_th,_rh,_exitABit,_exitBBit,_exitCBit,
    _exitTRow,_exitRRow,_exitQRow,_exitUDiv,_exitTDiv,_exitRDiv,
    uAfter,rAfter,kind⟩ := state
  have baseTwo : base=2 := base_of_twelve base (U j) uSum uTwelve
  have matchedTwo : Matched P W j 2 := by
    simpa only [baseTwo] using matched
  have selected : carry T k=0 ∧ carry U (L-k)=0 ∧
      carry T (L-k)=0 ∧ carry R (L-k)=0 := by
    rcases kind with small | two | four
    · exact False.elim (two_not_small base baseTwo small.1)
    · obtain ⟨_base,_u,_t,_r,_q,aZero,bZero,cZero,tZero⟩ := two
      exact ⟨tZero,aZero,bZero,cZero⟩
    · exact False.elim (two_not_four base baseTwo four.1)
  obtain ⟨tAfter,uHighZero,tHighZero,rHighZero⟩ := selected
  change carry U k=1 at uAfter
  change carry R k=0 at rAfter
  have kL : k<L := inside_extended W L k hLW room
  have aBit : a≤1 := row_bit U L (L-(k+1)) hU (Nat.sub_le _ _)
  have bBit : b≤1 := row_bit T L (L-(k+1)) hT (Nat.sub_le _ _)
  have cBit : c≤1 := row_bit R L (L-(k+1)) hR (Nat.sub_le _ _)
  have phase := same_matched_ancestor_phase_step P U W j 2
    hP room hGrowP hPU (by decide) matchedTwo
  have positive : 1≤U k := by
    rcases phase.2 with normal | lower | upper
    · obtain ⟨nextBase,_bound,_matched,emission⟩ := normal
      exact matched_two_positive (U k) nextBase emission
    · exact lower_two_positive (U k) lower.2
    · exact upper_two_positive (U k) upper.2
  have highU : (U k+a)/10=0 := by
    have step := row_high U L k hU kL
    change carry U (L-k)=(U k+a)/10 at step
    rw [uHighZero] at step
    exact step.symm
  have highT : (T k+b)/10=0 := by
    have step := row_high T L k hT kL
    change carry T (L-k)=(T k+b)/10 at step
    rw [tHighZero] at step
    exact step.symm
  have highR : (R k+c)/10=0 := by
    have step := row_high R L k hR kL
    change carry R (L-k)=(R k+c)/10 at step
    rw [rHighZero] at step
    exact step.symm
  have tRow : T k=(U k+1)%10+(U k+a)%10 := by
    simpa only [uAfter] using row_ng U L k hU kL hcU
  have rRow : R k=T k%10+(T k+b)%10 := by
    simpa only [tAfter,Nat.add_zero] using row_ng T L k hT kL hcT
  have qRow : Q k=R k%10+(R k+c)%10 := by
    simpa only [rAfter,Nat.add_zero] using row_ng R L k hR kL hcR
  obtain ⟨uOne,tForm,rForm,qForm,rcSmall,uDiv,tDiv,rDiv⟩ :=
    low100_high000_forces_one (U k) (T k) (R k) (Q k) a b c
      positive highU highT highR tRow rRow qRow
  have lower : LowerMismatch P W k := by
    rcases phase.2 with normal | lower | upper
    · obtain ⟨nextBase,_bound,_matched,emission⟩ := normal
      exact False.elim (one_not_matched_two (U k) nextBase uOne emission)
    · exact lower.1
    · exact False.elim (one_not_upper_two (U k) uOne upper.2)
  have pNotHead : P k≠10 := by
    rw [lower.1]
    decide
  have nextRoom : k+1<W := room_after_nonhead P W k hP room hP0 pNotHead
  have nextULow : carry U (k+1)=0 := by
    simpa only [uAfter,uDiv] using row_low U k
  have nextTLow : carry T (k+1)=0 := by
    simpa only [tAfter,Nat.add_zero,tDiv] using row_low T k
  have nextRLow : carry R (k+1)=0 := by
    simpa only [rAfter,Nat.add_zero,rDiv] using row_low R k
  have zeroFuture : a=0 → b=1 ∧ c=1 ∧ LowerOneZeroReflectedFuture P U W L k := by
    intro aZero
    exact lower_zero_low_zero_reflected_future P U W L k
      hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR
      nextRoom lower nextULow nextTLow nextRLow aZero
  have branches := lower_one_future_cases (T k) (R k) (Q k) a b c
    aBit bBit cBit tForm rForm qForm rcSmall
    (fun aZero => ⟨(zeroFuture aZero).1,(zeroFuture aZero).2.1⟩)
  exact ⟨nextRoom,lower,uOne,uAfter,tAfter,rAfter,uHighZero,tHighZero,rHighZero,
    nextULow,nextTLow,nextRLow,aBit,bBit,cBit,tForm,rForm,qForm,branches,
    fun aZero => (zeroFuture aZero).2.2⟩

theorem same_small_low110_four_six_eleven_base_two_refinement
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ s,s<W+1 → nextColumns P W s=U s) (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (state : SmallLow110SurvivingEntry P U W L i) :
    (SmallLow110NextSupport P U W L i ∧
      (nextColumns (nextColumns (nextColumns U L) L) L i=4 →
        U (i+1)=6 →
        nextColumns (nextColumns (nextColumns U L) L) L (i+1)=11 →
        LowerFourFirstMatchedExit P U W L ((i+1)+1))) ∧
    (nextColumns (nextColumns (nextColumns U L) L) L i=4 →
      U (i+1)=6 →
      nextColumns (nextColumns (nextColumns U L) L) L (i+1)=11 →
      LowerFourFirstMatchedExitWithBaseTwo P U W L ((i+1)+1)) := by
  have previous := same_small_low110_four_six_eleven_lower_finite_exit P U W L i
    hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR state
  refine ⟨previous,?_⟩
  intro qFour uSix qEleven
  obtain ⟨finish,afterStart,finishRoom,allFrames,laterNines,atExit⟩ :=
    previous.2 qFour uSix qEleven
  have refined := same_lower_four_base_two_existing_exit P U W L finish
    hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR atExit
  exact ⟨finish,afterStart,finishRoom,allFrames,laterNines,refined.1,refined.2⟩

#check same_lower_four_base_two_existing_exit
#print axioms same_lower_four_base_two_existing_exit
#check same_small_low110_four_six_eleven_base_two_refinement
#print axioms same_small_low110_four_six_eleven_base_two_refinement

end P196.Research.OneEightLow111FourBaseTwoLowerOne
