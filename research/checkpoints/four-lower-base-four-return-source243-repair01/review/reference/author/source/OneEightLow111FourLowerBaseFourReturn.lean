import OneEightLow111FourLowerFiniteExit

namespace P196.Research.OneEightLow111FourLowerBaseFourReturn
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.NineMatchedAncestorPorts
open P196.Research.ActualAncestorPhaseClosure
open P196.Research.OneEightLow111SmallSurvivorSuccessor
open P196.Research.OneEightLow111FourMiddleSuccessor
open P196.Research.OneEightLow111FourLowerFiniteExit
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

/- SOURCE_ONLY_UNCOMPILED.
   Retains the SAME Q4 minimum-return parent and the matched-base4 exit.
   The Upper branch has a finite first matched exit with bases1/2/5.
   Terminal matched-base1 is retained; no strict extra room is assumed. -/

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


private theorem low110_high100_values
    (u t r q a b c : Nat)
    (ub : u≤18) (ab : a≤1) (bb : b≤1) (cb : c≤1)
    (uh : (u+a)/10=1) (th : (t+b)/10=0) (rh : (r+c)/10=0)
    (et : t=(u+1)%10+(u+a)%10)
    (er : r=(t+1)%10+(t+b)%10)
    (eq : q=r%10+(r+c)%10) :
    (u=9 ∧ t=0 ∧ a=1 ∧ r=1+b ∧ q=2+2*b+c) ∨
    ((u=10 ∨ u=11) ∧ t+20=2*u+1+a ∧ r=2*t+1+b ∧
      q+74=8*u+4*a+2*b+c) ∨
    (u=14 ∧ t=9 ∧ r=9 ∧ q=18 ∧ a=0 ∧ b=0 ∧ c=0) := by
  have lower : 9≤u := by omega
  have upper : u≤14 := by
    by_cases nine : u=9
    · omega
    · have div : (u+1)/10=1 := by omega
      have left := Nat.mod_add_div (u+1) 10
      have right := Nat.mod_add_div (u+a) 10
      rw [div] at left
      rw [uh] at right
      have balance : t+20=2*u+1+a := by omega
      omega
  have choices : u=9 ∨ u=10 ∨ u=11 ∨ u=12 ∨ u=13 ∨ u=14 := by omega
  have aa : a=0 ∨ a=1 := by omega
  have bs : b=0 ∨ b=1 := by omega
  have cc : c=0 ∨ c=1 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases aa with rfl | rfl <;> rcases bs with rfl | rfl <;>
    rcases cc with rfl | rfl <;> subst t r q <;> first | omega | decide

private theorem low110_high000_values
    (u t r q a b c : Nat)
    (ab : a≤1) (bb : b≤1) (cb : c≤1)
    (uh : (u+a)/10=0) (th : (t+b)/10=0) (rh : (r+c)/10=0)
    (et : t=(u+1)%10+(u+a)%10)
    (er : r=(t+1)%10+(t+b)%10)
    (eq : q=r%10+(r+c)%10) :
    ((u=0 ∨ u=1) ∧ t=2*u+1+a ∧ r=2*t+1+b ∧
      q=8*u+6+4*a+2*b+c) ∨
    ((u=4 ∨ u=9) ∧ t=9 ∧ r=9 ∧ q=18 ∧ a=0 ∧ b=0 ∧ c=0) := by
  have upper : u≤9 := by omega
  have smallOrNine : u≤4 ∨ u=9 := by
    by_cases nine : u=9
    · exact Or.inr nine
    · have umod : (u+1)%10=u+1 := Nat.mod_eq_of_lt (by omega)
      have amod : (u+a)%10=u+a := Nat.mod_eq_of_lt (by omega)
      rw [umod,amod] at et
      exact Or.inl (by omega)
  have choices : u=0 ∨ u=1 ∨ u=2 ∨ u=3 ∨ u=4 ∨ u=9 := by omega
  have aa : a=0 ∨ a=1 := by omega
  have bs : b=0 ∨ b=1 := by omega
  have cc : c=0 ∨ c=1 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases aa with rfl | rfl <;> rcases bs with rfl | rfl <;>
    rcases cc with rfl | rfl <;> subst t r q <;> first | omega | decide

def Low110ReflectedRows (U : Nat → Nat) (L j high : Nat) : Prop :=
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let a := carry U (L-(j+1))
  let b := carry T (L-(j+1))
  let c := carry R (L-(j+1))
  carry U j=1 ∧ carry T j=1 ∧ carry R j=0 ∧
    carry U (L-j)=high ∧ carry T (L-j)=0 ∧ carry R (L-j)=0 ∧
    a≤1 ∧ b≤1 ∧ c≤1 ∧
    (U j+a)/10=high ∧ (T j+b)/10=0 ∧ (R j+c)/10=0 ∧
    T j=(U j+1)%10+(U j+a)%10 ∧
    R j=(T j+1)%10+(T j+b)%10 ∧ Q j=R j%10+(R j+c)%10

def UpperFourRunState (P U : Nat → Nat) (W L i : Nat) : Prop :=
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  i<W ∧ UpperMismatch P W i ∧ (U i=14 ∨ U i=9) ∧ T i=9 ∧ R i=9 ∧ Q i=18 ∧
    carry U i=1 ∧ carry T i=1 ∧ carry R i=0 ∧
    carry U (L-(i+1))=0 ∧ carry T (L-(i+1))=0 ∧ carry R (L-(i+1))=0

def UpperFourMatchedExit (P U : Nat → Nat) (W L i : Nat) : Prop :=
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let j := i+1
  let a := carry U (L-(j+1))
  let b := carry T (L-(j+1))
  let c := carry R (L-(j+1))
  j<W ∧ Low110ReflectedRows U L j 0 ∧
    ∃ base,(base=1 ∨ base=2 ∨ base=5) ∧ Matched P W j base ∧
      P j=base+9 ∧ carry P (j+1)=1 ∧ carry P (W-j)=1 ∧ U j+1=base ∧
      carry U (j+1)=0 ∧ carry R (j+1)=0 ∧
      (((base=1 ∨ base=2) ∧ (U j=0 ∨ U j=1) ∧
        T j=2*U j+1+a ∧ R j=2*T j+1+b ∧
        Q j=8*U j+6+4*a+2*b+c ∧ carry T (j+1)=0) ∨
       (base=5 ∧ U j=4 ∧ T j=9 ∧ R j=9 ∧ Q j=18 ∧
        a=0 ∧ b=0 ∧ c=0 ∧ carry T (j+1)=1)) ∧
      (j+1<W ∨ W=j+1) ∧ (W=j+1 → base=1 ∧ P j=10 ∧ U j=0)

def UpperFourFirstMatchedExit
    (P U : Nat → Nat) (W L start : Nat) : Prop :=
  ∃ finish,start≤finish ∧ finish+1<W ∧
    (∀ s,start≤s → s≤finish → UpperFourRunState P U W L s) ∧
    (∀ s,start<s → s≤finish → U s=9) ∧ UpperFourMatchedExit P U W L finish

def FourLowerBaseFourEntry (P U : Nat → Nat) (W L i : Nat) : Prop :=
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  i+1<W ∧ Matched P W i 4 ∧ U i=14 ∧ T i=9 ∧ R i=9 ∧ Q i=18 ∧
    carry U i=0 ∧ carry T i=1 ∧ carry R i=0 ∧
    carry U (L-(i+1))=1 ∧ carry T (L-(i+1))=0 ∧ carry R (L-(i+1))=0

def FourLowerBaseFourNextSupport (P U : Nat → Nat) (W L i : Nat) : Prop :=
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let j := i+1
  let a := carry U (L-(j+1))
  let b := carry T (L-(j+1))
  let c := carry R (L-(j+1))
  j<W ∧ Low110ReflectedRows U L j 1 ∧
    (((∃ base,(base=5 ∨ base=6 ∨ base=7) ∧ Matched P W j base ∧ U j=4+base) ∧
      ((U j=9 ∧ T j=0 ∧ a=1 ∧ R j=1+b ∧ Q j=2+2*b+c) ∨
       ((U j=10 ∨ U j=11) ∧ T j+20=2*U j+1+a ∧ R j=2*T j+1+b ∧
         Q j+74=8*U j+4*a+2*b+c))) ∨
     (UpperFourRunState P U W L j ∧ UpperFourFirstMatchedExit P U W L j))

private theorem reflected_rows_from_ports
    (U : Nat → Nat) (L j high : Nat)
    (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (inside : j<L) (hcU : carry U L=0)
    (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (ul : carry U j=1) (tl : carry (nextColumns U L) j=1)
    (rl : carry (nextColumns (nextColumns U L) L) j=0)
    (uh : carry U (L-j)=high) (th : carry (nextColumns U L) (L-j)=0)
    (rh : carry (nextColumns (nextColumns U L) L) (L-j)=0) :
    Low110ReflectedRows U L j high := by
  let T := nextColumns U L
  let R := nextColumns T L
  let a := carry U (L-(j+1))
  let b := carry T (L-(j+1))
  let c := carry R (L-(j+1))
  change carry T j=1 at tl
  change carry R j=0 at rl
  have ab : a≤1 := row_bit U L (L-(j+1)) hU (Nat.sub_le _ _)
  have bb : b≤1 := row_bit T L (L-(j+1)) hT (Nat.sub_le _ _)
  have cb : c≤1 := row_bit R L (L-(j+1)) hR (Nat.sub_le _ _)
  have highU : (U j+a)/10=high := by
    have h := row_high U L j hU inside
    rw [uh] at h
    exact h.symm
  have highT : (T j+b)/10=0 := by
    have h := row_high T L j hT inside
    rw [th] at h
    exact h.symm
  have highR : (R j+c)/10=0 := by
    have h := row_high R L j hR inside
    rw [rh] at h
    exact h.symm
  refine ⟨ul,tl,rl,uh,th,rh,ab,bb,cb,highU,highT,highR,?_,?_,?_⟩
  · simpa only [ul] using row_ng U L j hU inside hcU
  · simpa only [tl] using row_ng T L j hT inside hcT
  · simpa only [rl,Nat.add_zero] using row_ng R L j hR inside hcR


private theorem upper_four_raw_step
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ s,s<W+1 → nextColumns P W s=U s) (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (state : UpperFourRunState P U W L i) :
    (U (i+1)=9 ∧ UpperFourRunState P U W L (i+1)) ∨
      UpperFourMatchedExit P U W L i := by
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let j := i+1
  let a := carry U (L-(j+1))
  let b := carry T (L-(j+1))
  let c := carry R (L-(j+1))
  obtain ⟨inside,upper,values,tNine,rNine,_qHere,ul,tl,rl,uh,th,rh⟩ := state
  change T i=9 at tNine
  change R i=9 at rNine
  change carry T i=1 at tl
  change carry R i=0 at rl
  have pNotHead : P i≠10 := by rw [upper.1]; decide
  have room : j<W := room_after_nonhead P W i hP inside hP0 pNotHead
  have jL : j<L := by omega
  have nextULow : carry U j=1 := by
    rcases values with fourteen | nine
    · simpa only [fourteen,ul,Nat.reduceAdd,Nat.reduceDiv] using row_low U i
    · simpa only [nine,ul,Nat.reduceAdd,Nat.reduceDiv] using row_low U i
  have nextTLow : carry T j=1 := by
    simpa only [tNine,tl,Nat.reduceAdd,Nat.reduceDiv] using row_low T i
  have nextRLow : carry R j=0 := by
    simpa only [rNine,rl,Nat.reduceAdd,Nat.reduceDiv] using row_low R i
  have rows := reflected_rows_from_ports U L j 0 hU hT hR jL hcU hcT hcR
    nextULow nextTLow nextRLow uh th rh
  have rowData := rows
  obtain ⟨_ul,_tl,_rl,_uh,_th,_rh,ab,bb,cb,highU,highT,highR,et,er,eq⟩ := rowData
  change (R j+c)/10=0 at highR
  have scalar := low110_high000_values (U j) (T j) (R j) (Q j) a b c
    ab bb cb highU highT highR et er eq
  have phase := same_upper_ancestor_phase_step P U W i hP room hGrowP hPU upper
  rcases phase.2 with ⟨base,basePositive,baseBound,matched,emission⟩ |
    ⟨nextUpper,uNine,_pInner⟩
  · change U j+1=base at emission
    have notNine : U j≠9 := by omega
    have values : U j=0 ∨ U j=1 ∨ U j=4 := by
      rcases scalar with small | nine
      · rcases small.1 with zero | one
        · exact Or.inl zero
        · exact Or.inr (Or.inl one)
      · rcases nine.1 with four | wrong
        · exact Or.inr (Or.inr four)
        · exact False.elim (notNine wrong)
    have baseChoices : base=1 ∨ base=2 ∨ base=5 := by omega
    have pValue : P j=base+9 := by
      have h := matched.1
      rw [phase.1] at h
      simpa only [Nat.mul_one] using h
    have pLow : carry P (j+1)=1 := matched.2.trans phase.1
    have uAfter : carry U (j+1)=0 := by
      rw [row_low U j,nextULow]
      exact Nat.div_eq_of_lt (by omega)
    have rAfter : carry R (j+1)=0 := by
      rw [row_low R j,nextRLow,Nat.add_zero]
      exact Nat.div_eq_of_lt (by omega)
    have terminal : W=j+1 → base=1 ∧ P j=10 ∧ U j=0 := by
      intro atEnd
      have reflection := hP.2.2.2.1 j room
      have index : W-1-j=0 := by omega
      rw [index,hP0] at reflection
      exact ⟨by omega,reflection,by omega⟩
    refine Or.inr ⟨room,rows,base,baseChoices,matched,pValue,pLow,phase.1,
      emission,uAfter,rAfter,?_,by omega,terminal⟩
    rcases scalar with small | nine
    · have smallBase : base=1 ∨ base=2 := by
        have v := small.1
        omega
      have tAfter : carry T (j+1)=0 := by
        rw [row_low T j,nextTLow]
        have v := small.1
        have balance := small.2.1
        exact Nat.div_eq_of_lt (by omega)
      exact Or.inl ⟨smallBase,small.1,small.2.1,small.2.2.1,small.2.2.2,tAfter⟩
    · have uFour : U j=4 := by
        rcases nine.1 with h | h
        · exact h
        · exact False.elim (notNine h)
      obtain ⟨_values,tValue,rValue,qValue,aZero,bZero,cZero⟩ := nine
      have baseFive : base=5 := by omega
      have tAfter : carry T (j+1)=1 := by
        simpa only [tValue,nextTLow,Nat.reduceAdd,Nat.reduceDiv] using row_low T j
      exact Or.inr ⟨baseFive,uFour,tValue,rValue,qValue,aZero,bZero,cZero,tAfter⟩
  · change U j=9 at uNine
    have profile : T j=9 ∧ R j=9 ∧ Q j=18 ∧ a=0 ∧ b=0 ∧ c=0 := by
      rcases scalar with small | nine
      · have v := small.1
        omega
      · exact nine.2
    obtain ⟨tValue,rValue,qValue,aZero,bZero,cZero⟩ := profile
    exact Or.inl ⟨uNine,room,nextUpper,Or.inr uNine,tValue,rValue,qValue,
      nextULow,nextTLow,nextRLow,aZero,bZero,cZero⟩

private theorem empty_strict_interval (start s : Nat)
    (afterStart : start<s) (beforeStart : s≤start) : False := by omega

private theorem fuel_decrease (W start fuel : Nat)
    (inside : start<W) (bound : W-start≤fuel+1) : W-(start+1)≤fuel := by omega

private theorem next_le_of_ne (start s : Nat)
    (afterStart : start≤s) (different : s≠start) : start+1≤s := by omega

private theorem next_lt_of_ne (start s : Nat)
    (afterStart : start<s) (different : s≠start+1) : start+1<s := by omega

theorem same_upper_four_low110_has_finite_matched_exit
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ s,s<W+1 → nextColumns P W s=U s) (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (state : UpperFourRunState P U W L i) :
    UpperFourFirstMatchedExit P U W L i := by
  have finite : ∀ fuel start,W-start≤fuel → UpperFourRunState P U W L start →
      UpperFourFirstMatchedExit P U W L start := by
    intro fuel
    induction fuel with
    | zero =>
      intro start bounded frame
      have inside := frame.1
      omega
    | succ fuel ih =>
      intro start bounded frame
      have step := upper_four_raw_step P U W L start
        hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR frame
      rcases step with ⟨nextNine,nextFrame⟩ | exit
      · have nextBound := fuel_decrease W start fuel frame.1 bounded
        obtain ⟨finish,afterNext,finishRoom,allFrames,laterNines,atExit⟩ :=
          ih (start+1) nextBound nextFrame
        refine ⟨finish,Nat.le_trans (Nat.le_succ start) afterNext,finishRoom,?_,?_,atExit⟩
        · intro s afterStart beforeFinish
          by_cases same : s=start
          · simpa only [same] using frame
          · exact allFrames s (next_le_of_ne start s afterStart same) beforeFinish
        · intro s afterStart beforeFinish
          by_cases same : s=start+1
          · simpa only [same] using nextNine
          · exact laterNines s (next_lt_of_ne start s afterStart same) beforeFinish
      · refine ⟨start,Nat.le_refl start,exit.1,?_,?_,exit⟩
        · intro s afterStart beforeStart
          have same : s=start := Nat.le_antisymm beforeStart afterStart
          simpa only [same] using frame
        · intro s afterStart beforeStart
          exact False.elim (empty_strict_interval start s afterStart beforeStart)
  exact finite (W-i) i (Nat.le_refl _) state


theorem same_four_lower_base_four_next_support
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ s,s<W+1 → nextColumns P W s=U s) (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (state : FourLowerBaseFourEntry P U W L i) :
    FourLowerBaseFourNextSupport P U W L i := by
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let j := i+1
  let a := carry U (L-(j+1))
  let b := carry T (L-(j+1))
  let c := carry R (L-(j+1))
  obtain ⟨room,matched,uFourteen,tNine,rNine,_qHere,ul,tl,rl,uh,th,rh⟩ := state
  change T i=9 at tNine
  change R i=9 at rNine
  change carry T i=1 at tl
  change carry R i=0 at rl
  have jL : j<L := by omega
  have nextULow : carry U j=1 := by
    simpa only [uFourteen,ul,Nat.reduceAdd,Nat.reduceDiv] using row_low U i
  have nextTLow : carry T j=1 := by
    simpa only [tNine,tl,Nat.reduceAdd,Nat.reduceDiv] using row_low T i
  have nextRLow : carry R j=0 := by
    simpa only [rNine,rl,Nat.reduceAdd,Nat.reduceDiv] using row_low R i
  have rows := reflected_rows_from_ports U L j 1 hU hT hR jL hcU hcT hcR
    nextULow nextTLow nextRLow uh th rh
  have rowData := rows
  obtain ⟨_ul,_tl,_rl,_uh,_th,_rh,ab,bb,cb,highU,highT,highR,et,er,eq⟩ := rowData
  have scalar := low110_high100_values (U j) (T j) (R j) (Q j) a b c
    (hU.2.2.1 j jL) ab bb cb highU highT highR et er eq
  have phase := same_matched_ancestor_phase_step P U W i 4
    hP room hGrowP hPU (by decide) matched
  refine ⟨room,rows,?_⟩
  rcases phase.2 with ⟨base,baseBound,nextMatched,emission⟩ |
    ⟨_lower,lowerEmission⟩ | ⟨upper,upperEmission⟩
  · change U j=4+base at emission
    have notFourteen : U j≠14 := by omega
    have smallProfile :
        (U j=9 ∧ T j=0 ∧ a=1 ∧ R j=1+b ∧ Q j=2+2*b+c) ∨
        ((U j=10 ∨ U j=11) ∧ T j+20=2*U j+1+a ∧ R j=2*T j+1+b ∧
          Q j+74=8*U j+4*a+2*b+c) := by
      rcases scalar with nine | small | fourteen
      · exact Or.inl nine
      · exact Or.inr small
      · exact False.elim (notFourteen fourteen.1)
    have baseChoices : base=5 ∨ base=6 ∨ base=7 := by
      rcases smallProfile with nine | small
      · have value := nine.1
        omega
      · have values := small.1
        omega
    exact Or.inl ⟨⟨base,baseChoices,nextMatched,emission⟩,smallProfile⟩
  · change U j+1=4 at lowerEmission
    rcases scalar with nine | small | fourteen
    · have value := nine.1
      omega
    · have values := small.1
      omega
    · have value := fourteen.1
      omega
  · change U j=4+10 at upperEmission
    have profile : U j=14 ∧ T j=9 ∧ R j=9 ∧ Q j=18 ∧ a=0 ∧ b=0 ∧ c=0 := by
      rcases scalar with nine | small | fourteen
      · have value := nine.1
        omega
      · have values := small.1
        omega
      · exact fourteen
    obtain ⟨uValue,tValue,rValue,qValue,aZero,bZero,cZero⟩ := profile
    have frame : UpperFourRunState P U W L j :=
      ⟨room,upper,Or.inl uValue,tValue,rValue,qValue,nextULow,nextTLow,nextRLow,
        aZero,bZero,cZero⟩
    exact Or.inr ⟨frame,same_upper_four_low110_has_finite_matched_exit P U W L j
      hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR frame⟩


private theorem lower_exit_fourteen_entry
    (P U : Nat → Nat) (W L finish : Nat)
    (exit : LowerFourMatchedExit P U W L finish)
    (fourteen : U (finish+1)=14) :
    FourLowerBaseFourEntry P U W L (finish+1) := by
  obtain ⟨room,base,_choices,matched,_pValue,_pLow,_pHigh,emission,
    ul,tl,rl,_outerU,_outerT,_outerR,_aBit,_bBit,_cBit,
    _emitT,_emitR,_emitQ,_highU,_highT,_highR,_nextU,_nextR,profile⟩ := exit
  have baseFour : base=4 := by omega
  have matchedFour : Matched P W (finish+1) 4 := by simpa only [baseFour] using matched
  rcases profile with small | two | four
  · have wrong := small.1
    omega
  · have wrong := two.1
    omega
  · obtain ⟨_base,_uValue,tValue,rValue,qValue,aOne,bZero,cZero,_nextT⟩ := four
    exact ⟨room,matchedFour,fourteen,tValue,rValue,qValue,ul,tl,rl,aOne,bZero,cZero⟩

def LowerFourFirstMatchedExitWithBaseFourReturn
    (P U : Nat → Nat) (W L start : Nat) : Prop :=
  ∃ finish,start≤finish ∧ finish+2<W ∧
    (∀ s,start≤s → s≤finish → LowerFourRunState P U W L s) ∧
    (∀ s,start<s → s≤finish → U s=9) ∧ LowerFourMatchedExit P U W L finish ∧
    (U (finish+1)=14 → FourLowerBaseFourNextSupport P U W L (finish+1))

theorem same_small_low110_four_six_eleven_complete_lower_return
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
        U (i+1)=6 →
        nextColumns (nextColumns (nextColumns U L) L) L (i+1)=11 →
        LowerFourFirstMatchedExitWithBaseFourReturn P U W L ((i+1)+1)) := by
  have previous := same_small_low110_four_six_eleven_lower_finite_exit P U W L i
    hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR state
  refine ⟨previous.1,?_⟩
  intro qFour uSix qEleven
  obtain ⟨finish,afterStart,finishRoom,allFrames,laterNines,atExit⟩ :=
    previous.2 qFour uSix qEleven
  refine ⟨finish,afterStart,finishRoom,allFrames,laterNines,atExit,?_⟩
  intro fourteen
  have entry := lower_exit_fourteen_entry P U W L finish atExit fourteen
  exact same_four_lower_base_four_next_support P U W L (finish+1)
    hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR entry

#check same_upper_four_low110_has_finite_matched_exit
#print axioms same_upper_four_low110_has_finite_matched_exit
#check same_four_lower_base_four_next_support
#print axioms same_four_lower_base_four_next_support
#check same_small_low110_four_six_eleven_complete_lower_return
#print axioms same_small_low110_four_six_eleven_complete_lower_return
end P196.Research.OneEightLow111FourLowerBaseFourReturn
