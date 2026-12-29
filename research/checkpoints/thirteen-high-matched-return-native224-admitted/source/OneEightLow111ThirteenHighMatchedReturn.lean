import OneEightLow111FifteenThirteenMatchedAdvance

namespace P196.Research.OneEightLow111ThirteenHighMatchedReturn
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.NineMatchedAncestorPorts
open P196.Research.ActualAncestorPhaseClosure
open P196.Research.HeadTenTransientPositiveReturn
open P196.Research.OneEightLow111FifteenNineRepeatLower
open P196.Research.OneEightLow111FifteenThirteenMatchedAdvance
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

/- SOURCE_ONLY_UNCOMPILED.
   Variable-index continuation of the accepted original18 Q13 result.
   The SAME high-matched interval carries low U/T=11 to its first exit.
   The selected exit is either already a positive small matched return or
   starts the existing SAME transient finite-positive-return trace.
   The original18 attachment also retains every selected actual R/reflected
   carry and nongrowing row equation. No future boundary or corridor
   reentry is inferred. -/

private theorem row_bit (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i≤N) : carry X i≤1 :=
  carry_bounded X N hX.2.2.1 i hi

private theorem row_high (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i<N) :
    carry X (N-i)=(X i+carry X (N-(i+1)))/10 := by
  have index : N-1-i=N-(i+1) := by omega
  simpa only [index] using (folded_carry_transition X N i hi hX.2.2.2.1).2


private theorem row_low (X : Nat → Nat) (i : Nat) :
    carry X (i+1)=(X i+carry X i)/10 := rfl

private theorem row_ng (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i<N) (hc : carry X N=0) :
    nextColumns X N i=(X i+carry X i)%10+(X i+carry X (N-(i+1)))%10 := by
  have index : N-1-i=N-(i+1) := by omega
  simpa only [index] using folded_emission_no_overflow X N i hi hX.2.2.2.1 hc

private theorem room_after_nonhead (P : Nat → Nat) (W i : Nat)
    (hP : Admissible W P) (hi : i<W) (head : P 0=10) (different : P i≠10) :
    i+1<W := by
  by_cases room : i+1<W
  · exact room
  · have reflection := hP.2.2.2.1 i hi
    have index : W-1-i=0 := by omega
    rw [index,head] at reflection
    exact False.elim (different reflection)

private theorem high_emission_low_transport (u t a : Nat)
    (uLower : 14≤u) (uUpper : u≤18) (aBit : a≤1)
    (emission : t=(u+1)%10+(u+a)%10) :
    (u+1)/10=1 ∧ 9≤t ∧ t≤18 ∧ (t+1)/10=1 := by
  have uLowDiv : (u+1)/10=1 := by omega
  have uHighDiv : (u+a)/10=1 := by omega
  have leftU := Nat.mod_add_div (u+1) 10
  have rightU := Nat.mod_add_div (u+a) 10
  rw [uLowDiv] at leftU
  rw [uHighDiv] at rightU
  have balance : t+20=2*u+1+a := by omega
  exact ⟨uLowDiv,by omega,by omega,by omega⟩

def HighMatchedLowElevenFrame (P U : Nat → Nat) (W L k : Nat) : Prop :=
  k<W ∧ (∃ base,7≤base ∧ base≤9 ∧ Matched P W k base) ∧
    14≤U k ∧ carry U k=1 ∧ carry (nextColumns U L) k=1

def HighMatchedFirstExitRows
    (P U : Nat → Nat) (W finish previousBase : Nat) : Prop :=
  (∃ returnedBase,returnedBase≤6 ∧ Matched P W finish returnedBase ∧
    U finish=previousBase+returnedBase) ∨
  (LowerMismatch P W finish ∧ U finish+1=previousBase) ∨
  (UpperMismatch P W finish ∧ U finish=previousBase+10 ∧ previousBase≤8)

def HighMatchedLowElevenFirstExit
    (P U : Nat → Nat) (W L start : Nat) : Prop :=
  ∃ finish previousBase,start<finish ∧ finish<W ∧
    7≤previousBase ∧ previousBase≤9 ∧
    Matched P W (finish-1) previousBase ∧
    (∀ s,start≤s → s<finish → HighMatchedLowElevenFrame P U W L s) ∧
    carry U finish=1 ∧ carry (nextColumns U L) finish=1 ∧
    HighMatchedFirstExitRows P U W finish previousBase

def HighMatchedPositiveContinuation
    (P U : Nat → Nat) (W finish previousBase : Nat) : Prop :=
  (∃ returnedBase,1≤returnedBase ∧ returnedBase≤6 ∧
    Matched P W finish returnedBase ∧ U finish=previousBase+returnedBase) ∨
  (HeadTenTransient P W finish ∧ HeadTenPositiveFirstExit P U W finish)

def HighMatchedLowElevenReturn
    (P U : Nat → Nat) (W L start : Nat) : Prop :=
  ∃ finish previousBase,start<finish ∧ finish<W ∧
    7≤previousBase ∧ previousBase≤9 ∧
    Matched P W (finish-1) previousBase ∧
    (∀ s,start≤s → s<finish → HighMatchedLowElevenFrame P U W L s) ∧
    carry U finish=1 ∧ carry (nextColumns U L) finish=1 ∧
    HighMatchedFirstExitRows P U W finish previousBase ∧
    HighMatchedPositiveContinuation P U W finish previousBase

def HighMatchedSelectedPhysicalRows (U : Nat → Nat) (L finish : Nat) : Prop :=
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  carry R finish≤1 ∧
    carry U (L-(finish+1))≤1 ∧ carry T (L-(finish+1))≤1 ∧
    carry R (L-(finish+1))≤1 ∧
    T finish=(U finish+1)%10+(U finish+carry U (L-(finish+1)))%10 ∧
    R finish=(T finish+1)%10+(T finish+carry T (L-(finish+1)))%10 ∧
    Q finish=(R finish+carry R finish)%10+
      (R finish+carry R (L-(finish+1)))%10 ∧
    carry R (finish+1)=(R finish+carry R finish)/10 ∧
    carry U (L-finish)=(U finish+carry U (L-(finish+1)))/10 ∧
    carry T (L-finish)=(T finish+carry T (L-(finish+1)))/10 ∧
    carry R (L-finish)=(R finish+carry R (L-(finish+1)))/10

def HighMatchedLowElevenPhysicalReturn
    (P U : Nat → Nat) (W L start : Nat) : Prop :=
  ∃ finish previousBase,start<finish ∧ finish<W ∧
    7≤previousBase ∧ previousBase≤9 ∧
    Matched P W (finish-1) previousBase ∧
    (∀ s,start≤s → s<finish → HighMatchedLowElevenFrame P U W L s) ∧
    carry U finish=1 ∧ carry (nextColumns U L) finish=1 ∧
    HighMatchedFirstExitRows P U W finish previousBase ∧
    HighMatchedPositiveContinuation P U W finish previousBase ∧
    HighMatchedSelectedPhysicalRows U L finish

private theorem high_matched_low_eleven_step
    (P U : Nat → Nat) (W L k : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ s,s<W+1 → nextColumns P W s=U s) (hP0 : P 0=10)
    (hcU : carry U L=0) (frame : HighMatchedLowElevenFrame P U W L k) :
    ∃ base,7≤base ∧ base≤9 ∧ Matched P W k base ∧ k+1<W ∧
      carry U (k+1)=1 ∧ carry (nextColumns U L) (k+1)=1 ∧
      (HighMatchedFirstExitRows P U W (k+1) base ∨
        HighMatchedLowElevenFrame P U W L (k+1)) := by
  obtain ⟨inside,⟨base,baseLower,baseUpper,matched⟩,uLower,lowU,lowT⟩ := frame
  have kL : k<L := by omega
  have uUpper : U k≤18 := hU.2.2.1 k kL
  have aBit := row_bit U L (L-(k+1)) hU (Nat.sub_le _ _)
  have emission := row_ng U L k hU kL hcU
  rw [lowU] at emission
  obtain ⟨uLowDiv,_tLower,_tUpper,tLowDiv⟩ :=
    high_emission_low_transport (U k) (nextColumns U L k)
      (carry U (L-(k+1))) uLower uUpper aBit emission
  have nextLowU : carry U (k+1)=1 := by
    calc
      carry U (k+1)=(U k+1)/10 := by
        simpa only [lowU] using row_low U k
      _=1 := uLowDiv
  have nextLowT : carry (nextColumns U L) (k+1)=1 := by
    calc
      carry (nextColumns U L) (k+1)=(nextColumns U L k+1)/10 := by
        simpa only [lowT] using row_low (nextColumns U L) k
      _=1 := tLowDiv
  have pBit := row_bit P W (W-k) hP (Nat.sub_le _ _)
  have pValue := matched.1
  have different : P k≠10 := by omega
  have room := room_after_nonhead P W k hP inside hP0 different
  have transition := (same_matched_ancestor_phase_step
    P U W k base hP room hGrowP hPU baseUpper matched).2
  refine ⟨base,baseLower,baseUpper,matched,room,nextLowU,nextLowT,?_⟩
  rcases transition with ⟨returnedBase,_returnedBound,nextMatched,value⟩ |
    ⟨nextLower,value⟩ | ⟨nextUpper,value⟩
  · by_cases small : returnedBase≤6
    · exact Or.inl (Or.inl ⟨returnedBase,small,nextMatched,value⟩)
    · exact Or.inr ⟨room,⟨returnedBase,by omega,_returnedBound,nextMatched⟩,
        by omega,nextLowU,nextLowT⟩
  · exact Or.inl (Or.inr (Or.inl ⟨nextLower,value⟩))
  · have uBound := hU.2.2.1 (k+1) (by omega)
    exact Or.inl (Or.inr (Or.inr ⟨nextUpper,value,by omega⟩))

private theorem high_matched_low_eleven_first_exit
    (P U : Nat → Nat) (W L k : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ s,s<W+1 → nextColumns P W s=U s) (hP0 : P 0=10)
    (hcU : carry U L=0) (frame : HighMatchedLowElevenFrame P U W L k) :
    HighMatchedLowElevenFirstExit P U W L k := by
  have descend : ∀ fuel j,W-j=fuel →
      HighMatchedLowElevenFrame P U W L j →
      HighMatchedLowElevenFirstExit P U W L j := by
    intro fuel
    induction fuel using Nat.strongRecOn with
    | ind fuel ih =>
      intro j measured current
      obtain ⟨base,baseLower,baseUpper,matched,room,nextLowU,nextLowT,transition⟩ :=
        high_matched_low_eleven_step P U W L j hP hU hLW hGrowP hPU hP0 hcU current
      rcases transition with exitRows | nextFrame
      · refine ⟨j+1,base,by omega,room,baseLower,baseUpper,?_,?_,
          nextLowU,nextLowT,exitRows⟩
        · have index : j+1-1=j := by omega
          simpa only [index] using matched
        · intro s lower upper
          have same : s=j := by omega
          simpa only [same] using current
      · have smaller : W-(j+1)<fuel := by omega
        obtain ⟨finish,previousBase,after,finishInside,previousLower,previousUpper,
          previousMatched,states,lowU,lowT,exitRows⟩ :=
          ih (W-(j+1)) smaller (j+1) rfl nextFrame
        refine ⟨finish,previousBase,by omega,finishInside,previousLower,
          previousUpper,previousMatched,?_,lowU,lowT,exitRows⟩
        intro s lower upper
        by_cases same : s=j
        · simpa only [same] using current
        · exact states s (by omega) upper
  exact descend (W-k) k rfl frame

theorem same_high_matched_low_eleven_finite_return
    (P U : Nat → Nat) (W L k : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ s,s<W+1 → nextColumns P W s=U s) (hP0 : P 0=10)
    (hcU : carry U L=0) (frame : HighMatchedLowElevenFrame P U W L k) :
    HighMatchedLowElevenReturn P U W L k := by
  obtain ⟨finish,previousBase,after,finishInside,previousLower,previousUpper,
    previousMatched,states,lowU,lowT,exitRows⟩ :=
    high_matched_low_eleven_first_exit P U W L k hP hU hLW hGrowP hPU hP0 hcU frame
  have continuation : HighMatchedPositiveContinuation P U W finish previousBase := by
    rcases exitRows with ⟨returnedBase,small,matched,value⟩ |
      ⟨lower,_lowerValue⟩ | ⟨upper,_upperValue,_previousBound⟩
    · by_cases zero : returnedBase=0
      · have matchedZero : Matched P W finish 0 := by
          simpa only [zero] using matched
        have transient : HeadTenTransient P W finish := Or.inr (Or.inl matchedZero)
        exact Or.inr ⟨transient,same_head_ten_transient_finite_positive_exit
          P U W finish hP hGrowP hPU hP0 finishInside transient⟩
      · exact Or.inl ⟨returnedBase,by omega,small,matched,value⟩
    · have transient : HeadTenTransient P W finish := Or.inl lower
      exact Or.inr ⟨transient,same_head_ten_transient_finite_positive_exit
        P U W finish hP hGrowP hPU hP0 finishInside transient⟩
    · have transient : HeadTenTransient P W finish := Or.inr (Or.inr upper)
      exact Or.inr ⟨transient,same_head_ten_transient_finite_positive_exit
        P U W finish hP hGrowP hPU hP0 finishInside transient⟩
  exact ⟨finish,previousBase,after,finishInside,previousLower,previousUpper,
    previousMatched,states,lowU,lowT,exitRows,continuation⟩

private theorem selected_physical_rows
    (U : Nat → Nat) (L finish : Nat)
    (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (inside : finish<L)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (lowU : carry U finish=1) (lowT : carry (nextColumns U L) finish=1) :
    HighMatchedSelectedPhysicalRows U L finish := by
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  change Admissible L T at hT
  change Admissible L R at hR
  change carry T L=0 at hcT
  change carry R L=0 at hcR
  change carry T finish=1 at lowT
  have et : T finish=(U finish+1)%10+
      (U finish+carry U (L-(finish+1)))%10 := by
    have step := row_ng U L finish hU inside hcU
    simpa only [lowU] using step
  have er : R finish=(T finish+1)%10+
      (T finish+carry T (L-(finish+1)))%10 := by
    have step := row_ng T L finish hT inside hcT
    simpa only [lowT] using step
  have eq : Q finish=(R finish+carry R finish)%10+
      (R finish+carry R (L-(finish+1)))%10 :=
    row_ng R L finish hR inside hcR
  exact ⟨row_bit R L finish hR (by omega),
    row_bit U L (L-(finish+1)) hU (Nat.sub_le _ _),
    row_bit T L (L-(finish+1)) hT (Nat.sub_le _ _),
    row_bit R L (L-(finish+1)) hR (Nat.sub_le _ _),
    et,er,eq,row_low R finish,
    row_high U L finish hU inside,row_high T L finish hT inside,
    row_high R L finish hR inside⟩

theorem same_fifteen_nine_next_thirteen_finite_positive_return
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ j,j<W+1 → nextColumns P W j=U j) (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (entry : FifteenNineEntry P U W L i)
    (qThirteen : nextColumns (nextColumns (nextColumns U L) L) L (i+1)=13) :
    FifteenThirteenMatchedAdvance P U W L i ∧
      HighMatchedLowElevenPhysicalReturn P U W L (i+2) := by
  have parent := same_fifteen_nine_next_thirteen_matched_advance
    P U W L i hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR entry qThirteen
  have nextMatched := parent.2.1
  obtain ⟨inside,base,baseLower,baseUpper,matched,value⟩ := nextMatched
  have lowU : carry U (i+2)=1 := parent.2.2.1
  have lowT : carry (nextColumns U L) (i+2)=1 := parent.2.2.2.1
  have frame : HighMatchedLowElevenFrame P U W L (i+2) :=
    ⟨inside,⟨base,baseLower,baseUpper,matched⟩,by omega,lowU,lowT⟩
  obtain ⟨finish,previousBase,after,finishInside,previousLower,previousUpper,
    previousMatched,states,selectedLowU,selectedLowT,exitRows,continuation⟩ :=
    same_high_matched_low_eleven_finite_return
      P U W L (i+2) hP hU hLW hGrowP hPU hP0 hcU frame
  have selectedRows := selected_physical_rows U L finish hU hT hR
    (by omega) hcU hcT hcR selectedLowU selectedLowT
  exact ⟨parent,finish,previousBase,after,finishInside,previousLower,previousUpper,
    previousMatched,states,selectedLowU,selectedLowT,exitRows,continuation,selectedRows⟩

#check same_high_matched_low_eleven_finite_return
#print axioms same_high_matched_low_eleven_finite_return
#check same_fifteen_nine_next_thirteen_finite_positive_return
#print axioms same_fifteen_nine_next_thirteen_finite_positive_return

end P196.Research.OneEightLow111ThirteenHighMatchedReturn
