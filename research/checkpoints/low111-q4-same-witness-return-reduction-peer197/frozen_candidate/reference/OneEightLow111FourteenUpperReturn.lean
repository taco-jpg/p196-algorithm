import OneEightLow111ZeroPositiveFutureFilter

namespace P196.Research.OneEightLow111FourteenUpperReturn
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.OneTenEightSeventeenNinePhase
open P196.Research.OneTenEightSeventeenFullPhase
open P196.Research.NineMatchedAncestorPorts
open P196.Research.ActualAncestorPhaseClosure
open P196.Research.EightSeventeenExitPorts
open P196.Research.EightSeventeenFourteenMatchedReturn
open P196.Research.OneEightLow111Corridor
open P196.Research.OneEightLow111LowerReturn
open P196.Research.HeadTenTransientPositiveReturn
open P196.Research.HeadTenTransientReflectedCarries
open P196.Research.OneEightLow111ZeroNineFutureEntry
open P196.Research.OneEightLow111ZeroPositiveMatchedReturn
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000
open P196.Research.OneEightLow111ZeroPositiveFutureFilter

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

private theorem low100_high111_bounded_fourteen
    (u t r q a b c : Nat)
    (hu : u≤14) (ha : a≤1) (hb : b≤1) (hc : c≤1)
    (uh : 1=(u+a)/10) (th : 1=(t+b)/10) (rh : 1=(r+c)/10)
    (et : t=(u+1)%10+(u+a)%10)
    (er : r=t%10+(t+b)%10)
    (eq : q=r%10+(r+c)%10) :
    u=14 ∧ t=9 ∧ r=9 ∧ q=9 ∧ a=0 ∧ b=1 ∧ c=1 := by
  have lower : 9≤u := by omega
  by_cases nine : u=9
  · have aOne : a=1 := by omega
    have tZero : t=0 := by
      simpa only [nine,aOne,Nat.reduceAdd,Nat.reduceMod] using et
    omega
  · have uLower : 10≤u := by omega
    have divOne : (u+1)/10=1 := by omega
    have divBack : (u+a)/10=1 := by omega
    have modOne := Nat.mod_add_div (u+1) 10
    have modBack := Nat.mod_add_div (u+a) 10
    rw [divOne] at modOne
    rw [divBack] at modBack
    have balance : t+20=2*u+a+1 := by omega
    have tCases : t=9 ∨ t=10 := by omega
    rcases tCases with tNine | tTen
    · have bOne : b=1 := by omega
      have rNine : r=9 := by
        simpa only [tNine,bOne,Nat.reduceAdd,Nat.reduceMod] using er
      have cOne : c=1 := by omega
      have qNine : q=9 := by
        simpa only [rNine,cOne,Nat.reduceAdd,Nat.reduceMod] using eq
      exact ⟨by omega,tNine,rNine,qNine,by omega,bOne,cOne⟩
    · have small : b<10 := by omega
      have modBack : (10+b)%10=b := by
        rw [Nat.add_mod]
        simp only [Nat.reduceMod,Nat.zero_add,Nat.mod_mod,Nat.mod_eq_of_lt small]
      have rSmall : r=b := by
        simpa only [tTen,Nat.reduceMod,modBack,Nat.zero_add] using er
      omega

private theorem low100_high011_bounded_nine
    (u t r q a b c : Nat)
    (hu : u≤9) (ha : a≤1) (hb : b≤1) (hc : c≤1)
    (uh : 0=(u+a)/10) (th : 1=(t+b)/10) (rh : 1=(r+c)/10)
    (et : t=(u+1)%10+(u+a)%10)
    (er : r=t%10+(t+b)%10)
    (eq : q=r%10+(r+c)%10) :
    (u=4 ∧ t=9 ∧ r=9 ∧ q=9 ∧ a=0 ∧ b=1 ∧ c=1) ∨
    (u=6 ∧ t=14 ∧ r=9 ∧ q=9 ∧ a=1 ∧ b=1 ∧ c=1) ∨
    (u=7 ∧ t=15+a ∧ r=10+2*a+b ∧ q=4*a+2*b+c) ∨
    (u=8 ∧ t=17+a ∧ r=14+2*a+b ∧ q=8+4*a+2*b+c) ∨
    (u=9 ∧ t=9 ∧ r=9 ∧ q=9 ∧ a=0 ∧ b=1 ∧ c=1) := by
  have backSmall : u+a<10 := by omega
  by_cases nine : u=9
  · have aZero : a=0 := by omega
    have tNine : t=9 := by
      simpa only [nine,aZero,Nat.reduceAdd,Nat.reduceMod] using et
    have bOne : b=1 := by omega
    have rNine : r=9 := by
      simpa only [tNine,bOne,Nat.reduceAdd,Nat.reduceMod] using er
    have cOne : c=1 := by omega
    have qNine : q=9 := by
      simpa only [rNine,cOne,Nat.reduceAdd,Nat.reduceMod] using eq
    exact Or.inr (Or.inr (Or.inr (Or.inr
      ⟨nine,tNine,rNine,qNine,aZero,bOne,cOne⟩)))
  · have uSmall : u+1<10 := by omega
    rw [Nat.mod_eq_of_lt uSmall,Nat.mod_eq_of_lt backSmall] at et
    have tBound : t≤18 := by omega
    have tLower : 9≤t := by omega
    by_cases tNine : t=9
    · have bOne : b=1 := by omega
      have rNine : r=9 := by
        simpa only [tNine,bOne,Nat.reduceAdd,Nat.reduceMod] using er
      have cOne : c=1 := by omega
      have qNine : q=9 := by
        simpa only [rNine,cOne,Nat.reduceAdd,Nat.reduceMod] using eq
      exact Or.inl ⟨by omega,tNine,rNine,qNine,by omega,bOne,cOne⟩
    · have tTen : 10≤t := by omega
      have tDiv : t/10=1 := by omega
      have tbDiv : (t+b)/10=1 := by omega
      have tMod := Nat.mod_add_div t 10
      have tbMod := Nat.mod_add_div (t+b) 10
      rw [tDiv] at tMod
      rw [tbDiv] at tbMod
      have rBalance : r+20=2*t+b := by omega
      have rBound : r≤17 := by omega
      have rLower : 9≤r := by omega
      have values : u=6 ∨ u=7 ∨ u=8 := by omega
      rcases values with uSix | uSeven | uEight
      · have aOne : a=1 := by omega
        have tFourteen : t=14 := by omega
        have bOne : b=1 := by omega
        have rNine : r=9 := by omega
        have cOne : c=1 := by omega
        have qNine : q=9 := by
          simpa only [rNine,cOne,Nat.reduceAdd,Nat.reduceMod] using eq
        exact Or.inr (Or.inl ⟨uSix,tFourteen,rNine,qNine,aOne,bOne,cOne⟩)
      · have rTen : 10≤r := by omega
        have rDiv : r/10=1 := by omega
        have rcDiv : (r+c)/10=1 := by omega
        have rMod := Nat.mod_add_div r 10
        have rcMod := Nat.mod_add_div (r+c) 10
        rw [rDiv] at rMod
        rw [rcDiv] at rcMod
        exact Or.inr (Or.inr (Or.inl ⟨uSeven,by omega,by omega,by omega⟩))
      · have rTen : 10≤r := by omega
        have rDiv : r/10=1 := by omega
        have rcDiv : (r+c)/10=1 := by omega
        have rMod := Nat.mod_add_div r 10
        have rcMod := Nat.mod_add_div (r+c) 10
        rw [rDiv] at rMod
        rw [rcDiv] at rcMod
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨uEight,by omega,by omega,by omega⟩)))

def UpperLow100Row (U : Nat → Nat) (L k : Nat) : Prop :=
  (U k=9 ∨ U k=14) ∧ nextColumns U L k=9 ∧
  nextColumns (nextColumns U L) L k=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L k=9 ∧
  carry U k=1 ∧ carry (nextColumns U L) k=0 ∧
  carry (nextColumns (nextColumns U L) L) k=0 ∧
  carry U (L-(k+1))=0 ∧ carry (nextColumns U L) (L-(k+1))=1 ∧
  carry (nextColumns (nextColumns U L) L) (L-(k+1))=1

def UpperLow100Ports (P U : Nat → Nat) (W L k : Nat) : Prop :=
  k+1<W ∧ UpperMismatch P W k ∧ UpperLow100Row U L k

def UpperLow100NextRows (U : Nat → Nat) (L k : Nat) : Prop :=
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let a := carry U (L-(k+1))
  let b := carry T (L-(k+1))
  let c := carry R (L-(k+1))
  (U k=4 ∧ T k=9 ∧ R k=9 ∧ Q k=9 ∧ a=0 ∧ b=1 ∧ c=1) ∨
  (U k=6 ∧ T k=14 ∧ R k=9 ∧ Q k=9 ∧ a=1 ∧ b=1 ∧ c=1) ∨
  (U k=7 ∧ T k=15+a ∧ R k=10+2*a+b ∧ Q k=4*a+2*b+c) ∨
  (U k=8 ∧ T k=17+a ∧ R k=14+2*a+b ∧ Q k=8+4*a+2*b+c) ∨
  (U k=9 ∧ T k=9 ∧ R k=9 ∧ Q k=9 ∧ a=0 ∧ b=1 ∧ c=1)

def UpperMatchedExitFuture (q : Nat → Nat) (L k b : Nat) : Prop :=
  carry q k=1 ∧ carry q (L-k)=b ∧
  nextColumns q L k=(q k+1)%10+(9+b)%10 ∧
  carry (nextColumns q L) k=0 ∧
  carry (nextColumns (nextColumns q L) (L+1)) k=1-b ∧
  q k≠3 ∧ q k≠8 ∧ q k≠12 ∧ q k≠17 ∧
  (q k=9 → CanonicalNineFuture q L k b)

private theorem upper_rows_values (U : Nat → Nat) (L k : Nat)
    (rows : UpperLow100NextRows U L k) :
    U k=4 ∨ U k=6 ∨ U k=7 ∨ U k=8 ∨ U k=9 := by
  rcases rows with h | h | h | h | h
  · exact Or.inl h.1
  · exact Or.inr (Or.inl h.1)
  · exact Or.inr (Or.inr (Or.inl h.1))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h.1)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h.1)))

private theorem upper_rows_nine (U : Nat → Nat) (L k : Nat)
    (rows : UpperLow100NextRows U L k) (nine : U k=9) :
    nextColumns U L k=9 ∧ nextColumns (nextColumns U L) L k=9 ∧
    nextColumns (nextColumns (nextColumns U L) L) L k=9 ∧
    carry U (L-(k+1))=0 ∧ carry (nextColumns U L) (L-(k+1))=1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(k+1))=1 := by
  rcases rows with h | h | h | h | h
  · omega
  · omega
  · omega
  · omega
  · exact h.2

theorem same_positive_fourteen_upper_entry
    (P U : Nat → Nat) (W L k : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ s, s<W+1 → nextColumns P W s=U s)
    (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (room : k+1<W) (matched : Matched P W k 4)
    (rows : ZeroNineNextRows U L k) (fourteen : U k=14) :
    U (k+1)=14 ∧ UpperLow100Ports P U W L (k+1) := by
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  change Admissible L T at hT
  change Admissible L R at hR
  change carry T L=0 at hcT
  change carry R L=0 at hcR
  obtain ⟨_values,uLow,tLow,rLow,_uBack,_tBack,_rBack,
    _emitT,_emitR,_emitQ,profile⟩ := rows
  obtain ⟨tNine,rNine,_qNine,uAfter,tAfter,rAfter⟩ := profile (Or.inr fourteen)
  change T k=9 at tNine
  change R k=9 at rNine
  change carry T k=0 at tLow
  change carry R k=0 at rLow
  change carry T (L-(k+1))=1 at tAfter
  change carry R (L-(k+1))=1 at rAfter
  have transition := P196.Research.ActualAncestorPhaseClosure.same_matched_ancestor_phase_step
    P U W k 4 hP room hGrowP hPU (by decide) matched
  have nextBound : U (k+1)≤14 := by
    rcases transition.2 with ⟨base,bounded,_next,value⟩ | ⟨_lower,value⟩ | ⟨_upper,value⟩
    · omega
    · omega
    · omega
  have inside : k+1<L := by omega
  have uLowNext : carry U (k+1)=1 := by rw [row_low U k,fourteen,uLow]
  have tLowNext : carry T (k+1)=0 := by rw [row_low T k,tNine,tLow]
  have rLowNext : carry R (k+1)=0 := by rw [row_low R k,rNine,rLow]
  have aBound := row_bit U L (L-(k+2)) hU (Nat.sub_le _ _)
  have bBound := row_bit T L (L-(k+2)) hT (Nat.sub_le _ _)
  have cBound := row_bit R L (L-(k+2)) hR (Nat.sub_le _ _)
  have uHigh := row_high U L (k+1) hU inside
  have tHigh := row_high T L (k+1) hT inside
  have rHigh := row_high R L (k+1) hR inside
  simp only [Nat.add_assoc,Nat.reduceAdd,uAfter] at uHigh
  simp only [Nat.add_assoc,Nat.reduceAdd,tAfter] at tHigh
  simp only [Nat.add_assoc,Nat.reduceAdd,rAfter] at rHigh
  have emitT := row_ng U L (k+1) hU inside hcU
  have emitR := row_ng T L (k+1) hT inside hcT
  have emitQ := row_ng R L (k+1) hR inside hcR
  change T (k+1)=_ at emitT
  change R (k+1)=_ at emitR
  change Q (k+1)=_ at emitQ
  simp only [Nat.add_assoc,Nat.reduceAdd,uLowNext] at emitT
  simp only [Nat.add_assoc,Nat.reduceAdd,tLowNext,Nat.add_zero] at emitR
  simp only [Nat.add_assoc,Nat.reduceAdd,rLowNext,Nat.add_zero] at emitQ
  obtain ⟨uFourteen,tNext,rNext,qNext,aZero,bOne,cOne⟩ :=
    low100_high111_bounded_fourteen (U (k+1)) (T (k+1)) (R (k+1)) (Q (k+1))
      (carry U (L-(k+2))) (carry T (L-(k+2))) (carry R (L-(k+2)))
      nextBound aBound bBound cBound uHigh tHigh rHigh emitT emitR emitQ
  have nextUpper : UpperMismatch P W (k+1) := by
    rcases transition.2 with ⟨base,bounded,_next,value⟩ | ⟨_lower,value⟩ | ⟨upper,_value⟩
    · omega
    · omega
    · exact upper
  have nextRoom : (k+1)+1<W := room_after_nonhead P W (k+1)
    hP room hP0 (by have nine := nextUpper.1; omega)
  refine ⟨uFourteen,nextRoom,nextUpper,Or.inr uFourteen,tNext,rNext,qNext,
    uLowNext,tLowNext,rLowNext,?_,?_,?_⟩
  · simpa only [Nat.add_assoc,Nat.reduceAdd] using aZero
  · simpa only [Nat.add_assoc,Nat.reduceAdd] using bOne
  · simpa only [Nat.add_assoc,Nat.reduceAdd] using cOne

def UpperLow100Arrival (P U : Nat → Nat) (W L k : Nat) : Prop :=
  k+1<W ∧ carry U k=1 ∧ carry (nextColumns U L) k=0 ∧
  carry (nextColumns (nextColumns U L) L) k=0 ∧
  carry U (L-k)=0 ∧ carry (nextColumns U L) (L-k)=1 ∧
  carry (nextColumns (nextColumns U L) L) (L-k)=1 ∧
  UpperLow100NextRows U L k ∧
  ((∃ base, (base=5 ∨ base=7 ∨ base=8 ∨ base=9) ∧
    Matched P W k base ∧ P k=base+9 ∧ carry P (k+1)=1 ∧
    carry P (W-k)=1 ∧ U k+1=base) ∨
   (UpperMismatch P W k ∧ U k=9)) ∧
  (U k=9 → UpperLow100Ports P U W L k)

theorem same_upper_low100_row_step
    (P U : Nat → Nat) (W L k : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ s, s<W+1 → nextColumns P W s=U s)
    (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (state : UpperLow100Ports P U W L k) :
    UpperLow100Arrival P U W L (k+1) := by
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  change Admissible L T at hT
  change Admissible L R at hR
  change carry T L=0 at hcT
  change carry R L=0 at hcR
  obtain ⟨room,upper,row⟩ := state
  change (U k=9 ∨ U k=14) ∧ T k=9 ∧ R k=9 ∧ Q k=9 ∧
    carry U k=1 ∧ carry T k=0 ∧ carry R k=0 ∧
    carry U (L-(k+1))=0 ∧ carry T (L-(k+1))=1 ∧
    carry R (L-(k+1))=1 at row
  obtain ⟨values,tNine,rNine,_qNine,uLow,tLow,rLow,uAfter,tAfter,rAfter⟩ := row
  obtain ⟨pBack,transition⟩ :=
    P196.Research.ActualAncestorPhaseClosure.same_upper_ancestor_phase_step
      P U W k hP room hGrowP hPU upper
  have uBound : U (k+1)≤9 := by
    rcases transition with ⟨base,_positive,bounded,_matched,value⟩ | ⟨_upper,value,_back⟩
    · omega
    · omega
  have inside : k+1<L := by omega
  have uLowNext : carry U (k+1)=1 := by
    rcases values with uNine | uFourteen
    · rw [row_low U k,uNine,uLow]
    · rw [row_low U k,uFourteen,uLow]
  have tLowNext : carry T (k+1)=0 := by rw [row_low T k,tNine,tLow]
  have rLowNext : carry R (k+1)=0 := by rw [row_low R k,rNine,rLow]
  have aBound := row_bit U L (L-(k+2)) hU (Nat.sub_le _ _)
  have bBound := row_bit T L (L-(k+2)) hT (Nat.sub_le _ _)
  have cBound := row_bit R L (L-(k+2)) hR (Nat.sub_le _ _)
  have uHigh := row_high U L (k+1) hU inside
  have tHigh := row_high T L (k+1) hT inside
  have rHigh := row_high R L (k+1) hR inside
  simp only [Nat.add_assoc,Nat.reduceAdd,uAfter] at uHigh
  simp only [Nat.add_assoc,Nat.reduceAdd,tAfter] at tHigh
  simp only [Nat.add_assoc,Nat.reduceAdd,rAfter] at rHigh
  have emitT := row_ng U L (k+1) hU inside hcU
  have emitR := row_ng T L (k+1) hT inside hcT
  have emitQ := row_ng R L (k+1) hR inside hcR
  change T (k+1)=_ at emitT
  change R (k+1)=_ at emitR
  change Q (k+1)=_ at emitQ
  simp only [Nat.add_assoc,Nat.reduceAdd,uLowNext] at emitT
  simp only [Nat.add_assoc,Nat.reduceAdd,tLowNext,Nat.add_zero] at emitR
  simp only [Nat.add_assoc,Nat.reduceAdd,rLowNext,Nat.add_zero] at emitQ
  have classified := low100_high011_bounded_nine
    (U (k+1)) (T (k+1)) (R (k+1)) (Q (k+1))
    (carry U (L-(k+2))) (carry T (L-(k+2))) (carry R (L-(k+2)))
    uBound aBound bBound cBound uHigh tHigh rHigh emitT emitR emitQ
  have rows : UpperLow100NextRows U L (k+1) := by
    simpa only [UpperLow100NextRows,Nat.add_assoc,Nat.reduceAdd] using classified
  have support := upper_rows_values U L (k+1) rows
  have outcome :
      (∃ base, (base=5 ∨ base=7 ∨ base=8 ∨ base=9) ∧
        Matched P W (k+1) base ∧ P (k+1)=base+9 ∧ carry P ((k+1)+1)=1 ∧
        carry P (W-(k+1))=1 ∧ U (k+1)+1=base) ∨
      (UpperMismatch P W (k+1) ∧ U (k+1)=9) := by
    rcases transition with ⟨base,_positive,bounded,matched,value⟩ | ⟨nextUpper,nine,_far⟩
    · have bases : base=5 ∨ base=7 ∨ base=8 ∨ base=9 := by omega
      have pValue : P (k+1)=base+9 := by
        have v := matched.1
        rw [pBack] at v
        simpa only [Nat.mul_one] using v
      have pLow : carry P ((k+1)+1)=1 := by
        have v := matched.2
        rw [pBack] at v
        exact v
      exact Or.inl ⟨base,bases,matched,pValue,pLow,pBack,value⟩
    · exact Or.inr ⟨nextUpper,nine⟩
  have nonhead : P (k+1)≠10 := by
    rcases outcome with ⟨base,bases,_matched,value,_low,_back,_emission⟩ | ⟨nextUpper,_nine⟩
    · omega
    · have value := nextUpper.1
      omega
  have nextRoom := room_after_nonhead P W (k+1) hP room hP0 nonhead
  refine ⟨nextRoom,uLowNext,tLowNext,rLowNext,uAfter,tAfter,rAfter,rows,outcome,?_⟩
  intro nine
  have nextUpper : UpperMismatch P W (k+1) := by
    rcases outcome with ⟨base,bases,_matched,_value,_low,_back,emission⟩ | ⟨atUpper,_nine⟩
    · omega
    · exact atUpper
  obtain ⟨tNext,rNext,qNext,aNext,bNext,cNext⟩ := upper_rows_nine U L (k+1) rows nine
  exact ⟨nextRoom,nextUpper,Or.inl nine,tNext,rNext,qNext,
    uLowNext,tLowNext,rLowNext,aNext,bNext,cNext⟩

private theorem future_after_canonical
    (q : Nat → Nat) (L k b : Nat)
    (hq : Admissible L q) (hB : Admissible (L+1) (nextColumns q L))
    (room : k+1<L) (hg : carry q L=1)
    (hcB : carry (nextColumns q L) (L+1)=0)
    (hcC : carry (nextColumns (nextColumns q L) (L+1)) (L+1)=0)
    (hsmall : ∀ s, s<L+1 →
      nextColumns (nextColumns (nextColumns q L) (L+1)) (L+1) s≤9)
    (hb : b≤1) (state : CanonicalNineFuture q L k b) :
    UpperMatchedExitFuture q L (k+1) b := by
  obtain ⟨qNine,qLow,qBack,bValue,bLow,cLow⟩ := state
  obtain ⟨support,qLowNext,qBackNext,bFormula,bLowNext,cLowNext⟩ :=
    same_canonical_nine_future_complete_step q L k b hq hB room hg hcB hcC hsmall
      hb qNine qLow qBack bValue bLow cLow
  refine ⟨qLowNext,qBackNext,bFormula,bLowNext,cLowNext,
    support.1,support.2.1,support.2.2.1,support.2.2.2.1,?_⟩
  intro nine
  obtain ⟨qLow',qBack',bValue',bLow',cLow'⟩ := support.2.2.2.2 nine
  refine ⟨nine,qLow',qBack',bValue',bLow',?_⟩
  intro zero
  simpa only [zero,Nat.sub_zero] using cLow'

private theorem upper_transient_edge
    (P U : Nat → Nat) (W k : Nat)
    (upper : UpperMismatch P W k) (edge : HeadTenTransientStep P U W k) :
    UpperMismatch P W (k+1) ∧ U (k+1)=9 := by
  rcases edge with h | h | h | h | h
  · have left := h.1.2.1
    have right := upper.2.1
    omega
  · have left := h.1.2.1
    have right := upper.2.1
    omega
  · have balance := h.1.2
    rw [upper.2.1,upper.2.2] at balance
    omega
  · have balance := h.1.2
    rw [upper.2.1,upper.2.2] at balance
    omega
  · exact h.2

def SameUpperLow100MatchedReturn
    (A P U : Nat → Nat) (V W L start b : Nat) : Prop :=
  ∃ finish base, start<finish ∧ finish+1<W ∧ finish<V ∧
    (base=5 ∨ base=7 ∨ base=8 ∨ base=9) ∧
    Matched P W finish base ∧ P finish=base+9 ∧
    carry P (finish+1)=1 ∧ carry P (W-finish)=1 ∧ U finish+1=base ∧
    (U finish=4 ∨ U finish=6 ∨ U finish=7 ∨ U finish=8) ∧
    carry U finish=1 ∧ carry (nextColumns U L) finish=0 ∧
    carry (nextColumns (nextColumns U L) L) finish=0 ∧
    carry U (L-finish)=0 ∧ carry (nextColumns U L) (L-finish)=1 ∧
    carry (nextColumns (nextColumns U L) L) (L-finish)=1 ∧
    UpperLow100NextRows U L finish ∧ AncestorPhase A V finish ∧
    UpperMatchedExitFuture (nextColumns (nextColumns (nextColumns U L) L) L) L finish b ∧
    (∀ s, start≤s → s<finish →
      UpperLow100Ports P U W L s ∧ AncestorPhase A V s ∧
      CanonicalNineFuture (nextColumns (nextColumns (nextColumns U L) L) L) L s b) ∧
    (∀ s, start<s → s<finish → U s=9)

theorem same_upper_low100_finite_matched_return
    (A P U : Nat → Nat) (V W L start b : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hQ : Admissible L (nextColumns (nextColumns (nextColumns U L) L) L))
    (hB : Admissible (L+1)
      (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L))
    (hWV : W=V+1) (hLW : L=W+1)
    (hGrowA : carry A V=1) (hGrowP : carry P W=1)
    (hAP : ∀ k, k<V+1 → nextColumns A V k=P k)
    (hPU : ∀ k, k<W+1 → nextColumns P W k=U k)
    (hP0 : P 0=10)
    (hcU : carry U L=0)
    (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (hcQ : carry (nextColumns (nextColumns (nextColumns U L) L) L) L=1)
    (hcB : carry
      (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)=0)
    (hcC : carry
      (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (L+1)=0)
    (hsmall : ∀ k, k<L+1 →
      nextColumns
        (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (L+1) k≤9)
    (hb : b≤1) (state : UpperLow100Ports P U W L start)
    (phase : AncestorPhase A V start)
    (future : CanonicalNineFuture (nextColumns (nextColumns (nextColumns U L) L) L) L start b) :
    SameUpperLow100MatchedReturn A P U V W L start b := by
  let Q := nextColumns (nextColumns (nextColumns U L) L) L
  obtain ⟨edge,after,edgeRoom,positive,_states,steps⟩ :=
    same_head_ten_transient_finite_positive_exit P U W start hP hGrowP hPU hP0
      (by have room := state.1; omega) (Or.inr (Or.inr state.2.1))
  have propagation : ∀ n, start+n≤edge →
      UpperLow100Ports P U W L (start+n) ∧ AncestorPhase A V (start+n) ∧
      CanonicalNineFuture Q L (start+n) b := by
    intro n
    induction n with
    | zero =>
      intro _bound
      simpa only [Nat.add_zero] using And.intro state (And.intro phase future)
    | succ n ih =>
      intro bound
      obtain ⟨atPorts,atPhase,atFuture⟩ := ih (by omega)
      have atEdge := steps (start+n) (by omega) (by omega)
      obtain ⟨_nextUpper,nextNine⟩ := upper_transient_edge P U W (start+n) atPorts.2.1 atEdge
      have arrival := same_upper_low100_row_step P U W L (start+n)
        hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR atPorts
      obtain ⟨nextRoom,_ul,_tl,_rl,_uh,_th,_rh,rows,_outcome,nextPorts⟩ := arrival
      have nextPhase := P196.Research.ActualAncestorPhaseClosure.same_ancestor_phase_successor
        A P V (start+n) hA (by omega) hGrowA hAP atPhase
      have nextFuture := future_after_canonical Q L (start+n) b hQ hB
        (by omega) hcQ hcB hcC hsmall hb atFuture
      have qNine := (upper_rows_nine U L ((start+n)+1) rows nextNine).2.2.1
      have canonical := nextFuture.2.2.2.2.2.2.2.2.2 qNine
      exact ⟨by simpa only [Nat.succ_eq_add_one,Nat.add_assoc] using nextPorts nextNine,
        by simpa only [Nat.succ_eq_add_one,Nat.add_assoc] using nextPhase,
        by simpa only [Nat.succ_eq_add_one,Nat.add_assoc] using canonical⟩
  have finalState := propagation (edge-start) (by omega)
  have finalIndex : start+(edge-start)=edge := by omega
  rw [finalIndex] at finalState
  obtain ⟨atPorts,atPhase,atFuture⟩ := finalState
  have finalArrival := same_upper_low100_row_step P U W L edge
    hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR atPorts
  obtain ⟨finalRoom,ul,tl,rl,uh,th,rh,rows,outcome,_nextPorts⟩ := finalArrival
  have finalPhase := P196.Research.ActualAncestorPhaseClosure.same_ancestor_phase_successor
    A P V edge hA (by omega) hGrowA hAP atPhase
  have finalFuture := future_after_canonical Q L edge b hQ hB
    (by omega) hcQ hcB hcC hsmall hb atFuture
  obtain ⟨selectedBase,_positive,_bounded,selectedMatch,_case⟩ := positive
  have selected : ∃ base, (base=5 ∨ base=7 ∨ base=8 ∨ base=9) ∧
      Matched P W (edge+1) base ∧ P (edge+1)=base+9 ∧ carry P ((edge+1)+1)=1 ∧
      carry P (W-(edge+1))=1 ∧ U (edge+1)+1=base := by
    rcases outcome with matched | ⟨upper,_nine⟩
    · exact matched
    · have balance := selectedMatch.2
      rw [upper.2.1,upper.2.2] at balance
      omega
  obtain ⟨base,bases,matched,pValue,pLow,pBack,emission⟩ := selected
  have sameBase : base=selectedBase := by
    have first := matched.1
    have second := selectedMatch.1
    rw [pBack] at first second
    omega
  subst base
  have uCases : U (edge+1)=4 ∨ U (edge+1)=6 ∨ U (edge+1)=7 ∨ U (edge+1)=8 := by omega
  refine ⟨edge+1,selectedBase,by omega,finalRoom,by omega,bases,matched,pValue,pLow,pBack,
    emission,uCases,ul,tl,rl,uh,th,rh,rows,finalPhase,finalFuture,?_,?_⟩
  · intro s lower upper
    have atSelected := propagation (s-start) (by omega)
    have index : start+(s-start)=s := by omega
    rw [index] at atSelected
    exact atSelected
  · intro s lower upper
    have before : start≤s-1 ∧ s-1<edge := by omega
    have current := propagation ((s-1)-start) (by omega)
    have index : start+((s-1)-start)=s-1 := by omega
    rw [index] at current
    have step := steps (s-1) before.1 before.2
    have nine := (upper_transient_edge P U W (s-1) current.1.2.1 step).2
    have succ : s-1+1=s := by omega
    simpa only [succ] using nine


def SameLowerFourteenUpperReturn
    (A P U : Nat → Nat) (V W L i : Nat) : Prop :=
  ∃ finish base, ((i+2<finish ∧ finish+1<W ∧ finish<V ∧
    (base=4 ∨ base=7 ∨ base=8) ∧
    Matched P W finish base ∧ P finish=base ∧
    carry P (finish+1)=0 ∧ carry P (W-finish)=0 ∧
    U finish=base+10 ∧
    (U finish=14 ∨ U finish=17 ∨ U finish=18) ∧
    ZeroNineNextRows U L finish ∧ AncestorPhase A V finish ∧
    MatchedExitFuture (nextColumns (nextColumns (nextColumns U L) L) L)
      L (i+2) finish
      (carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+2))) ∧
    (i+1<finish ∧ finish<W ∧ base≤8 ∧
      Matched P W finish base ∧ U finish=base+10 ∧
      (∀ s, i+1≤s → s<finish →
        LowerMismatch P W s ∧ (i+1<s → U s=9))) ∧
    (∀ s, i+2≤s → s<finish →
      LowerNinePorts P U W L s ∧ AncestorPhase A V s ∧
      (i+2<s →
        CanonicalNineFuture
          (nextColumns (nextColumns (nextColumns U L) L) L) L s
          (carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+2)))))) ∧
    PositiveMatchedFutureFilter U L finish) ∧
    (U finish=14 →
      SameUpperLow100MatchedReturn A P U V W L (finish+1)
        (carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+2))))

theorem same_positive_fourteen_finite_upper_return
    (A P U : Nat → Nat) (V W L i : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hQ : Admissible L (nextColumns (nextColumns (nextColumns U L) L) L))
    (hB : Admissible (L+1)
      (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L))
    (hWV : W=V+1) (hLW : L=W+1)
    (hGrowA : carry A V=1) (hGrowP : carry P W=1)
    (hAP : ∀ k, k<V+1 → nextColumns A V k=P k)
    (hPU : ∀ k, k<W+1 → nextColumns P W k=U k)
    (hP0 : P 0=10)
    (hcU : carry U L=0)
    (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (hcQ : carry (nextColumns (nextColumns (nextColumns U L) L) L) L=1)
    (hcB : carry
      (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)=0)
    (hcC : carry
      (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (L+1)=0)
    (hsmall : ∀ k, k<L+1 →
      nextColumns
        (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (L+1) k≤9)
    (hReturn : SameLowerPositiveFutureFilteredReturn A P U V W L i) :
    SameLowerFourteenUpperReturn A P U V W L i := by
  let Q := nextColumns (nextColumns (nextColumns U L) L) L
  obtain ⟨finish,base,retained⟩ := hReturn
  have original := retained.1
  obtain ⟨_after,room,_inside,_bases,matched,_pValue,_pLow,_pBack,
    emitted,_values,rows,phase,future,_lower,_run⟩ := original
  refine ⟨finish,base,retained,?_⟩
  intro fourteen
  have baseFour : base=4 := by omega
  have matchedFour : Matched P W finish 4 := by simpa only [baseFour] using matched
  obtain ⟨_nextFourteen,nextPorts⟩ := same_positive_fourteen_upper_entry P U W L finish
    hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR room matchedFour rows fourteen
  have nextRoom := nextPorts.1
  have nextPhase := P196.Research.ActualAncestorPhaseClosure.same_ancestor_phase_successor
    A P V finish hA (by omega) hGrowA hAP phase
  obtain ⟨_support,_ul,_tl,_rl,_uh,_th,_rh,_et,_er,_eq,profile⟩ := rows
  have qNine : Q finish=9 := (profile (Or.inr fourteen)).2.2.1
  have canonical := future.2.2.2.2.2 qNine
  have bit := row_bit Q L (L-(i+2)) hQ (Nat.sub_le _ _)
  have transported := future_after_canonical Q L finish (carry Q (L-(i+2)))
    hQ hB (by omega) hcQ hcB hcC hsmall bit canonical
  have qNext : Q (finish+1)=9 := nextPorts.2.2.2.2.2.1
  have nextCanonical := transported.2.2.2.2.2.2.2.2.2 qNext
  exact same_upper_low100_finite_matched_return A P U V W L (finish+1)
    (carry Q (L-(i+2))) hA hP hU hT hR hQ hB hWV hLW hGrowA hGrowP hAP hPU hP0
    hcU hcT hcR hcQ hcB hcC hsmall bit nextPorts nextPhase nextCanonical


theorem same_complete_phase_b_zero_fourteen_upper_return
    (A P U : Nat → Nat) (V W L i : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hQ : Admissible L (nextColumns (nextColumns (nextColumns U L) L) L))
    (hB : Admissible (L+1)
      (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L))
    (hWV : W=V+1) (hLW : L=W+1)
    (hGrowA : carry A V=1) (hGrowP : carry P W=1)
    (hAP : ∀ k, k<V+1 → nextColumns A V k=P k)
    (hPU : ∀ k, k<W+1 → nextColumns P W k=U k)
    (hP0 : P 0=10)
    (hcU : carry U L=0)
    (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (hcQ : carry (nextColumns (nextColumns (nextColumns U L) L) L) L=1)
    (hcB : carry
      (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)=0)
    (hcC : carry
      (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (L+1)=0)
    (hsmall : ∀ k, k<L+1 →
      nextColumns
        (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (L+1) k≤9)
    (hPhase : AncestorPhase A V i)
    (hBoundary : NineBoundary P U W L i)
    (hFuture : FutureBoundary (nextColumns (nextColumns (nextColumns U L) L) L) L i) :
    ((((((((∃ j, i≤j ∧ j+1<V ∧ j+2<W ∧ U (j+1)≠9 ∧
      (∀ k, i≤k → k≤j →
        NineBoundary P U W L k ∧ AncestorPhase A V k ∧
        FutureBoundary (nextColumns (nextColumns (nextColumns U L) L) L) L k ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=
          carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+1))) ∧
      (∀ k, i<k → k≤j → TripleNine U L k) ∧
      (∀ k, i≤k → k<j → PhaseSwap (P k) (P (k+1))) ∧
      AncestorPhase A V (j+1) ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠3 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠8 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠12 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠17 ∧
      ((P j=1 ∨ P j=10) → U (j+1)=10 ∨ U (j+1)=11)) ∧
    (∃ j, i≤j ∧ j+1<V ∧ j+2<W ∧ U (j+1)≠9 ∧
      (∀ k, i≤k → k≤j →
        NineBoundary P U W L k ∧ AncestorPhase A V k ∧
        FutureBoundary (nextColumns (nextColumns (nextColumns U L) L) L) L k ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=
          carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+1))) ∧
      (∀ k, i<k → k≤j → TripleNine U L k) ∧
      (∀ k, i≤k → k<j → PhaseSwap (P k) (P (k+1))) ∧
      AncestorPhase A V (j+1) ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠3 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠8 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠12 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠17 ∧
      ((P j=1 ∨ P j=10) → U (j+1)=10 ∨ U (j+1)=11) ∧
      ((P j=8 ∨ P j=17) →
      (j+2<W ∧
    (U (j+1)=10 ∨ U (j+1)=11 ∨ U (j+1)=12 ∨ U (j+1)=14) ∧
    ((P (j+1)+8=U (j+1) ∧ carry P (W-(j+1))=0 ∧ carry P (j+2)=0) ∨
     (P (j+1)=U (j+1)+1 ∧ carry P (W-(j+1))=1 ∧ carry P (j+2)=1)) ∧
    carry U (L-(j+2))≤1 ∧
    carry (nextColumns U L) (L-(j+2))≤1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(j+2))≤1 ∧
    ExitRows (U (j+1)) (nextColumns U L (j+1))
      (nextColumns (nextColumns U L) L (j+1))
      (nextColumns (nextColumns (nextColumns U L) L) L (j+1))
      (carry U (L-(j+2))) (carry (nextColumns U L) (L-(j+2)))
      (carry (nextColumns (nextColumns U L) L) (L-(j+2))) ∧
    carry U (j+2)=1 ∧
    carry (nextColumns U L) (j+2)=(nextColumns U L (j+1)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (j+2)=
      (nextColumns (nextColumns U L) L (j+1)+1)/10)))) ∧
    (∃ j, i≤j ∧ j+1<V ∧ j+2<W ∧ U (j+1)≠9 ∧
      (∀ k, i≤k → k≤j →
        NineBoundary P U W L k ∧ AncestorPhase A V k ∧
        FutureBoundary (nextColumns (nextColumns (nextColumns U L) L) L) L k ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=
          carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+1))) ∧
      (∀ k, i<k → k≤j → TripleNine U L k) ∧
      (∀ k, i≤k → k<j → PhaseSwap (P k) (P (k+1))) ∧
      AncestorPhase A V (j+1) ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠3 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠8 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠12 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠17 ∧
      ((P j=1 ∨ P j=10) → U (j+1)=10 ∨ U (j+1)=11) ∧
      ((P j=8 ∨ P j=17) →
      (j+2<W ∧
    (U (j+1)=10 ∨ U (j+1)=11 ∨ U (j+1)=12 ∨ U (j+1)=14) ∧
    ((P (j+1)+8=U (j+1) ∧ carry P (W-(j+1))=0 ∧ carry P (j+2)=0) ∨
     (P (j+1)=U (j+1)+1 ∧ carry P (W-(j+1))=1 ∧ carry P (j+2)=1)) ∧
    carry U (L-(j+2))≤1 ∧
    carry (nextColumns U L) (L-(j+2))≤1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(j+2))≤1 ∧
    ExitRows (U (j+1)) (nextColumns U L (j+1))
      (nextColumns (nextColumns U L) L (j+1))
      (nextColumns (nextColumns (nextColumns U L) L) L (j+1))
      (carry U (L-(j+2))) (carry (nextColumns U L) (L-(j+2)))
      (carry (nextColumns (nextColumns U L) L) (L-(j+2))) ∧
    carry U (j+2)=1 ∧
    carry (nextColumns U L) (j+2)=(nextColumns U L (j+1)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (j+2)=
      (nextColumns (nextColumns U L) L (j+1)+1)/10)) ∧
      ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)=1 ∧
    (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠3 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠8 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠12 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠17 ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L) (j+1)=9 →
      carry (nextColumns (nextColumns (nextColumns U L) L) L) (j+2)=1 ∧
      carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+2))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1)) ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (j+2)=0 ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (j+2)=0 ∧
      ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1))=0 ∧
        nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L (j+1)=9 ∧
        nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1) (j+1)=9 ∧
        carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-(j+2))=1 ∧
        carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) ((L+1)-(j+2))=1) ∨
       (carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1))=1 ∧
        nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L (j+1)=0 ∧
        nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1) (j+1)=
          carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-(j+2)))))) ∧
      ((P j=8 ∨ P j=17) →
        (∃ base, (base=2 ∨ base=3 ∨ base=4 ∨ base=6) ∧
      U (j+1)=base+8 ∧ Matched P W (j+1) base ∧
      (CarryTransfer base (P ((j+1) + 1)) (carry P ((j+1) + 2)) (carry P (W - (j+1)))
      (carry P (W - ((j+1) + 1))) (carry P (W - ((j+1) + 2))) (U ((j+1) + 1)) ∧
    ((∃ nextBase, nextBase ≤ 9 ∧ Matched P W ((j+1) + 1) nextBase ∧ U ((j+1) + 1) = base + nextBase) ∨
     (LowerMismatch P W ((j+1) + 1) ∧ U ((j+1) + 1) + 1 = base) ∨
     (UpperMismatch P W ((j+1) + 1) ∧ U ((j+1) + 1) = base + 10))) ∧
      U ((j+1)+1)≤base+10))))) ∧
    (∃ j, (i≤j ∧ j+1<V ∧ j+2<W ∧ U (j+1)≠9 ∧
      (∀ k, i≤k → k≤j →
        NineBoundary P U W L k ∧ AncestorPhase A V k ∧
        FutureBoundary (nextColumns (nextColumns (nextColumns U L) L) L) L k ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=
          carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+1))) ∧
      (∀ k, i<k → k≤j → TripleNine U L k) ∧
      (∀ k, i≤k → k<j → PhaseSwap (P k) (P (k+1))) ∧
      AncestorPhase A V (j+1) ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠3 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠8 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠12 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠17 ∧
      ((P j=1 ∨ P j=10) → U (j+1)=10 ∨ U (j+1)=11) ∧
      ((P j=8 ∨ P j=17) →
      (j+2<W ∧
    (U (j+1)=10 ∨ U (j+1)=11 ∨ U (j+1)=12 ∨ U (j+1)=14) ∧
    ((P (j+1)+8=U (j+1) ∧ carry P (W-(j+1))=0 ∧ carry P (j+2)=0) ∨
     (P (j+1)=U (j+1)+1 ∧ carry P (W-(j+1))=1 ∧ carry P (j+2)=1)) ∧
    carry U (L-(j+2))≤1 ∧
    carry (nextColumns U L) (L-(j+2))≤1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(j+2))≤1 ∧
    ExitRows (U (j+1)) (nextColumns U L (j+1))
      (nextColumns (nextColumns U L) L (j+1))
      (nextColumns (nextColumns (nextColumns U L) L) L (j+1))
      (carry U (L-(j+2))) (carry (nextColumns U L) (L-(j+2)))
      (carry (nextColumns (nextColumns U L) L) (L-(j+2))) ∧
    carry U (j+2)=1 ∧
    carry (nextColumns U L) (j+2)=(nextColumns U L (j+1)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (j+2)=
      (nextColumns (nextColumns U L) L (j+1)+1)/10)) ∧
      ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)=1 ∧
    (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠3 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠8 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠12 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠17 ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L) (j+1)=9 →
      carry (nextColumns (nextColumns (nextColumns U L) L) L) (j+2)=1 ∧
      carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+2))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1)) ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (j+2)=0 ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (j+2)=0 ∧
      ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1))=0 ∧
        nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L (j+1)=9 ∧
        nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1) (j+1)=9 ∧
        carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-(j+2))=1 ∧
        carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) ((L+1)-(j+2))=1) ∨
       (carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1))=1 ∧
        nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L (j+1)=0 ∧
        nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1) (j+1)=
          carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-(j+2)))))) ∧
      ((P j=8 ∨ P j=17) →
        (∃ base, (base=2 ∨ base=3 ∨ base=4 ∨ base=6) ∧
      U (j+1)=base+8 ∧ Matched P W (j+1) base ∧
      (CarryTransfer base (P ((j+1) + 1)) (carry P ((j+1) + 2)) (carry P (W - (j+1)))
      (carry P (W - ((j+1) + 1))) (carry P (W - ((j+1) + 2))) (U ((j+1) + 1)) ∧
    ((∃ nextBase, nextBase ≤ 9 ∧ Matched P W ((j+1) + 1) nextBase ∧ U ((j+1) + 1) = base + nextBase) ∨
     (LowerMismatch P W ((j+1) + 1) ∧ U ((j+1) + 1) + 1 = base) ∨
     (UpperMismatch P W ((j+1) + 1) ∧ U ((j+1) + 1) = base + 10))) ∧
      U ((j+1)+1)≤base+10)))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 →
        ((nextColumns (nextColumns (nextColumns U L) L) L (j+1)=9 ∧
    j+3<W ∧
    FourteenSuccessorRows (U (j+2)) (nextColumns U L (j+2))
      (nextColumns (nextColumns U L) L (j+2))
      (nextColumns (nextColumns (nextColumns U L) L) L (j+2))
      (carry U (L-(j+3))) (carry (nextColumns U L) (L-(j+3)))
      (carry (nextColumns (nextColumns U L) L) (L-(j+3))) ∧
    (∃ base, (base=3 ∨ base=4 ∨ base=5 ∨ base=8) ∧
      Matched P W (j+2) base ∧ U (j+2)=6+base) ∧
    carry U (L-(j+3))≤1 ∧
    carry (nextColumns U L) (L-(j+3))≤1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(j+3))≤1 ∧
    carry U (j+3)=1 ∧
    carry (nextColumns U L) (j+3)=(nextColumns U L (j+2)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (j+3)=
      (nextColumns (nextColumns U L) L (j+2)+1)/10 ∧
    (U (j+2)=14 → ((j+2)+1<W ∧ U ((j+2)+1)=9 ∧
    nextColumns U L ((j+2)+1)=9 ∧
    nextColumns (nextColumns U L) L ((j+2)+1)=9 ∧
    nextColumns (nextColumns (nextColumns U L) L) L ((j+2)+1)=9 ∧
    Matched P W ((j+2)+1) 1 ∧
    carry U ((j+2)+2)=1 ∧ carry (nextColumns U L) ((j+2)+2)=1 ∧
    carry (nextColumns (nextColumns U L) L) ((j+2)+2)=1 ∧
    carry U (L-((j+2)+2))=0 ∧ carry (nextColumns U L) (L-((j+2)+2))=0 ∧
    carry (nextColumns (nextColumns U L) L) (L-((j+2)+2))=0 ∧
    ((j+2)+2<W ∨ W=(j+2)+2) ∧
    (W=(j+2)+2 → P ((j+2)+1)=10)))) ∧
        (carry ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)=1 ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠3 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠8 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠12 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠17 ∧
    (((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)=9 →
      carry ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+2)=1 ∧
      carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+2))=carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1)) ∧
      carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((j+1)+2)=0 ∧
      carry (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1)) ((j+1)+2)=0 ∧
      ((carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1))=0 ∧
        nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L ((j+1)+1)=9 ∧
        nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1) ((j+1)+1)=9 ∧
        carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((L+1)-((j+1)+2))=1 ∧
        carry (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1)) ((L+1)-((j+1)+2))=1) ∨
       (carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1))=1 ∧
        nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L ((j+1)+1)=0 ∧
        nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1) ((j+1)+1)=
          carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((L+1)-((j+1)+2)))))))))) ∧
    (∃ j, ((i≤j ∧ j+1<V ∧ j+2<W ∧ U (j+1)≠9 ∧
      (∀ k, i≤k → k≤j →
        NineBoundary P U W L k ∧ AncestorPhase A V k ∧
        FutureBoundary (nextColumns (nextColumns (nextColumns U L) L) L) L k ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=
          carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+1))) ∧
      (∀ k, i<k → k≤j → TripleNine U L k) ∧
      (∀ k, i≤k → k<j → PhaseSwap (P k) (P (k+1))) ∧
      AncestorPhase A V (j+1) ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠3 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠8 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠12 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠17 ∧
      ((P j=1 ∨ P j=10) → U (j+1)=10 ∨ U (j+1)=11) ∧
      ((P j=8 ∨ P j=17) →
      (j+2<W ∧
    (U (j+1)=10 ∨ U (j+1)=11 ∨ U (j+1)=12 ∨ U (j+1)=14) ∧
    ((P (j+1)+8=U (j+1) ∧ carry P (W-(j+1))=0 ∧ carry P (j+2)=0) ∨
     (P (j+1)=U (j+1)+1 ∧ carry P (W-(j+1))=1 ∧ carry P (j+2)=1)) ∧
    carry U (L-(j+2))≤1 ∧
    carry (nextColumns U L) (L-(j+2))≤1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(j+2))≤1 ∧
    ExitRows (U (j+1)) (nextColumns U L (j+1))
      (nextColumns (nextColumns U L) L (j+1))
      (nextColumns (nextColumns (nextColumns U L) L) L (j+1))
      (carry U (L-(j+2))) (carry (nextColumns U L) (L-(j+2)))
      (carry (nextColumns (nextColumns U L) L) (L-(j+2))) ∧
    carry U (j+2)=1 ∧
    carry (nextColumns U L) (j+2)=(nextColumns U L (j+1)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (j+2)=
      (nextColumns (nextColumns U L) L (j+1)+1)/10)) ∧
      ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)=1 ∧
    (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠3 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠8 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠12 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠17 ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L) (j+1)=9 →
      carry (nextColumns (nextColumns (nextColumns U L) L) L) (j+2)=1 ∧
      carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+2))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1)) ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (j+2)=0 ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (j+2)=0 ∧
      ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1))=0 ∧
        nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L (j+1)=9 ∧
        nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1) (j+1)=9 ∧
        carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-(j+2))=1 ∧
        carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) ((L+1)-(j+2))=1) ∨
       (carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1))=1 ∧
        nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L (j+1)=0 ∧
        nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1) (j+1)=
          carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-(j+2)))))) ∧
      ((P j=8 ∨ P j=17) →
        (∃ base, (base=2 ∨ base=3 ∨ base=4 ∨ base=6) ∧
      U (j+1)=base+8 ∧ Matched P W (j+1) base ∧
      (CarryTransfer base (P ((j+1) + 1)) (carry P ((j+1) + 2)) (carry P (W - (j+1)))
      (carry P (W - ((j+1) + 1))) (carry P (W - ((j+1) + 2))) (U ((j+1) + 1)) ∧
    ((∃ nextBase, nextBase ≤ 9 ∧ Matched P W ((j+1) + 1) nextBase ∧ U ((j+1) + 1) = base + nextBase) ∨
     (LowerMismatch P W ((j+1) + 1) ∧ U ((j+1) + 1) + 1 = base) ∨
     (UpperMismatch P W ((j+1) + 1) ∧ U ((j+1) + 1) = base + 10))) ∧
      U ((j+1)+1)≤base+10)))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 →
        ((nextColumns (nextColumns (nextColumns U L) L) L (j+1)=9 ∧
    j+3<W ∧
    FourteenSuccessorRows (U (j+2)) (nextColumns U L (j+2))
      (nextColumns (nextColumns U L) L (j+2))
      (nextColumns (nextColumns (nextColumns U L) L) L (j+2))
      (carry U (L-(j+3))) (carry (nextColumns U L) (L-(j+3)))
      (carry (nextColumns (nextColumns U L) L) (L-(j+3))) ∧
    (∃ base, (base=3 ∨ base=4 ∨ base=5 ∨ base=8) ∧
      Matched P W (j+2) base ∧ U (j+2)=6+base) ∧
    carry U (L-(j+3))≤1 ∧
    carry (nextColumns U L) (L-(j+3))≤1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(j+3))≤1 ∧
    carry U (j+3)=1 ∧
    carry (nextColumns U L) (j+3)=(nextColumns U L (j+2)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (j+3)=
      (nextColumns (nextColumns U L) L (j+2)+1)/10 ∧
    (U (j+2)=14 → ((j+2)+1<W ∧ U ((j+2)+1)=9 ∧
    nextColumns U L ((j+2)+1)=9 ∧
    nextColumns (nextColumns U L) L ((j+2)+1)=9 ∧
    nextColumns (nextColumns (nextColumns U L) L) L ((j+2)+1)=9 ∧
    Matched P W ((j+2)+1) 1 ∧
    carry U ((j+2)+2)=1 ∧ carry (nextColumns U L) ((j+2)+2)=1 ∧
    carry (nextColumns (nextColumns U L) L) ((j+2)+2)=1 ∧
    carry U (L-((j+2)+2))=0 ∧ carry (nextColumns U L) (L-((j+2)+2))=0 ∧
    carry (nextColumns (nextColumns U L) L) (L-((j+2)+2))=0 ∧
    ((j+2)+2<W ∨ W=(j+2)+2) ∧
    (W=(j+2)+2 → P ((j+2)+1)=10)))) ∧
        (carry ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)=1 ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠3 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠8 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠12 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠17 ∧
    (((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)=9 →
      carry ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+2)=1 ∧
      carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+2))=carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1)) ∧
      carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((j+1)+2)=0 ∧
      carry (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1)) ((j+1)+2)=0 ∧
      ((carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1))=0 ∧
        nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L ((j+1)+1)=9 ∧
        nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1) ((j+1)+1)=9 ∧
        carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((L+1)-((j+1)+2))=1 ∧
        carry (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1)) ((L+1)-((j+1)+2))=1) ∨
       (carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1))=1 ∧
        nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L ((j+1)+1)=0 ∧
        nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1) ((j+1)+1)=
          carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((L+1)-((j+1)+2))))))))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 → U (j+2)=14 → j+4<W))) ∧
    (∃ j, (((i≤j ∧ j+1<V ∧ j+2<W ∧ U (j+1)≠9 ∧
      (∀ k, i≤k → k≤j →
        NineBoundary P U W L k ∧ AncestorPhase A V k ∧
        FutureBoundary (nextColumns (nextColumns (nextColumns U L) L) L) L k ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=
          carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+1))) ∧
      (∀ k, i<k → k≤j → TripleNine U L k) ∧
      (∀ k, i≤k → k<j → PhaseSwap (P k) (P (k+1))) ∧
      AncestorPhase A V (j+1) ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠3 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠8 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠12 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠17 ∧
      ((P j=1 ∨ P j=10) → U (j+1)=10 ∨ U (j+1)=11) ∧
      ((P j=8 ∨ P j=17) →
      (j+2<W ∧
    (U (j+1)=10 ∨ U (j+1)=11 ∨ U (j+1)=12 ∨ U (j+1)=14) ∧
    ((P (j+1)+8=U (j+1) ∧ carry P (W-(j+1))=0 ∧ carry P (j+2)=0) ∨
     (P (j+1)=U (j+1)+1 ∧ carry P (W-(j+1))=1 ∧ carry P (j+2)=1)) ∧
    carry U (L-(j+2))≤1 ∧
    carry (nextColumns U L) (L-(j+2))≤1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(j+2))≤1 ∧
    ExitRows (U (j+1)) (nextColumns U L (j+1))
      (nextColumns (nextColumns U L) L (j+1))
      (nextColumns (nextColumns (nextColumns U L) L) L (j+1))
      (carry U (L-(j+2))) (carry (nextColumns U L) (L-(j+2)))
      (carry (nextColumns (nextColumns U L) L) (L-(j+2))) ∧
    carry U (j+2)=1 ∧
    carry (nextColumns U L) (j+2)=(nextColumns U L (j+1)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (j+2)=
      (nextColumns (nextColumns U L) L (j+1)+1)/10)) ∧
      ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)=1 ∧
    (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠3 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠8 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠12 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠17 ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L) (j+1)=9 →
      carry (nextColumns (nextColumns (nextColumns U L) L) L) (j+2)=1 ∧
      carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+2))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1)) ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (j+2)=0 ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (j+2)=0 ∧
      ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1))=0 ∧
        nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L (j+1)=9 ∧
        nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1) (j+1)=9 ∧
        carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-(j+2))=1 ∧
        carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) ((L+1)-(j+2))=1) ∨
       (carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1))=1 ∧
        nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L (j+1)=0 ∧
        nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1) (j+1)=
          carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-(j+2)))))) ∧
      ((P j=8 ∨ P j=17) →
        (∃ base, (base=2 ∨ base=3 ∨ base=4 ∨ base=6) ∧
      U (j+1)=base+8 ∧ Matched P W (j+1) base ∧
      (CarryTransfer base (P ((j+1) + 1)) (carry P ((j+1) + 2)) (carry P (W - (j+1)))
      (carry P (W - ((j+1) + 1))) (carry P (W - ((j+1) + 2))) (U ((j+1) + 1)) ∧
    ((∃ nextBase, nextBase ≤ 9 ∧ Matched P W ((j+1) + 1) nextBase ∧ U ((j+1) + 1) = base + nextBase) ∨
     (LowerMismatch P W ((j+1) + 1) ∧ U ((j+1) + 1) + 1 = base) ∨
     (UpperMismatch P W ((j+1) + 1) ∧ U ((j+1) + 1) = base + 10))) ∧
      U ((j+1)+1)≤base+10)))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 →
        ((nextColumns (nextColumns (nextColumns U L) L) L (j+1)=9 ∧
    j+3<W ∧
    FourteenSuccessorRows (U (j+2)) (nextColumns U L (j+2))
      (nextColumns (nextColumns U L) L (j+2))
      (nextColumns (nextColumns (nextColumns U L) L) L (j+2))
      (carry U (L-(j+3))) (carry (nextColumns U L) (L-(j+3)))
      (carry (nextColumns (nextColumns U L) L) (L-(j+3))) ∧
    (∃ base, (base=3 ∨ base=4 ∨ base=5 ∨ base=8) ∧
      Matched P W (j+2) base ∧ U (j+2)=6+base) ∧
    carry U (L-(j+3))≤1 ∧
    carry (nextColumns U L) (L-(j+3))≤1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(j+3))≤1 ∧
    carry U (j+3)=1 ∧
    carry (nextColumns U L) (j+3)=(nextColumns U L (j+2)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (j+3)=
      (nextColumns (nextColumns U L) L (j+2)+1)/10 ∧
    (U (j+2)=14 → ((j+2)+1<W ∧ U ((j+2)+1)=9 ∧
    nextColumns U L ((j+2)+1)=9 ∧
    nextColumns (nextColumns U L) L ((j+2)+1)=9 ∧
    nextColumns (nextColumns (nextColumns U L) L) L ((j+2)+1)=9 ∧
    Matched P W ((j+2)+1) 1 ∧
    carry U ((j+2)+2)=1 ∧ carry (nextColumns U L) ((j+2)+2)=1 ∧
    carry (nextColumns (nextColumns U L) L) ((j+2)+2)=1 ∧
    carry U (L-((j+2)+2))=0 ∧ carry (nextColumns U L) (L-((j+2)+2))=0 ∧
    carry (nextColumns (nextColumns U L) L) (L-((j+2)+2))=0 ∧
    ((j+2)+2<W ∨ W=(j+2)+2) ∧
    (W=(j+2)+2 → P ((j+2)+1)=10)))) ∧
        (carry ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)=1 ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠3 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠8 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠12 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠17 ∧
    (((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)=9 →
      carry ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+2)=1 ∧
      carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+2))=carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1)) ∧
      carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((j+1)+2)=0 ∧
      carry (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1)) ((j+1)+2)=0 ∧
      ((carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1))=0 ∧
        nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L ((j+1)+1)=9 ∧
        nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1) ((j+1)+1)=9 ∧
        carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((L+1)-((j+1)+2))=1 ∧
        carry (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1)) ((L+1)-((j+1)+2))=1) ∨
       (carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1))=1 ∧
        nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L ((j+1)+1)=0 ∧
        nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1) ((j+1)+1)=
          carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((L+1)-((j+1)+2))))))))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 → U (j+2)=14 → j+4<W)) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 → U (j+2)=14 →
      ∃ exit, j+3≤exit ∧ exit+1<V ∧ exit+2<W ∧ U (exit+1)≠9 ∧
      OneEightLow111ExitPorts P U W L exit ∧ AncestorPhase A V (exit+1) ∧
      (∀ k, j+3≤k → k≤exit →
        OneEightLow111CompleteState A P U V W L k ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+3+1))) ∧
      (∀ k, j+3≤k → k<exit → OneEightLow111NineStep P U W L k)))) ∧
    (∃ j, ((((i≤j ∧ j+1<V ∧ j+2<W ∧ U (j+1)≠9 ∧
      (∀ k, i≤k → k≤j →
        NineBoundary P U W L k ∧ AncestorPhase A V k ∧
        FutureBoundary (nextColumns (nextColumns (nextColumns U L) L) L) L k ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=
          carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+1))) ∧
      (∀ k, i<k → k≤j → TripleNine U L k) ∧
      (∀ k, i≤k → k<j → PhaseSwap (P k) (P (k+1))) ∧
      AncestorPhase A V (j+1) ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠3 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠8 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠12 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠17 ∧
      ((P j=1 ∨ P j=10) → U (j+1)=10 ∨ U (j+1)=11) ∧
      ((P j=8 ∨ P j=17) →
      (j+2<W ∧
    (U (j+1)=10 ∨ U (j+1)=11 ∨ U (j+1)=12 ∨ U (j+1)=14) ∧
    ((P (j+1)+8=U (j+1) ∧ carry P (W-(j+1))=0 ∧ carry P (j+2)=0) ∨
     (P (j+1)=U (j+1)+1 ∧ carry P (W-(j+1))=1 ∧ carry P (j+2)=1)) ∧
    carry U (L-(j+2))≤1 ∧
    carry (nextColumns U L) (L-(j+2))≤1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(j+2))≤1 ∧
    ExitRows (U (j+1)) (nextColumns U L (j+1))
      (nextColumns (nextColumns U L) L (j+1))
      (nextColumns (nextColumns (nextColumns U L) L) L (j+1))
      (carry U (L-(j+2))) (carry (nextColumns U L) (L-(j+2)))
      (carry (nextColumns (nextColumns U L) L) (L-(j+2))) ∧
    carry U (j+2)=1 ∧
    carry (nextColumns U L) (j+2)=(nextColumns U L (j+1)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (j+2)=
      (nextColumns (nextColumns U L) L (j+1)+1)/10)) ∧
      ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)=1 ∧
    (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠3 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠8 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠12 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠17 ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L) (j+1)=9 →
      carry (nextColumns (nextColumns (nextColumns U L) L) L) (j+2)=1 ∧
      carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+2))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1)) ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (j+2)=0 ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (j+2)=0 ∧
      ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1))=0 ∧
        nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L (j+1)=9 ∧
        nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1) (j+1)=9 ∧
        carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-(j+2))=1 ∧
        carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) ((L+1)-(j+2))=1) ∨
       (carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1))=1 ∧
        nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L (j+1)=0 ∧
        nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1) (j+1)=
          carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-(j+2)))))) ∧
      ((P j=8 ∨ P j=17) →
        (∃ base, (base=2 ∨ base=3 ∨ base=4 ∨ base=6) ∧
      U (j+1)=base+8 ∧ Matched P W (j+1) base ∧
      (CarryTransfer base (P ((j+1) + 1)) (carry P ((j+1) + 2)) (carry P (W - (j+1)))
      (carry P (W - ((j+1) + 1))) (carry P (W - ((j+1) + 2))) (U ((j+1) + 1)) ∧
    ((∃ nextBase, nextBase ≤ 9 ∧ Matched P W ((j+1) + 1) nextBase ∧ U ((j+1) + 1) = base + nextBase) ∨
     (LowerMismatch P W ((j+1) + 1) ∧ U ((j+1) + 1) + 1 = base) ∨
     (UpperMismatch P W ((j+1) + 1) ∧ U ((j+1) + 1) = base + 10))) ∧
      U ((j+1)+1)≤base+10)))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 →
        ((nextColumns (nextColumns (nextColumns U L) L) L (j+1)=9 ∧
    j+3<W ∧
    FourteenSuccessorRows (U (j+2)) (nextColumns U L (j+2))
      (nextColumns (nextColumns U L) L (j+2))
      (nextColumns (nextColumns (nextColumns U L) L) L (j+2))
      (carry U (L-(j+3))) (carry (nextColumns U L) (L-(j+3)))
      (carry (nextColumns (nextColumns U L) L) (L-(j+3))) ∧
    (∃ base, (base=3 ∨ base=4 ∨ base=5 ∨ base=8) ∧
      Matched P W (j+2) base ∧ U (j+2)=6+base) ∧
    carry U (L-(j+3))≤1 ∧
    carry (nextColumns U L) (L-(j+3))≤1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(j+3))≤1 ∧
    carry U (j+3)=1 ∧
    carry (nextColumns U L) (j+3)=(nextColumns U L (j+2)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (j+3)=
      (nextColumns (nextColumns U L) L (j+2)+1)/10 ∧
    (U (j+2)=14 → ((j+2)+1<W ∧ U ((j+2)+1)=9 ∧
    nextColumns U L ((j+2)+1)=9 ∧
    nextColumns (nextColumns U L) L ((j+2)+1)=9 ∧
    nextColumns (nextColumns (nextColumns U L) L) L ((j+2)+1)=9 ∧
    Matched P W ((j+2)+1) 1 ∧
    carry U ((j+2)+2)=1 ∧ carry (nextColumns U L) ((j+2)+2)=1 ∧
    carry (nextColumns (nextColumns U L) L) ((j+2)+2)=1 ∧
    carry U (L-((j+2)+2))=0 ∧ carry (nextColumns U L) (L-((j+2)+2))=0 ∧
    carry (nextColumns (nextColumns U L) L) (L-((j+2)+2))=0 ∧
    ((j+2)+2<W ∨ W=(j+2)+2) ∧
    (W=(j+2)+2 → P ((j+2)+1)=10)))) ∧
        (carry ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)=1 ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠3 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠8 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠12 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠17 ∧
    (((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)=9 →
      carry ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+2)=1 ∧
      carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+2))=carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1)) ∧
      carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((j+1)+2)=0 ∧
      carry (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1)) ((j+1)+2)=0 ∧
      ((carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1))=0 ∧
        nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L ((j+1)+1)=9 ∧
        nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1) ((j+1)+1)=9 ∧
        carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((L+1)-((j+1)+2))=1 ∧
        carry (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1)) ((L+1)-((j+1)+2))=1) ∨
       (carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1))=1 ∧
        nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L ((j+1)+1)=0 ∧
        nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1) ((j+1)+1)=
          carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((L+1)-((j+1)+2))))))))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 → U (j+2)=14 → j+4<W)) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 → U (j+2)=14 →
      ∃ exit, j+3≤exit ∧ exit+1<V ∧ exit+2<W ∧ U (exit+1)≠9 ∧
      OneEightLow111ExitPorts P U W L exit ∧ AncestorPhase A V (exit+1) ∧
      (∀ k, j+3≤k → k≤exit →
        OneEightLow111CompleteState A P U V W L k ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+3+1))) ∧
      (∀ k, j+3≤k → k<exit → OneEightLow111NineStep P U W L k))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 → U (j+2)=14 →
        ∃ exit, (j+3≤exit ∧ exit+1<V ∧ exit+2<W ∧ U (exit+1)≠9 ∧
      OneEightLow111ExitPorts P U W L exit ∧ AncestorPhase A V (exit+1) ∧
      (∀ k, j+3≤k → k≤exit →
        OneEightLow111CompleteState A P U V W L k ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+3+1))) ∧
      (∀ k, j+3≤k → k<exit → OneEightLow111NineStep P U W L k)) ∧
          (U (exit+1)=0 → LowerHeadTenReturn P U W (exit+1))))) ∧
    (∃ j, (((((i≤j ∧ j+1<V ∧ j+2<W ∧ U (j+1)≠9 ∧
      (∀ k, i≤k → k≤j →
        NineBoundary P U W L k ∧ AncestorPhase A V k ∧
        FutureBoundary (nextColumns (nextColumns (nextColumns U L) L) L) L k ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=
          carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+1))) ∧
      (∀ k, i<k → k≤j → TripleNine U L k) ∧
      (∀ k, i≤k → k<j → PhaseSwap (P k) (P (k+1))) ∧
      AncestorPhase A V (j+1) ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠3 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠8 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠12 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠17 ∧
      ((P j=1 ∨ P j=10) → U (j+1)=10 ∨ U (j+1)=11) ∧
      ((P j=8 ∨ P j=17) →
      (j+2<W ∧
    (U (j+1)=10 ∨ U (j+1)=11 ∨ U (j+1)=12 ∨ U (j+1)=14) ∧
    ((P (j+1)+8=U (j+1) ∧ carry P (W-(j+1))=0 ∧ carry P (j+2)=0) ∨
     (P (j+1)=U (j+1)+1 ∧ carry P (W-(j+1))=1 ∧ carry P (j+2)=1)) ∧
    carry U (L-(j+2))≤1 ∧
    carry (nextColumns U L) (L-(j+2))≤1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(j+2))≤1 ∧
    ExitRows (U (j+1)) (nextColumns U L (j+1))
      (nextColumns (nextColumns U L) L (j+1))
      (nextColumns (nextColumns (nextColumns U L) L) L (j+1))
      (carry U (L-(j+2))) (carry (nextColumns U L) (L-(j+2)))
      (carry (nextColumns (nextColumns U L) L) (L-(j+2))) ∧
    carry U (j+2)=1 ∧
    carry (nextColumns U L) (j+2)=(nextColumns U L (j+1)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (j+2)=
      (nextColumns (nextColumns U L) L (j+1)+1)/10)) ∧
      ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)=1 ∧
    (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠3 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠8 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠12 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠17 ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L) (j+1)=9 →
      carry (nextColumns (nextColumns (nextColumns U L) L) L) (j+2)=1 ∧
      carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+2))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1)) ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (j+2)=0 ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (j+2)=0 ∧
      ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1))=0 ∧
        nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L (j+1)=9 ∧
        nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1) (j+1)=9 ∧
        carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-(j+2))=1 ∧
        carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) ((L+1)-(j+2))=1) ∨
       (carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1))=1 ∧
        nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L (j+1)=0 ∧
        nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1) (j+1)=
          carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-(j+2)))))) ∧
      ((P j=8 ∨ P j=17) →
        (∃ base, (base=2 ∨ base=3 ∨ base=4 ∨ base=6) ∧
      U (j+1)=base+8 ∧ Matched P W (j+1) base ∧
      (CarryTransfer base (P ((j+1) + 1)) (carry P ((j+1) + 2)) (carry P (W - (j+1)))
      (carry P (W - ((j+1) + 1))) (carry P (W - ((j+1) + 2))) (U ((j+1) + 1)) ∧
    ((∃ nextBase, nextBase ≤ 9 ∧ Matched P W ((j+1) + 1) nextBase ∧ U ((j+1) + 1) = base + nextBase) ∨
     (LowerMismatch P W ((j+1) + 1) ∧ U ((j+1) + 1) + 1 = base) ∨
     (UpperMismatch P W ((j+1) + 1) ∧ U ((j+1) + 1) = base + 10))) ∧
      U ((j+1)+1)≤base+10)))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 →
        ((nextColumns (nextColumns (nextColumns U L) L) L (j+1)=9 ∧
    j+3<W ∧
    FourteenSuccessorRows (U (j+2)) (nextColumns U L (j+2))
      (nextColumns (nextColumns U L) L (j+2))
      (nextColumns (nextColumns (nextColumns U L) L) L (j+2))
      (carry U (L-(j+3))) (carry (nextColumns U L) (L-(j+3)))
      (carry (nextColumns (nextColumns U L) L) (L-(j+3))) ∧
    (∃ base, (base=3 ∨ base=4 ∨ base=5 ∨ base=8) ∧
      Matched P W (j+2) base ∧ U (j+2)=6+base) ∧
    carry U (L-(j+3))≤1 ∧
    carry (nextColumns U L) (L-(j+3))≤1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(j+3))≤1 ∧
    carry U (j+3)=1 ∧
    carry (nextColumns U L) (j+3)=(nextColumns U L (j+2)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (j+3)=
      (nextColumns (nextColumns U L) L (j+2)+1)/10 ∧
    (U (j+2)=14 → ((j+2)+1<W ∧ U ((j+2)+1)=9 ∧
    nextColumns U L ((j+2)+1)=9 ∧
    nextColumns (nextColumns U L) L ((j+2)+1)=9 ∧
    nextColumns (nextColumns (nextColumns U L) L) L ((j+2)+1)=9 ∧
    Matched P W ((j+2)+1) 1 ∧
    carry U ((j+2)+2)=1 ∧ carry (nextColumns U L) ((j+2)+2)=1 ∧
    carry (nextColumns (nextColumns U L) L) ((j+2)+2)=1 ∧
    carry U (L-((j+2)+2))=0 ∧ carry (nextColumns U L) (L-((j+2)+2))=0 ∧
    carry (nextColumns (nextColumns U L) L) (L-((j+2)+2))=0 ∧
    ((j+2)+2<W ∨ W=(j+2)+2) ∧
    (W=(j+2)+2 → P ((j+2)+1)=10)))) ∧
        (carry ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)=1 ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠3 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠8 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠12 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠17 ∧
    (((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)=9 →
      carry ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+2)=1 ∧
      carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+2))=carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1)) ∧
      carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((j+1)+2)=0 ∧
      carry (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1)) ((j+1)+2)=0 ∧
      ((carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1))=0 ∧
        nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L ((j+1)+1)=9 ∧
        nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1) ((j+1)+1)=9 ∧
        carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((L+1)-((j+1)+2))=1 ∧
        carry (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1)) ((L+1)-((j+1)+2))=1) ∨
       (carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1))=1 ∧
        nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L ((j+1)+1)=0 ∧
        nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1) ((j+1)+1)=
          carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((L+1)-((j+1)+2))))))))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 → U (j+2)=14 → j+4<W)) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 → U (j+2)=14 →
      ∃ exit, j+3≤exit ∧ exit+1<V ∧ exit+2<W ∧ U (exit+1)≠9 ∧
      OneEightLow111ExitPorts P U W L exit ∧ AncestorPhase A V (exit+1) ∧
      (∀ k, j+3≤k → k≤exit →
        OneEightLow111CompleteState A P U V W L k ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+3+1))) ∧
      (∀ k, j+3≤k → k<exit → OneEightLow111NineStep P U W L k))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 → U (j+2)=14 →
        ∃ exit, (j+3≤exit ∧ exit+1<V ∧ exit+2<W ∧ U (exit+1)≠9 ∧
      OneEightLow111ExitPorts P U W L exit ∧ AncestorPhase A V (exit+1) ∧
      (∀ k, j+3≤k → k≤exit →
        OneEightLow111CompleteState A P U V W L k ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+3+1))) ∧
      (∀ k, j+3≤k → k<exit → OneEightLow111NineStep P U W L k)) ∧
          (U (exit+1)=0 → LowerHeadTenReturn P U W (exit+1)))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 → U (j+2)=14 →
        ∃ exit, ((j+3≤exit ∧ exit+1<V ∧ exit+2<W ∧ U (exit+1)≠9 ∧
      OneEightLow111ExitPorts P U W L exit ∧ AncestorPhase A V (exit+1) ∧
      (∀ k, j+3≤k → k≤exit →
        OneEightLow111CompleteState A P U V W L k ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+3+1))) ∧
      (∀ k, j+3≤k → k<exit → OneEightLow111NineStep P U W L k)) ∧
          (U (exit+1)=0 → LowerHeadTenReturn P U W (exit+1))) ∧
          ((U (exit+1)=0 ∨ U (exit+1)=1) → HeadTenPositiveFirstExit P U W (exit+1))))) ∧
    (∃ j, ((((((i≤j ∧ j+1<V ∧ j+2<W ∧ U (j+1)≠9 ∧
      (∀ k, i≤k → k≤j →
        NineBoundary P U W L k ∧ AncestorPhase A V k ∧
        FutureBoundary (nextColumns (nextColumns (nextColumns U L) L) L) L k ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=
          carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+1))) ∧
      (∀ k, i<k → k≤j → TripleNine U L k) ∧
      (∀ k, i≤k → k<j → PhaseSwap (P k) (P (k+1))) ∧
      AncestorPhase A V (j+1) ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠3 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠8 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠12 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠17 ∧
      ((P j=1 ∨ P j=10) → U (j+1)=10 ∨ U (j+1)=11) ∧
      ((P j=8 ∨ P j=17) →
      (j+2<W ∧
    (U (j+1)=10 ∨ U (j+1)=11 ∨ U (j+1)=12 ∨ U (j+1)=14) ∧
    ((P (j+1)+8=U (j+1) ∧ carry P (W-(j+1))=0 ∧ carry P (j+2)=0) ∨
     (P (j+1)=U (j+1)+1 ∧ carry P (W-(j+1))=1 ∧ carry P (j+2)=1)) ∧
    carry U (L-(j+2))≤1 ∧
    carry (nextColumns U L) (L-(j+2))≤1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(j+2))≤1 ∧
    ExitRows (U (j+1)) (nextColumns U L (j+1))
      (nextColumns (nextColumns U L) L (j+1))
      (nextColumns (nextColumns (nextColumns U L) L) L (j+1))
      (carry U (L-(j+2))) (carry (nextColumns U L) (L-(j+2)))
      (carry (nextColumns (nextColumns U L) L) (L-(j+2))) ∧
    carry U (j+2)=1 ∧
    carry (nextColumns U L) (j+2)=(nextColumns U L (j+1)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (j+2)=
      (nextColumns (nextColumns U L) L (j+1)+1)/10)) ∧
      ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)=1 ∧
    (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠3 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠8 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠12 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠17 ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L) (j+1)=9 →
      carry (nextColumns (nextColumns (nextColumns U L) L) L) (j+2)=1 ∧
      carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+2))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1)) ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (j+2)=0 ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (j+2)=0 ∧
      ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1))=0 ∧
        nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L (j+1)=9 ∧
        nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1) (j+1)=9 ∧
        carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-(j+2))=1 ∧
        carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) ((L+1)-(j+2))=1) ∨
       (carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1))=1 ∧
        nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L (j+1)=0 ∧
        nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1) (j+1)=
          carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-(j+2)))))) ∧
      ((P j=8 ∨ P j=17) →
        (∃ base, (base=2 ∨ base=3 ∨ base=4 ∨ base=6) ∧
      U (j+1)=base+8 ∧ Matched P W (j+1) base ∧
      (CarryTransfer base (P ((j+1) + 1)) (carry P ((j+1) + 2)) (carry P (W - (j+1)))
      (carry P (W - ((j+1) + 1))) (carry P (W - ((j+1) + 2))) (U ((j+1) + 1)) ∧
    ((∃ nextBase, nextBase ≤ 9 ∧ Matched P W ((j+1) + 1) nextBase ∧ U ((j+1) + 1) = base + nextBase) ∨
     (LowerMismatch P W ((j+1) + 1) ∧ U ((j+1) + 1) + 1 = base) ∨
     (UpperMismatch P W ((j+1) + 1) ∧ U ((j+1) + 1) = base + 10))) ∧
      U ((j+1)+1)≤base+10)))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 →
        ((nextColumns (nextColumns (nextColumns U L) L) L (j+1)=9 ∧
    j+3<W ∧
    FourteenSuccessorRows (U (j+2)) (nextColumns U L (j+2))
      (nextColumns (nextColumns U L) L (j+2))
      (nextColumns (nextColumns (nextColumns U L) L) L (j+2))
      (carry U (L-(j+3))) (carry (nextColumns U L) (L-(j+3)))
      (carry (nextColumns (nextColumns U L) L) (L-(j+3))) ∧
    (∃ base, (base=3 ∨ base=4 ∨ base=5 ∨ base=8) ∧
      Matched P W (j+2) base ∧ U (j+2)=6+base) ∧
    carry U (L-(j+3))≤1 ∧
    carry (nextColumns U L) (L-(j+3))≤1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(j+3))≤1 ∧
    carry U (j+3)=1 ∧
    carry (nextColumns U L) (j+3)=(nextColumns U L (j+2)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (j+3)=
      (nextColumns (nextColumns U L) L (j+2)+1)/10 ∧
    (U (j+2)=14 → ((j+2)+1<W ∧ U ((j+2)+1)=9 ∧
    nextColumns U L ((j+2)+1)=9 ∧
    nextColumns (nextColumns U L) L ((j+2)+1)=9 ∧
    nextColumns (nextColumns (nextColumns U L) L) L ((j+2)+1)=9 ∧
    Matched P W ((j+2)+1) 1 ∧
    carry U ((j+2)+2)=1 ∧ carry (nextColumns U L) ((j+2)+2)=1 ∧
    carry (nextColumns (nextColumns U L) L) ((j+2)+2)=1 ∧
    carry U (L-((j+2)+2))=0 ∧ carry (nextColumns U L) (L-((j+2)+2))=0 ∧
    carry (nextColumns (nextColumns U L) L) (L-((j+2)+2))=0 ∧
    ((j+2)+2<W ∨ W=(j+2)+2) ∧
    (W=(j+2)+2 → P ((j+2)+1)=10)))) ∧
        (carry ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)=1 ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠3 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠8 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠12 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠17 ∧
    (((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)=9 →
      carry ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+2)=1 ∧
      carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+2))=carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1)) ∧
      carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((j+1)+2)=0 ∧
      carry (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1)) ((j+1)+2)=0 ∧
      ((carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1))=0 ∧
        nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L ((j+1)+1)=9 ∧
        nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1) ((j+1)+1)=9 ∧
        carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((L+1)-((j+1)+2))=1 ∧
        carry (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1)) ((L+1)-((j+1)+2))=1) ∨
       (carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1))=1 ∧
        nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L ((j+1)+1)=0 ∧
        nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1) ((j+1)+1)=
          carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((L+1)-((j+1)+2))))))))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 → U (j+2)=14 → j+4<W)) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 → U (j+2)=14 →
      ∃ exit, j+3≤exit ∧ exit+1<V ∧ exit+2<W ∧ U (exit+1)≠9 ∧
      OneEightLow111ExitPorts P U W L exit ∧ AncestorPhase A V (exit+1) ∧
      (∀ k, j+3≤k → k≤exit →
        OneEightLow111CompleteState A P U V W L k ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+3+1))) ∧
      (∀ k, j+3≤k → k<exit → OneEightLow111NineStep P U W L k))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 → U (j+2)=14 →
        ∃ exit, (j+3≤exit ∧ exit+1<V ∧ exit+2<W ∧ U (exit+1)≠9 ∧
      OneEightLow111ExitPorts P U W L exit ∧ AncestorPhase A V (exit+1) ∧
      (∀ k, j+3≤k → k≤exit →
        OneEightLow111CompleteState A P U V W L k ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+3+1))) ∧
      (∀ k, j+3≤k → k<exit → OneEightLow111NineStep P U W L k)) ∧
          (U (exit+1)=0 → LowerHeadTenReturn P U W (exit+1)))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 → U (j+2)=14 →
        ∃ exit, ((j+3≤exit ∧ exit+1<V ∧ exit+2<W ∧ U (exit+1)≠9 ∧
      OneEightLow111ExitPorts P U W L exit ∧ AncestorPhase A V (exit+1) ∧
      (∀ k, j+3≤k → k≤exit →
        OneEightLow111CompleteState A P U V W L k ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+3+1))) ∧
      (∀ k, j+3≤k → k<exit → OneEightLow111NineStep P U W L k)) ∧
          (U (exit+1)=0 → LowerHeadTenReturn P U W (exit+1))) ∧
          ((U (exit+1)=0 ∨ U (exit+1)=1) → HeadTenPositiveFirstExit P U W (exit+1)))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 → U (j+2)=14 →
        ∃ exit, (((j+3≤exit ∧ exit+1<V ∧ exit+2<W ∧ U (exit+1)≠9 ∧
      OneEightLow111ExitPorts P U W L exit ∧ AncestorPhase A V (exit+1) ∧
      (∀ k, j+3≤k → k≤exit →
        OneEightLow111CompleteState A P U V W L k ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+3+1))) ∧
      (∀ k, j+3≤k → k<exit → OneEightLow111NineStep P U W L k)) ∧
          (U (exit+1)=0 → LowerHeadTenReturn P U W (exit+1))) ∧
          ((U (exit+1)=0 ∨ U (exit+1)=1) → HeadTenPositiveFirstExit P U W (exit+1))) ∧
          ((((((U (exit+1)=0 → ZeroExitReflectedRows P U W L (exit+1)) ∧
          (∀ k, exit+1≤k → k<W → TransientReflectedCarryPorts P U W L k)) ∧
          (U (exit+1)=0 → U (exit+2)=9 → ZeroSameAncestorFutureReturn A P U V W L exit)) ∧
          (U (exit+1)=0 → U (exit+2)=9 → SameLowerPositiveMatchedReturn A P U V W L exit)) ∧
          (U (exit+1)=0 → U (exit+2)=9 → SameLowerPositiveFutureFilteredReturn A P U V W L exit)) ∧
          (U (exit+1)=0 → U (exit+2)=9 → SameLowerFourteenUpperReturn A P U V W L exit)))) := by
  have previous := P196.Research.OneEightLow111ZeroPositiveFutureFilter.same_complete_phase_b_zero_positive_future_filter
    A P U V W L i hA hP hU hT hR hQ hB hWV hLW hGrowA hGrowP hAP hPU hP0 hcU hcT hcR hcQ hcB hcC hsmall hPhase hBoundary hFuture
  refine ⟨previous.1,?_⟩
  obtain ⟨j,prior,exits⟩ := previous.2
  refine ⟨j,prior,?_⟩
  intro phaseB firstFourteen secondFourteen
  obtain ⟨exit,data⟩ := exits phaseB firstFourteen secondFourteen
  refine ⟨exit,data.1,data.2,?_⟩
  intro zero nine
  have selected := data.2.2 zero nine
  exact same_positive_fourteen_finite_upper_return
    A P U V W L exit hA hP hU hT hR hQ hB hWV hLW hGrowA hGrowP hAP hPU hP0
    hcU hcT hcR hcQ hcB hcC hsmall selected

#print axioms P196.Research.OneEightLow111FourteenUpperReturn.same_positive_fourteen_upper_entry
#print axioms P196.Research.OneEightLow111FourteenUpperReturn.same_upper_low100_row_step
#print axioms P196.Research.OneEightLow111FourteenUpperReturn.same_upper_low100_finite_matched_return
#print axioms P196.Research.OneEightLow111FourteenUpperReturn.same_positive_fourteen_finite_upper_return
#print axioms P196.Research.OneEightLow111FourteenUpperReturn.same_complete_phase_b_zero_fourteen_upper_return
end P196.Research.OneEightLow111FourteenUpperReturn
