import OneEightLow111SmallSurvivorSuccessor

namespace P196.Research.OneEightLow111FourMiddleSuccessor
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.NineMatchedAncestorPorts
open P196.Research.ActualAncestorPhaseClosure
open P196.Research.OneEightLow111SmallSurvivorSuccessor
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

/- SOURCE_ONLY_UNCOMPILED.
   Original Q4 following U5/U6, with matched bases4/5 on the SAME ancestor.
   Endpoints Q10/18 are excluded; Lower U4, matched U14, and Upper U15
   alternatives remain explicit. The original17-input wrapper is retained. -/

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

private theorem head_ten_next_low_zero
    (P U : Nat → Nat) (W : Nat) (hP : Admissible W P)
    (hGrowP : carry P W=1)
    (hPU : ∀ s, s<W+1 → nextColumns P W s=U s) (hP0 : P 0=10) :
    carry U 1=0 := by
  have pOne : carry P 1=1 := by
    change (P 0+0)/10=1
    simp only [hP0,Nat.reduceAdd,Nat.reduceDiv]
  have emitted := next_column_overflow_outer P W hP.1 hGrowP
  have actual := hPU 0 (by omega)
  rw [actual,pOne,hP0] at emitted
  have uOne : U 0=1 := by omega
  change (U 0+0)/10=0
  simp only [uOne,Nat.reduceAdd,Nat.reduceDiv]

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

private theorem five_six_low011_scalar
    (u t r q a b c : Nat)
    (uChoices : u=5 ∨ u=6) (aBit : a≤1) (bBit : b≤1) (cBit : c≤1)
    (et : t=u%10+(u+a)%10)
    (er : r=(t+1)%10+(t+b)%10)
    (eq : q=(r+1)%10+(r+c)%10) :
    t=2*u+a ∧ r+20=2*t+1+b ∧ q+37=8*u+4*a+2*b+c ∧
    10≤t ∧ t≤13 ∧ 1≤r ∧ r≤8 ∧
    u/10=0 ∧ (t+1)/10=1 ∧ (r+1)/10=0 ∧
    (u+a)/10=0 ∧ (t+b)/10=1 ∧ (r+c)/10=0 := by
  have aa : a=0 ∨ a=1 := by omega
  have bb : b=0 ∨ b=1 := by omega
  have cc : c=0 ∨ c=1 := by omega
  rcases uChoices with rfl | rfl <;>
    rcases aa with rfl | rfl <;> rcases bb with rfl | rfl <;>
    rcases cc with rfl | rfl <;> subst t r q <;> decide

private theorem low010_high000_at_least_two
    (u t r q a b c : Nat)
    (uLower : 2≤u) (aBit : a≤1)
    (uh : (u+a)/10=0) (th : (t+b)/10=0) (rh : (r+c)/10=0)
    (et : t=u%10+(u+a)%10)
    (er : r=(t+1)%10+(t+b)%10)
    (eq : q=r%10+(r+c)%10) :
    (u=2 ∧ t=4 ∧ r=9 ∧ q=18 ∧ a=0 ∧ b=0 ∧ c=0) ∨
    (u=4 ∧ t=9 ∧ r=9 ∧ q=18 ∧ a=1 ∧ b=0 ∧ c=0) := by
  have uSmall : u<10 := by omega
  have uaSmall : u+a<10 := by omega
  have tBalance : t=2*u+a := by
    rw [Nat.mod_eq_of_lt uSmall,Nat.mod_eq_of_lt uaSmall] at et
    omega
  have tSmall : t<10 := by omega
  have tbSmall : t+b<10 := by omega
  have rSmall : r<10 := by omega
  have rcSmall : r+c<10 := by omega
  have qBalance : q=2*r+c := by
    rw [Nat.mod_eq_of_lt rSmall,Nat.mod_eq_of_lt rcSmall] at eq
    omega
  by_cases tNine : t=9
  · have bZero : b=0 := by omega
    have rNine : r=9 := by
      simpa only [tNine,bZero,Nat.reduceAdd,Nat.reduceMod] using er
    right
    omega
  · have tOneSmall : t+1<10 := by omega
    have rBalance : r=2*t+1+b := by
      rw [Nat.mod_eq_of_lt tOneSmall,Nat.mod_eq_of_lt tbSmall] at er
      omega
    left
    omega

private theorem low010_high110_bounded
    (u t r q a b c : Nat)
    (uBound : u≤15) (aBit : a≤1) (bBit : b≤1) (cBit : c≤1)
    (uh : (u+a)/10=1) (th : (t+b)/10=1) (rh : (r+c)/10=0)
    (et : t=u%10+(u+a)%10)
    (er : r=(t+1)%10+(t+b)%10)
    (eq : q=r%10+(r+c)%10) :
    ((u=9 ∨ u=14) ∧ t=9 ∧ r=0 ∧ q=c ∧ a=1 ∧ b=1) ∨
      (u=15 ∧ t=10+a ∧ r=1+2*a+b ∧ q=2+4*a+2*b+c) := by
  have ranges := reflected_eleven_low01_range
    u t r 1 a b c 0 (by omega) aBit bBit cBit uh th rh rfl et er
  have choices : u=9 ∨ u=14 ∨ u=15 := by
    rcases ranges.1 with ⟨nine,_tNine,_rZero⟩ | ⟨lower,_upper⟩ <;> omega
  have aa : a=0 ∨ a=1 := by omega
  have bb : b=0 ∨ b=1 := by omega
  have cc : c=0 ∨ c=1 := by omega
  rcases choices with rfl | rfl | rfl <;>
    rcases aa with rfl | rfl <;> rcases bb with rfl | rfl <;>
    rcases cc with rfl | rfl <;> subst t r q <;> first | omega | decide

def FourMiddleLow011Entry
    (P U : Nat → Nat) (W L i base : Nat) : Prop :=
  let T := nextColumns U L
  let R := nextColumns T L
  i<W ∧ (base=4 ∨ base=5) ∧ Matched P W i base ∧ U i=base+1 ∧
    carry U i=0 ∧ carry T i=1 ∧ carry R i=1

def FourMiddleNextRows (U : Nat → Nat) (L j : Nat) : Prop :=
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let a := carry U (L-(j+1))
  let b := carry T (L-(j+1))
  let c := carry R (L-(j+1))
  carry U j=0 ∧ carry T j=1 ∧ carry R j=0 ∧
    a≤1 ∧ b≤1 ∧ c≤1 ∧
    T j=U j%10+(U j+a)%10 ∧
    R j=(T j+1)%10+(T j+b)%10 ∧
    Q j=R j%10+(R j+c)%10 ∧
    carry U (L-j)=(U j+a)/10 ∧
    carry T (L-j)=(T j+b)/10 ∧
    carry R (L-j)=(R j+c)/10

def FourMiddleNextPhase
    (P U : Nat → Nat) (W j base : Nat) : Prop :=
  (∃ nextBase,nextBase≤9 ∧ Matched P W j nextBase ∧ U j=base+nextBase) ∨
  (LowerMismatch P W j ∧ U j+1=base) ∨
  (UpperMismatch P W j ∧ U j=base+10)

def FourMiddleMinimum
    (P U : Nat → Nat) (W L i base : Nat) : Prop :=
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let j := i+1
  j+1<W ∧
    carry U (L-j)=0 ∧ carry T (L-j)=0 ∧ carry R (L-j)=0 ∧
    U j=4 ∧ T j=9 ∧ R j=9 ∧ Q j=18 ∧
    carry U j=0 ∧ carry T j=1 ∧ carry R j=0 ∧
    carry U (L-(j+1))=1 ∧ carry T (L-(j+1))=0 ∧
    carry R (L-(j+1))=0 ∧
    carry U (j+1)=0 ∧ carry T (j+1)=1 ∧ carry R (j+1)=0 ∧
    ((base=4 ∧ Matched P W j 0) ∨
      (base=5 ∧ LowerMismatch P W j))

def FourMiddleMaximum
    (P U : Nat → Nat) (W L i base : Nat) : Prop :=
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let j := i+1
  let a := carry U (L-(j+1))
  let b := carry T (L-(j+1))
  let c := carry R (L-(j+1))
  j+1<W ∧
    carry U (L-j)=1 ∧ carry T (L-j)=1 ∧ carry R (L-j)=0 ∧
    carry U j=0 ∧ carry T j=1 ∧ carry R j=0 ∧
    carry U (j+1)=U j/10 ∧ carry T (j+1)=1 ∧ carry R (j+1)=0 ∧
    ((T j=9 ∧ R j=0 ∧ Q j=c ∧ (Q j=0 ∨ Q j=1) ∧ a=1 ∧ b=1 ∧
      ((∃ nextBase,nextBase≤9 ∧ base+nextBase=9 ∧
          Matched P W j nextBase ∧ U j=9) ∨
        (base=4 ∧ UpperMismatch P W j ∧ U j=14) ∨
        (base=5 ∧ Matched P W j 9 ∧ U j=14))) ∨
      (base=5 ∧ UpperMismatch P W j ∧ U j=15 ∧
        T j=10+a ∧ R j=1+2*a+b ∧ Q j=2+4*a+2*b+c))

def FourMiddleSupport
    (P U : Nat → Nat) (W L i base : Nat) : Prop :=
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let j := i+1
  let a := carry U (L-j)
  let b := carry T (L-j)
  let c := carry R (L-j)
  FourMiddleLow011Entry P U W L i base ∧ j<W ∧
    a≤1 ∧ b≤1 ∧ c≤1 ∧
    T i=2*U i+a ∧ R i+20=2*T i+1+b ∧
    Q i+29=8*base+4*a+2*b+c ∧
    carry U (L-i)=0 ∧ carry T (L-i)=1 ∧ carry R (L-i)=0 ∧
    3≤U j ∧ U j≤15 ∧ FourMiddleNextRows U L j ∧
    FourMiddleNextPhase P U W j base ∧
    (base=4 → 3≤Q i ∧ Q i≤9) ∧
    (base=5 → 11≤Q i ∧ Q i≤17) ∧
    (Q i+29=8*base → FourMiddleMinimum P U W L i base) ∧
    (Q i+23=8*base → FourMiddleMaximum P U W L i base)

/- Proof-local arithmetic isolation for the measured support declaration.
   All existing statements remain unchanged; native verification is pending. -/
private theorem four_middle_entry_arithmetic
    (base u p d : Nat)
    (choices : base=4 ∨ base=5) (value : u=base+1)
    (_bit : d≤1) (matchedValue : p=base+9*d) :
    (u=5 ∨ u=6) ∧ base≤9 ∧ p≠10 := by
  omega

private theorem four_middle_balance_arithmetic
    (base u q a b c : Nat)
    (value : u=base+1) (balance : q+37=8*u+4*a+2*b+c) :
    q+29=8*base+4*a+2*b+c := by
  omega

private theorem four_middle_phase_bounds
    (base u : Nat) (choices : base=4 ∨ base=5)
    (phase : (∃ nextBase,nextBase≤9 ∧ u=base+nextBase) ∨
      u+1=base ∨ u=base+10) :
    3≤u ∧ u≤15 := by
  rcases phase with ⟨nextBase,nextBound,value⟩ | value | value <;> omega

private theorem four_middle_current_q_arithmetic
    (base q a b c : Nat)
    (aBit : a≤1) (bBit : b≤1) (cBit : c≤1)
    (balance : q+29=8*base+4*a+2*b+c)
    (notAllOne : ¬(a=1 ∧ b=1 ∧ c=1)) :
    (base=4 → 3≤q ∧ q≤9) ∧
    (base=5 → 11≤q ∧ q≤17) ∧
    (q+29=8*base → a=0 ∧ b=0 ∧ c=0) ∧
    (q+23=8*base → a=1 ∧ b=1 ∧ c=0) := by
  omega

private theorem four_middle_terminal_cut
    (W L j : Nat) (width : L=W+1)
    (inside : j<W) (noRoom : ¬j+1<W) :
    L-(j+1)=1 := by
  omega

private theorem four_middle_matched_selection
    (base u nextBase : Nat)
    (choices : base=4 ∨ base=5) (bound : nextBase≤9)
    (value : u=base+nextBase) :
    (u=4 → base=4 ∧ nextBase=0) ∧
    (u=9 → base+nextBase=9) ∧
    (u=14 → base=5 ∧ nextBase=9) ∧ u≠15 := by
  omega

private theorem four_middle_lower_selection
    (base u : Nat)
    (choices : base=4 ∨ base=5) (value : u+1=base) :
    (u=4 → base=5) ∧ ¬(u=9 ∨ u=14) ∧ u≠15 := by
  omega

private theorem four_middle_upper_selection
    (base u : Nat)
    (_choices : base=4 ∨ base=5) (value : u=base+10) :
    u≠4 ∧ ((u=9 ∨ u=14) → base=4 ∧ u=14) ∧
      (u=15 → base=5) := by
  omega

private theorem four_middle_bit_choices (bit : Nat) (bound : bit≤1) :
    bit=0 ∨ bit=1 := by
  omega

private theorem four_middle_fifteen_quotients
    (t r a b : Nat) (aBit : a≤1) (bBit : b≤1)
    (tValue : t=10+a) (rValue : r=1+2*a+b) :
    (t+1)/10=1 ∧ r/10=0 := by
  omega

theorem same_four_middle_low011_support
    (P U : Nat → Nat) (W L i base : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ s,s<W+1 → nextColumns P W s=U s) (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (state : FourMiddleLow011Entry P U W L i base) :
    FourMiddleSupport P U W L i base := by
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
  obtain ⟨inside,baseChoices,matched,uCurrent,ul,tl,rl⟩ := state
  change carry T i=1 at tl
  change carry R i=1 at rl
  have iL : i<L := by
    rw [hLW]
    exact Nat.lt_trans inside (Nat.lt_succ_self W)
  have pBit := row_bit P W (W-i) hP (Nat.sub_le _ _)
  have pValue := matched.1
  obtain ⟨uChoices,baseBound,notHead⟩ :=
    four_middle_entry_arithmetic base (U i) (P i) (carry P (W-i))
      baseChoices uCurrent pBit pValue
  have aBit : a≤1 := row_bit U L (L-j) hU (Nat.sub_le _ _)
  have bBit : b≤1 := row_bit T L (L-j) hT (Nat.sub_le _ _)
  have cBit : c≤1 := row_bit R L (L-j) hR (Nat.sub_le _ _)
  have currentT : T i=U i%10+(U i+a)%10 := by
    have step := row_ng U L i hU iL hcU
    change T i=(U i+carry U i)%10+(U i+a)%10 at step
    simpa only [ul,Nat.add_zero] using step
  have currentR : R i=(T i+1)%10+(T i+b)%10 := by
    have step := row_ng T L i hT iL hcT
    change R i=(T i+carry T i)%10+(T i+b)%10 at step
    simpa only [tl] using step
  have currentQ : Q i=(R i+1)%10+(R i+c)%10 := by
    have step := row_ng R L i hR iL hcR
    change Q i=(R i+carry R i)%10+(R i+c)%10 at step
    simpa only [rl] using step
  obtain ⟨tBalance,rBalance,qBalance,_tLower,_tUpper,_rLower,_rUpper,
    uDiv,tDiv,rDiv,uHighDiv,tHighDiv,rHighDiv⟩ :=
    five_six_low011_scalar (U i) (T i) (R i) (Q i) a b c
      uChoices aBit bBit cBit currentT currentR currentQ
  have currentBalance : Q i+29=8*base+4*a+2*b+c :=
    four_middle_balance_arithmetic base (U i) (Q i) a b c uCurrent qBalance
  have incomingU : carry U (L-i)=0 := by
    have step := row_high U L i hU iL
    change carry U (L-i)=(U i+a)/10 at step
    exact step.trans uHighDiv
  have incomingT : carry T (L-i)=1 := by
    have step := row_high T L i hT iL
    change carry T (L-i)=(T i+b)/10 at step
    exact step.trans tHighDiv
  have incomingR : carry R (L-i)=0 := by
    have step := row_high R L i hR iL
    change carry R (L-i)=(R i+c)/10 at step
    exact step.trans rHighDiv
  have room : j<W := room_after_nonhead P W i hP inside hP0 notHead
  have jL : j<L := by
    rw [hLW]
    exact Nat.lt_trans room (Nat.lt_succ_self W)
  have nextLowU : carry U j=0 := by
    have step := row_low U i
    change carry U j=(U i+carry U i)/10 at step
    simpa only [ul,Nat.add_zero,uDiv] using step
  have nextLowT : carry T j=1 := by
    have step := row_low T i
    change carry T j=(T i+carry T i)/10 at step
    simpa only [tl,tDiv] using step
  have nextLowR : carry R j=0 := by
    have step := row_low R i
    change carry R j=(R i+carry R i)/10 at step
    simpa only [rl,rDiv] using step
  have phase := (same_matched_ancestor_phase_step P U W i base
    hP room hGrowP hPU baseBound matched).2
  change ((∃ nextBase,nextBase≤9 ∧ Matched P W j nextBase ∧ U j=base+nextBase) ∨
    (LowerMismatch P W j ∧ U j+1=base) ∨
    (UpperMismatch P W j ∧ U j=base+10)) at phase
  have nextBounds : 3≤U j ∧ U j≤15 :=
    four_middle_phase_bounds base (U j) baseChoices (by
      rcases phase with ⟨nextBase,nextBound,_nextMatch,value⟩ |
        ⟨_nextLower,value⟩ | ⟨_nextUpper,value⟩
      · exact Or.inl ⟨nextBase,nextBound,value⟩
      · exact Or.inr (Or.inl value)
      · exact Or.inr (Or.inr value))
  let na := carry U (L-(j+1))
  let nb := carry T (L-(j+1))
  let nc := carry R (L-(j+1))
  have naBit : na≤1 := row_bit U L (L-(j+1)) hU (Nat.sub_le _ _)
  have nbBit : nb≤1 := row_bit T L (L-(j+1)) hT (Nat.sub_le _ _)
  have ncBit : nc≤1 := row_bit R L (L-(j+1)) hR (Nat.sub_le _ _)
  have highU : (U j+na)/10=a := by
    have step := row_high U L j hU jL
    change a=(U j+na)/10 at step
    exact step.symm
  have highT : (T j+nb)/10=b := by
    have step := row_high T L j hT jL
    change b=(T j+nb)/10 at step
    exact step.symm
  have highR : (R j+nc)/10=c := by
    have step := row_high R L j hR jL
    change c=(R j+nc)/10 at step
    exact step.symm
  have nextT : T j=U j%10+(U j+na)%10 := by
    have step := row_ng U L j hU jL hcU
    change T j=(U j+carry U j)%10+(U j+na)%10 at step
    simpa only [nextLowU,Nat.add_zero] using step
  have nextR : R j=(T j+1)%10+(T j+nb)%10 := by
    have step := row_ng T L j hT jL hcT
    change R j=(T j+carry T j)%10+(T j+nb)%10 at step
    simpa only [nextLowT] using step
  have nextQ : Q j=R j%10+(R j+nc)%10 := by
    have step := row_ng R L j hR jL hcR
    change Q j=(R j+carry R j)%10+(R j+nc)%10 at step
    simpa only [nextLowR,Nat.add_zero] using step
  have rows : FourMiddleNextRows U L j :=
    ⟨nextLowU,nextLowT,nextLowR,naBit,nbBit,ncBit,
      nextT,nextR,nextQ,highU.symm,highT.symm,highR.symm⟩
  have notAllOne : ¬(a=1 ∧ b=1 ∧ c=1) := by
    rintro ⟨aOne,bOne,cOne⟩
    have hu : (U j+na)/10=1 := highU.trans aOne
    have ht : (T j+nb)/10=1 := highT.trans bOne
    have hr : (R j+nc)/10=1 := highR.trans cOne
    have range := reflected_eleven_low01_range
      (U j) (T j) (R j) 2 na nb nc 1
      (Nat.le_trans nextBounds.2 (by decide)) naBit nbBit ncBit hu ht hr rfl nextT nextR
    have lower := range.2 rfl
    exact (by decide : ¬(17≤15)) (Nat.le_trans lower nextBounds.2)
  have qArithmetic :=
    four_middle_current_q_arithmetic base (Q i) a b c
      aBit bBit cBit currentBalance notAllOne
  have baseFourRange : base=4 → 3≤Q i ∧ Q i≤9 := qArithmetic.1
  have baseFiveRange : base=5 → 11≤Q i ∧ Q i≤17 := qArithmetic.2.1
  have roomAfterOne : na=1 → j+1<W := by
    intro one
    by_cases roomAfter : j+1<W
    · exact roomAfter
    · have cut : L-(j+1)=1 :=
        four_middle_terminal_cut W L j hLW room roomAfter
      have headLow := head_ten_next_low_zero P U W hP hGrowP hPU hP0
      have zero : na=0 := by simpa only [na,cut] using headLow
      exact False.elim ((by decide : (1:Nat)≠0) (one.symm.trans zero))
  have minimum : Q i+29=8*base → FourMiddleMinimum P U W L i base := by
    intro selected
    have zeros : a=0 ∧ b=0 ∧ c=0 := qArithmetic.2.2.1 selected
    have hu : (U j+na)/10=0 := highU.trans zeros.1
    have ht : (T j+nb)/10=0 := highT.trans zeros.2.1
    have hr : (R j+nc)/10=0 := highR.trans zeros.2.2
    have alternatives := low010_high000_at_least_two
      (U j) (T j) (R j) (Q j) na nb nc
      (Nat.le_trans (by decide : 2≤3) nextBounds.1) naBit
      hu ht hr nextT nextR nextQ
    have fourRow : U j=4 ∧ T j=9 ∧ R j=9 ∧ Q j=18 ∧
        na=1 ∧ nb=0 ∧ nc=0 := by
      rcases alternatives with small | four
      · obtain ⟨uTwo,_rest⟩ := small
        exact False.elim
          ((by decide : ¬(3≤2)) (by simpa only [uTwo] using nextBounds.1))
      · exact four
    obtain ⟨uFour,tNine,rNine,qEighteen,naOne,nbZero,ncZero⟩ := fourRow
    have endpoint : (base=4 ∧ Matched P W j 0) ∨
        (base=5 ∧ LowerMismatch P W j) := by
      rcases phase with ⟨nextBase,bound,nextMatched,value⟩ |
        ⟨lower,value⟩ | ⟨_upper,value⟩
      · have chosen :=
          (four_middle_matched_selection base (U j) nextBase
            baseChoices bound value).1 uFour
        exact Or.inl ⟨chosen.1,by simpa only [chosen.2] using nextMatched⟩
      · exact Or.inr ⟨
          (four_middle_lower_selection base (U j) baseChoices value).1 uFour,lower⟩
      · exact False.elim
          ((four_middle_upper_selection base (U j) baseChoices value).1 uFour)
    have followingULow : carry U (j+1)=0 := by
      simpa only [uFour,nextLowU,Nat.reduceAdd,Nat.reduceDiv] using row_low U j
    have followingTLow : carry T (j+1)=1 := by
      simpa only [tNine,nextLowT,Nat.reduceAdd,Nat.reduceDiv] using row_low T j
    have followingRLow : carry R (j+1)=0 := by
      simpa only [rNine,nextLowR,Nat.reduceAdd,Nat.reduceDiv] using row_low R j
    exact ⟨roomAfterOne naOne,zeros.1,zeros.2.1,zeros.2.2,
      uFour,tNine,rNine,qEighteen,nextLowU,nextLowT,nextLowR,
      naOne,nbZero,ncZero,followingULow,followingTLow,followingRLow,endpoint⟩
  have maximum : Q i+23=8*base → FourMiddleMaximum P U W L i base := by
    intro selected
    have pattern : a=1 ∧ b=1 ∧ c=0 := qArithmetic.2.2.2 selected
    have hu : (U j+na)/10=1 := highU.trans pattern.1
    have ht : (T j+nb)/10=1 := highT.trans pattern.2.1
    have hr : (R j+nc)/10=0 := highR.trans pattern.2.2
    have alternatives := low010_high110_bounded
      (U j) (T j) (R j) (Q j) na nb nc nextBounds.2
      naBit nbBit ncBit hu ht hr nextT nextR nextQ
    have followingULow : carry U (j+1)=U j/10 := by
      simpa only [nextLowU,Nat.add_zero] using row_low U j
    rcases alternatives with regular | fifteen
    · obtain ⟨uAlternatives,tNine,rZero,qActual,naOne,nbOne⟩ := regular
      have qChoices : Q j=0 ∨ Q j=1 := by
        rw [qActual]
        exact four_middle_bit_choices nc ncBit
      have endpoint :
          (∃ nextBase,nextBase≤9 ∧ base+nextBase=9 ∧
            Matched P W j nextBase ∧ U j=9) ∨
          (base=4 ∧ UpperMismatch P W j ∧ U j=14) ∨
          (base=5 ∧ Matched P W j 9 ∧ U j=14) := by
        rcases phase with ⟨nextBase,nextBound,nextMatched,value⟩ |
          ⟨_lower,value⟩ | ⟨upper,value⟩
        · have chosen :=
            four_middle_matched_selection base (U j) nextBase
              baseChoices nextBound value
          rcases uAlternatives with nine | fourteen
          · exact Or.inl ⟨nextBase,nextBound,chosen.2.1 nine,nextMatched,nine⟩
          · have selected := chosen.2.2.1 fourteen
            exact Or.inr (Or.inr ⟨selected.1,
              by simpa only [selected.2] using nextMatched,fourteen⟩)
        · exact False.elim
            ((four_middle_lower_selection base (U j) baseChoices value).2.1 uAlternatives)
        · have chosen :=
            (four_middle_upper_selection base (U j) baseChoices value).2.1 uAlternatives
          exact Or.inr (Or.inl ⟨chosen.1,upper,chosen.2⟩)
      have followingTLow : carry T (j+1)=1 := by
        simpa only [tNine,nextLowT,Nat.reduceAdd,Nat.reduceDiv] using row_low T j
      have followingRLow : carry R (j+1)=0 := by
        simpa only [rZero,nextLowR,Nat.reduceAdd,Nat.reduceDiv] using row_low R j
      exact ⟨roomAfterOne naOne,pattern.1,pattern.2.1,pattern.2.2,
        nextLowU,nextLowT,nextLowR,followingULow,followingTLow,followingRLow,
        Or.inl ⟨tNine,rZero,qActual,qChoices,naOne,nbOne,endpoint⟩⟩
    · obtain ⟨uFifteen,tBalance15,rBalance15,qBalance15⟩ := fifteen
      have endpoint : base=5 ∧ UpperMismatch P W j := by
        rcases phase with ⟨nextBase,nextBound,_nextMatched,value⟩ |
          ⟨_lower,value⟩ | ⟨upper,value⟩
        · exact False.elim
            ((four_middle_matched_selection base (U j) nextBase
              baseChoices nextBound value).2.2.2 uFifteen)
        · exact False.elim
            ((four_middle_lower_selection base (U j) baseChoices value).2.2 uFifteen)
        · exact ⟨
            (four_middle_upper_selection base (U j) baseChoices value).2.2 uFifteen,upper⟩
      have pjNine : P j=9 := endpoint.2.1
      have pjNotHead : P j≠10 := by
        intro head
        exact (by decide : (9:Nat)≠10) (pjNine.symm.trans head)
      have roomAfter : j+1<W :=
        room_after_nonhead P W j hP room hP0 pjNotHead
      obtain ⟨tDiv15,rDiv15⟩ :=
        four_middle_fifteen_quotients (T j) (R j) na nb
          naBit nbBit tBalance15 rBalance15
      have followingTLow : carry T (j+1)=1 := by
        simpa only [nextLowT,tDiv15] using row_low T j
      have followingRLow : carry R (j+1)=0 := by
        simpa only [nextLowR,Nat.add_zero,rDiv15] using row_low R j
      exact ⟨roomAfter,pattern.1,pattern.2.1,pattern.2.2,
        nextLowU,nextLowT,nextLowR,followingULow,followingTLow,followingRLow,
        Or.inr ⟨endpoint.1,endpoint.2,uFifteen,tBalance15,rBalance15,qBalance15⟩⟩
  exact ⟨originalState,room,aBit,bBit,cBit,tBalance,rBalance,currentBalance,
    incomingU,incomingT,incomingR,nextBounds.1,nextBounds.2,rows,phase,
    baseFourRange,baseFiveRange,minimum,maximum⟩

private theorem four_middle_wrapper_selection
    (base returnedBase u : Nat) (baseOne : base=1)
    (emission : u=base+returnedBase) (middle : u=5 ∨ u=6) :
    (returnedBase=4 ∨ returnedBase=5) ∧ u=returnedBase+1 := by
  omega

theorem same_small_low110_four_middle_reduction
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
        (U (i+1)=5 ∨ U (i+1)=6) →
        ∃ returnedBase,(returnedBase=4 ∨ returnedBase=5) ∧
          FourMiddleSupport P U W L (i+1) returnedBase) := by
  have previous := same_small_low110_surviving_next_support
    P U W L i hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR state
  refine ⟨previous,?_⟩
  intro qFour middleValue
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let j := i+1
  change Q i=4 at qFour
  change U j=5 ∨ U j=6 at middleValue
  have retained := previous
  obtain ⟨base,data,room,rows,_q3,q4,_q5,_q8,_q12,_q13,_q14⟩ := retained
  obtain ⟨_inside,_bases,_matched,_uCurrent,_ul,_tl,_rl,survivors⟩ := data
  change SmallLow110Survivor base (Q i) at survivors
  have baseOne : base=1 := by
    dsimp only [SmallLow110Survivor] at survivors
    omega
  obtain ⟨returnedBase,_lower,_upper,nextMatched,emission⟩ := q4 qFour
  change U j=base+returnedBase at emission
  obtain ⟨selectedBase,selectedValue⟩ :=
    four_middle_wrapper_selection base returnedBase (U j) baseOne emission middleValue
  obtain ⟨nextLowU,nextLowT,nextLowR,_otherRows⟩ := rows
  have inlet : FourMiddleLow011Entry P U W L j returnedBase :=
    ⟨room,selectedBase,nextMatched,selectedValue,nextLowU,nextLowT,nextLowR⟩
  exact ⟨returnedBase,selectedBase,
    same_four_middle_low011_support P U W L j returnedBase
      hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR inlet⟩

#check same_four_middle_low011_support
#print axioms same_four_middle_low011_support
#check same_small_low110_four_middle_reduction
#print axioms same_small_low110_four_middle_reduction

end P196.Research.OneEightLow111FourMiddleSuccessor
