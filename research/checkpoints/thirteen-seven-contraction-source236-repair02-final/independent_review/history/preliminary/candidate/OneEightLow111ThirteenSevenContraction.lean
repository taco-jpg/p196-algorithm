import OneEightLow111SmallSurvivorSuccessor

namespace P196.Research.OneEightLow111ThirteenSevenContraction
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.NineMatchedAncestorPorts
open P196.Research.ActualAncestorPhaseClosure
open P196.Research.OneEightLow111SmallSurvivorSuccessor
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

/- SOURCE_ONLY_UNCOMPILED.
   The original Q13 / following-U7 branch has reflected-R incoming one.
   It is distinct from the accepted reflected-R-zero U7 theorem.
   This module retains the SAME matched-five row, contracts its Q value to
   at most five, and classifies its SAME immediate successor with actual bits.
   No future, additional caller width, A-ancestor, canonical reset, finite
   global return, or global196 conclusion is assumed or asserted.
   Six private row/scalar/room helpers are exact retained reuse, with
   zero new mathematical credit. -/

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

private theorem bit_cases (n : Nat) (bound : n≤1) : n=0 ∨ n=1 := by
  omega

private theorem four_to_fifteen_cases (u : Nat) (lower : 4≤u) (upper : u≤15) :
    u=4 ∨ u=5 ∨ u=6 ∨ u=7 ∨ u=8 ∨ u=9 ∨
    u=10 ∨ u=11 ∨ u=12 ∨ u=13 ∨ u=14 ∨ u=15 := by
  omega

private theorem within_extended_width (W L i : Nat)
    (width : L=W+1) (inside : i<W) : i<L := by
  omega

private theorem matched_five_not_head (p bit : Nat)
    (bound : bit≤1) (value : p=5+9*bit) : p≠10 := by
  rcases bit_cases bit bound with rfl | rfl <;> omega

private theorem normal_five_bounds (u base : Nat)
    (bound : base≤9) (emission : u=5+base) : 4≤u ∧ u≤15 := by
  omega

private theorem lower_five_value (u : Nat) (emission : u+1=5) : u=4 := by
  omega

private theorem seven_low011_high_r_one_scalar
    (t r q a b c : Nat) (aBit : a≤1) (bBit : b≤1) (cBit : c≤1)
    (et : t=7%10+(7+a)%10)
    (er : r=(t+1)%10+(t+b)%10)
    (eq : q=(r+1)%10+(r+c)%10)
    (highR : (r+c)/10=1) :
    t=14+a ∧ r=9+2*a+b ∧ q+1=4*a+2*b+c ∧
    (7+a)/10=0 ∧ (t+b)/10=1 ∧
    (t+1)/10=1 ∧ (r+1)/10=1 := by
  have aa := bit_cases a aBit
  have bb := bit_cases b bBit
  have cc := bit_cases c cBit
  rcases aa with rfl | rfl <;>
    rcases bb with rfl | rfl <;> rcases cc with rfl | rfl <;>
    subst t r q <;>
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,Nat.reduceMul] at highR ⊢ <;>
    first | omega | decide

private theorem q_to_five_cases (q : Nat) (bound : q≤5) :
    q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by
  omega

private theorem five_seven_low011_ranges
    (u t r q a b c d e f : Nat)
    (lower : 4≤u) (upper : u≤15)
    (dBit : d≤1) (eBit : e≤1) (fBit : f≤1)
    (ha : a=(u+d)/10) (hb : b=(t+e)/10) (hc : c=(r+f)/10)
    (qEq : q+1=4*a+2*b+c)
    (et : t=u%10+(u+d)%10)
    (er : r=(t+1)%10+(t+e)%10) :
    q≤5 ∧
    (q=0 → u=4) ∧
    (q=1 → 4≤u ∧ u≤7) ∧
    (q=2 → 7≤u ∧ u≤9) ∧
    (q=3 → u=9 ∨ u=10 ∨ u=11 ∨ u=12 ∨ u=14) ∧
    (q=4 → u=9 ∨ u=12 ∨ u=13 ∨ u=14) ∧
    (q=5 → u=9 ∨ u=14 ∨ u=15) := by
  have uu := four_to_fifteen_cases u lower upper
  have dd := bit_cases d dBit
  have ee := bit_cases e eBit
  have ff := bit_cases f fBit
  rcases uu with rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases dd with rfl | rfl <;> rcases ee with rfl | rfl <;>
    rcases ff with rfl | rfl <;> subst t r a b c <;>
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,Nat.reduceMul] at qEq ⊢ <;>
    (have qq := q_to_five_cases q (by omega)
     rcases qq with rfl | rfl | rfl | rfl | rfl | rfl <;>
       simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,
         Nat.reduceMul,Nat.reduceEq] at qEq ⊢ <;>
       first | omega | decide)

def FiveSevenMatchedNextCase (q base : Nat) : Prop :=
  (q=1 ∧ base≤2) ∨
  (q=2 ∧ 2≤base ∧ base≤4) ∨
  (q=3 ∧ (base=4 ∨ base=5 ∨ base=6 ∨ base=7 ∨ base=9)) ∨
  (q=4 ∧ (base=4 ∨ base=7 ∨ base=8 ∨ base=9)) ∨
  (q=5 ∧ (base=4 ∨ base=9))

private theorem five_seven_matched_case
    (u q base : Nat) (bound : base≤9) (emission : u=5+base)
    (qUpper : q≤5)
    (r0 : q=0 → u=4)
    (r1 : q=1 → 4≤u ∧ u≤7)
    (r2 : q=2 → 7≤u ∧ u≤9)
    (r3 : q=3 → u=9 ∨ u=10 ∨ u=11 ∨ u=12 ∨ u=14)
    (r4 : q=4 → u=9 ∨ u=12 ∨ u=13 ∨ u=14)
    (r5 : q=5 → u=9 ∨ u=14 ∨ u=15) :
    FiveSevenMatchedNextCase q base := by
  have qs : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases qs with q0 | q1 | q2 | q3 | q4 | q5
  · have range := r0 q0
    omega
  · have range := r1 q1
    exact Or.inl ⟨q1,by omega⟩
  · have range := r2 q2
    exact Or.inr (Or.inl ⟨q2,by omega⟩)
  · have range := r3 q3
    exact Or.inr (Or.inr (Or.inl ⟨q3,by omega⟩))
  · have range := r4 q4
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨q4,by omega⟩)))
  · have range := r5 q5
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨q5,by omega⟩)))

private theorem five_seven_endpoint_cases
    (u q : Nat) (qUpper : q≤5)
    (r0 : q=0 → u=4)
    (r1 : q=1 → 4≤u ∧ u≤7)
    (r2 : q=2 → 7≤u ∧ u≤9)
    (r3 : q=3 → u=9 ∨ u=10 ∨ u=11 ∨ u=12 ∨ u=14)
    (r4 : q=4 → u=9 ∨ u=12 ∨ u=13 ∨ u=14)
    (r5 : q=5 → u=9 ∨ u=14 ∨ u=15) :
    (u=4 → q=0 ∨ q=1) ∧ (u=15 → q=5) := by
  have qs : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases qs with q0 | q1 | q2 | q3 | q4 | q5
  · have range := r0 q0
    omega
  · have range := r1 q1
    omega
  · have range := r2 q2
    omega
  · have range := r3 q3
    omega
  · have range := r4 q4
    omega
  · have range := r5 q5
    omega

private theorem survivor_thirteen_base (base : Nat)
    (survivor : SmallLow110Survivor base 13) : base=2 := by
  dsimp only [SmallLow110Survivor] at survivor
  omega

private theorem thirteen_original_reflected_r_one (a b c : Nat)
    (_aBit : a≤1) (_bBit : b≤1) (cBit : c≤1)
    (balance : (13:Nat)+54=8*8+4*a+2*b+c) : c=1 := by
  omega

def FiveSevenHighR1Entry
    (P U : Nat → Nat) (W L i : Nat) : Prop :=
  let T := nextColumns U L
  let R := nextColumns T L
  i<W ∧ Matched P W i 5 ∧ U i=7 ∧
    carry U i=0 ∧ carry T i=1 ∧ carry R i=1 ∧ carry R (L-i)=1

def FiveSevenNextPhase
    (P U : Nat → Nat) (W L i : Nat) : Prop :=
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let j := i+1
  (∃ nextBase,nextBase≤9 ∧ Matched P W j nextBase ∧
    U j=5+nextBase ∧ FiveSevenMatchedNextCase (Q i) nextBase) ∨
  ((Q i=0 ∨ Q i=1) ∧ LowerMismatch P W j ∧ U j=4) ∨
  (Q i=5 ∧ UpperMismatch P W j ∧ U j=15)

def FiveSevenContractionSupport
    (P U : Nat → Nat) (W L i : Nat) : Prop :=
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let j := i+1
  let a := carry U (L-j)
  let b := carry T (L-j)
  let c := carry R (L-j)
  FiveSevenHighR1Entry P U W L i ∧ j<W ∧
    SmallLow011SelectedRows U L i ∧
    carry U (L-i)=0 ∧ carry T (L-i)=1 ∧ carry R (L-i)=1 ∧
    T i=14+a ∧ R i=9+2*a+b ∧ Q i+1=4*a+2*b+c ∧
    Q i≤5 ∧ SmallLow011SelectedRows U L j ∧
    4≤U j ∧ U j≤15 ∧ FiveSevenNextPhase P U W L i

theorem same_matched_five_seven_high_r_one_contraction
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ s,s<W+1 → nextColumns P W s=U s) (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (state : FiveSevenHighR1Entry P U W L i) :
    FiveSevenContractionSupport P U W L i := by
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
  obtain ⟨inside,matched,uSeven,ul,tl,rl,rIncoming⟩ := state
  change carry T i=1 at tl
  change carry R i=1 at rl
  change carry R (L-i)=1 at rIncoming
  have iL : i<L := within_extended_width W L i hLW inside
  have pBit := row_bit P W (W-i) hP (Nat.sub_le _ _)
  have notHead : P i≠10 := matched_five_not_head
    (P i) (carry P (W-i)) pBit matched.1
  have room : j<W := room_after_nonhead P W i hP inside hP0 notHead
  have jL : j<L := within_extended_width W L j hLW room
  have phase := (same_matched_ancestor_phase_step P U W i 5
    hP room hGrowP hPU (by decide) matched).2
  change ((∃ nextBase,nextBase≤9 ∧ Matched P W j nextBase ∧ U j=5+nextBase) ∨
    (LowerMismatch P W j ∧ U j+1=5) ∨
    (UpperMismatch P W j ∧ U j=15)) at phase
  have nextBounds : 4≤U j ∧ U j≤15 := by
    rcases phase with ⟨nextBase,bound,_matched,emission⟩ |
      ⟨_lower,emission⟩ | ⟨_upper,emission⟩
    · exact normal_five_bounds (U j) nextBase bound emission
    · have four := lower_five_value (U j) emission
      simpa only [four] using (show (4:Nat)≤4 ∧ (4:Nat)≤15 by decide)
    · simpa only [emission] using (show (4:Nat)≤15 ∧ (15:Nat)≤15 by decide)
  have aBit : a≤1 := row_bit U L (L-j) hU (Nat.sub_le _ _)
  have bBit : b≤1 := row_bit T L (L-j) hT (Nat.sub_le _ _)
  have cBit : c≤1 := row_bit R L (L-j) hR (Nat.sub_le _ _)
  have currentT : T i=7%10+(7+a)%10 := by
    have step := row_ng U L i hU iL hcU
    change T i=(U i+carry U i)%10+(U i+a)%10 at step
    simpa only [uSeven,ul,Nat.add_zero] using step
  have currentR : R i=(T i+1)%10+(T i+b)%10 := by
    have step := row_ng T L i hT iL hcT
    change R i=(T i+carry T i)%10+(T i+b)%10 at step
    simpa only [tl] using step
  have currentQ : Q i=(R i+1)%10+(R i+c)%10 := by
    have step := row_ng R L i hR iL hcR
    change Q i=(R i+carry R i)%10+(R i+c)%10 at step
    simpa only [rl] using step
  have currentHighU : carry U (L-i)=(U i+a)/10 :=
    row_high U L i hU iL
  have currentHighT : carry T (L-i)=(T i+b)/10 :=
    row_high T L i hT iL
  have currentHighR : carry R (L-i)=(R i+c)/10 :=
    row_high R L i hR iL
  have rHighDiv : (R i+c)/10=1 := currentHighR.symm.trans rIncoming
  obtain ⟨tValue,rValue,qBalance,uHighDiv,tHighDiv,tLowDiv,rLowDiv⟩ :=
    seven_low011_high_r_one_scalar (T i) (R i) (Q i) a b c
      aBit bBit cBit currentT currentR currentQ rHighDiv
  have highUZero : carry U (L-i)=0 := by
    calc
      carry U (L-i)=(U i+a)/10 := currentHighU
      _=(7+a)/10 := by rw [uSeven]
      _=0 := uHighDiv
  have highTOne : carry T (L-i)=1 := currentHighT.trans tHighDiv
  have currentRows : SmallLow011SelectedRows U L i := by
    refine ⟨ul,tl,rl,aBit,bBit,cBit,?_,currentR,currentQ,
      currentHighU,currentHighT,currentHighR⟩
    simpa only [uSeven] using currentT
  have nextULow : carry U j=0 := by
    simpa only [uSeven,ul,Nat.reduceAdd,Nat.reduceDiv] using row_low U i
  have nextTLow : carry T j=1 := by
    calc
      carry T j=(T i+carry T i)/10 := row_low T i
      _=(T i+1)/10 := by rw [tl]
      _=1 := tLowDiv
  have nextRLow : carry R j=1 := by
    calc
      carry R j=(R i+carry R i)/10 := row_low R i
      _=(R i+1)/10 := by rw [rl]
      _=1 := rLowDiv
  let d := carry U (L-(j+1))
  let e := carry T (L-(j+1))
  let f := carry R (L-(j+1))
  have dBit : d≤1 := row_bit U L (L-(j+1)) hU (Nat.sub_le _ _)
  have eBit : e≤1 := row_bit T L (L-(j+1)) hT (Nat.sub_le _ _)
  have fBit : f≤1 := row_bit R L (L-(j+1)) hR (Nat.sub_le _ _)
  have nextHighU : a=(U j+d)/10 := row_high U L j hU jL
  have nextHighT : b=(T j+e)/10 := row_high T L j hT jL
  have nextHighR : c=(R j+f)/10 := row_high R L j hR jL
  have nextT : T j=U j%10+(U j+d)%10 := by
    have step := row_ng U L j hU jL hcU
    change T j=(U j+carry U j)%10+(U j+d)%10 at step
    simpa only [nextULow,Nat.add_zero] using step
  have nextR : R j=(T j+1)%10+(T j+e)%10 := by
    have step := row_ng T L j hT jL hcT
    change R j=(T j+carry T j)%10+(T j+e)%10 at step
    simpa only [nextTLow] using step
  have nextQ : Q j=(R j+1)%10+(R j+f)%10 := by
    have step := row_ng R L j hR jL hcR
    change Q j=(R j+carry R j)%10+(R j+f)%10 at step
    simpa only [nextRLow] using step
  have nextRows : SmallLow011SelectedRows U L j :=
    ⟨nextULow,nextTLow,nextRLow,dBit,eBit,fBit,nextT,nextR,nextQ,
      nextHighU,nextHighT,nextHighR⟩
  obtain ⟨qUpper,r0,r1,r2,r3,r4,r5⟩ :=
    five_seven_low011_ranges (U j) (T j) (R j) (Q i) a b c d e f
      nextBounds.1 nextBounds.2 dBit eBit fBit
      nextHighU nextHighT nextHighR qBalance nextT nextR
  have endpoints := five_seven_endpoint_cases
    (U j) (Q i) qUpper r0 r1 r2 r3 r4 r5
  have refinedPhase : FiveSevenNextPhase P U W L i := by
    rcases phase with ⟨nextBase,bound,nextMatched,emission⟩ |
      ⟨lower,emission⟩ | ⟨upper,emission⟩
    · exact Or.inl ⟨nextBase,bound,nextMatched,emission,
        five_seven_matched_case (U j) (Q i) nextBase bound emission
          qUpper r0 r1 r2 r3 r4 r5⟩
    · have four := lower_five_value (U j) emission
      exact Or.inr (Or.inl ⟨endpoints.1 four,lower,four⟩)
    · exact Or.inr (Or.inr ⟨endpoints.2 emission,upper,emission⟩)
  exact ⟨originalState,room,currentRows,highUZero,highTOne,rIncoming,
    tValue,rValue,qBalance,qUpper,nextRows,nextBounds.1,nextBounds.2,refinedPhase⟩

theorem same_small_low110_thirteen_seven_contraction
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
      (nextColumns (nextColumns (nextColumns U L) L) L i=13 →
        U (i+1)=7 → FiveSevenContractionSupport P U W L (i+1)) := by
  have previous := same_small_low110_surviving_next_support
    P U W L i hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR state
  refine ⟨previous,?_⟩
  intro qThirteen seven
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
  change Q i=13 at qThirteen
  change U j=7 at seven
  have retained := previous
  obtain ⟨base,data,room,rows,_q3,_q4,_q5,_q8,_q12,q13,_q14⟩ := retained
  obtain ⟨inside,_bases,_matched,uEmission,ul,tl,rl,survivor⟩ := data
  change carry T i=1 at tl
  change carry R i=0 at rl
  change SmallLow110Survivor base (Q i) at survivor
  have survivor13 : SmallLow110Survivor base 13 := by
    simpa only [qThirteen] using survivor
  have baseTwo : base=2 := survivor_thirteen_base base survivor13
  have uEight : U i=8 :=
    uEmission.trans (congrArg (fun z : Nat => 6+z) baseTwo)
  have iL : i<L := within_extended_width W L i hLW inside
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
      (Or.inr uEight) aBit bBit cBit currentT currentR currentQ
  have selectedBalance : (13:Nat)+54=8*8+4*a+2*b+c := by
    simpa only [qThirteen,uEight] using balance
  have cOne : c=1 :=
    thirteen_original_reflected_r_one a b c aBit bBit cBit selectedBalance
  obtain ⟨nextBase,_lower,_upper,nextMatched,emission⟩ := q13 qThirteen
  change U j=base+nextBase at emission
  have sumValue : U j=2+nextBase :=
    emission.trans (congrArg (fun z : Nat => z+nextBase) baseTwo)
  have summed : (2:Nat)+5=2+nextBase := seven.symm.trans sumValue
  have nextFive : nextBase=5 := (Nat.add_left_cancel summed).symm
  have matchedFive : Matched P W j 5 := by
    simpa only [nextFive] using nextMatched
  obtain ⟨nextULow,nextTLow,nextRLow,_otherRows⟩ := rows
  have inlet : FiveSevenHighR1Entry P U W L j :=
    ⟨room,matchedFive,seven,nextULow,nextTLow,nextRLow,cOne⟩
  exact same_matched_five_seven_high_r_one_contraction
    P U W L j hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR inlet

#check same_matched_five_seven_high_r_one_contraction
#print axioms same_matched_five_seven_high_r_one_contraction
#check same_small_low110_thirteen_seven_contraction
#print axioms same_small_low110_thirteen_seven_contraction

end P196.Research.OneEightLow111ThirteenSevenContraction
