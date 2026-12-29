import HeadTenTransientReflectedCarries
import OneEightLow111FifteenNineRepeatLower

namespace P196.Research.OneEightLow111FifteenSixteenFirstReturn
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.NineMatchedAncestorPorts
open P196.Research.ActualAncestorPhaseClosure
open P196.Research.HeadTenTransientPositiveReturn
open P196.Research.HeadTenTransientReflectedCarries
open P196.Research.OneEightLow111FifteenNineRepeatLower
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

/- SOURCE_ONLY_UNCOMPILED.
   The unchanged original18 inlet with next Q16 enters an Upper-P run.
   The existing head-ten first-positive-exit witness is retained in full.
   Along every continued upper step U/T/R=9/9/0; Q is its actual reflected
   R bit. Every nonterminal such Q is0. The first matched base is5..9,
   with its actual high-R cut and full endpoint emissions retained.
   No canonical corridor return or future-bit reset is asserted. -/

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

private theorem sixteen_scalar (u t r a b c : Nat)
    (_uBound : u≤18) (aBit : a≤1) (bBit : b≤1) (cBit : c≤1)
    (uHigh : (u+a)/10=1) (tHigh : (t+b)/10=1) (rHigh : (r+c)/10=0)
    (tEmission : t=(u+1)%10+(u+a)%10)
    (rEmission : r=(t+1)%10+(t+b)%10)
    (qSixteen : r%10+(r+c)%10=16) :
    u=16 ∧ t=13 ∧ r=8 ∧ a=0 ∧ b=1 ∧ c=0 := by
  have uLower : 9≤u := by omega
  have tLower : 9≤t := by omega
  have notNine : u≠9 := by
    intro nine
    have aOne : a=1 := by omega
    have tZero : t=0 := by
      simpa only [nine,aOne,Nat.reduceAdd,Nat.reduceMod] using tEmission
    omega
  have uAtLeastTen : 10≤u := by omega
  have uLowDiv : (u+1)/10=1 := by omega
  have leftU := Nat.mod_add_div (u+1) 10
  have rightU := Nat.mod_add_div (u+a) 10
  rw [uLowDiv] at leftU
  rw [uHigh] at rightU
  have tBalance : t+20=2*u+1+a := by omega
  have tBound : t≤18 := by omega
  have tLowDiv : (t+1)/10=1 := by omega
  have leftT := Nat.mod_add_div (t+1) 10
  have rightT := Nat.mod_add_div (t+b) 10
  rw [tLowDiv] at leftT
  rw [tHigh] at rightT
  have rBalance : r+20=2*t+1+b := by omega
  have rSmall : r<10 := by omega
  have rSumSmall : r+c<10 := by omega
  rw [Nat.mod_eq_of_lt rSmall,Nat.mod_eq_of_lt rSumSmall] at qSixteen
  omega


def UpperLow110High01Frame (P U : Nat → Nat) (W L i : Nat) : Prop :=
  let T := nextColumns U L
  let R := nextColumns T L
  i<W ∧ UpperMismatch P W i ∧
    carry U (i+1)=1 ∧ carry T (i+1)=1 ∧ carry R (i+1)=0 ∧
    carry U (L-(i+1))=0 ∧ carry T (L-(i+1))=1

def UpperLow110High01ExitPorts (U : Nat → Nat) (L j base : Nat) : Prop :=
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  carry U j=1 ∧ carry T j=1 ∧ carry R j=0 ∧
    carry U (L-j)=0 ∧ carry T (L-j)=1 ∧
    T j=(U j+1)%10+(U j+carry U (L-(j+1)))%10 ∧
    R j=(T j+1)%10+(T j+carry T (L-(j+1)))%10 ∧
    Q j=R j%10+(R j+carry R (L-(j+1)))%10 ∧
    (carry R (L-j)=0 → base≤7) ∧
    (carry R (L-j)=1 → 7≤base)

def UpperLow110High01ReturnAt (P U : Nat → Nat) (W L k finish base : Nat) : Prop :=
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  k≤finish ∧ finish+1<W ∧ 1≤base ∧ base≤9 ∧
    Matched P W (finish+1) base ∧ UpperMismatch P W finish ∧
    U (finish+1)+1=base ∧
    (∀ s,k≤s → s≤finish → HeadTenTransient P W s) ∧
    (∀ s,k≤s → s<finish → HeadTenTransientStep P U W s) ∧
    (∀ s,k≤s → s≤finish → UpperLow110High01Frame P U W L s) ∧
    (∀ s,k<s → s≤finish →
      U s=9 ∧ T s=9 ∧ R s=0 ∧ Q s=carry R (L-(s+1))) ∧
    (∀ s,k≤s → s<finish → carry R (L-(s+1))=0) ∧
    (∀ s,k<s → s<finish → Q s=0) ∧
    UpperLow110High01ExitPorts U L (finish+1) base ∧ finish+2<W

def FifteenSixteenFirstReturn (P U : Nat → Nat) (W L i : Nat) : Prop :=
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  UpperLow110High01Frame P U W L (i+1) ∧
    U (i+1)=16 ∧ T (i+1)=13 ∧ R (i+1)=8 ∧ Q (i+1)=16 ∧
    carry R (L-(i+2))=0 ∧
    ∃ finish base, UpperLow110High01ReturnAt P U W L (i+1) finish base ∧
      (base=5 ∨ base=6 ∨ base=7 ∨ base=8 ∨ base=9)

private theorem fifteen_sixteen_upper
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ j,j<W+1 → nextColumns P W j=U j) (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (entry : FifteenNineEntry P U W L i)
    (qSixteen : nextColumns (nextColumns (nextColumns U L) L) L (i+1)=16) :
    UpperLow110High01Frame P U W L (i+1) ∧
      U (i+1)=16 ∧ nextColumns U L (i+1)=13 ∧
      nextColumns (nextColumns U L) L (i+1)=8 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (i+1)=16 ∧
      carry (nextColumns (nextColumns U L) L) (L-(i+2))=0 := by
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
  change Q j=16 at qSixteen
  change i<W ∧ Matched P W i 6 ∧ U i=15 ∧ T i=11 ∧ R i=4 ∧
    carry U i=0 ∧ carry T i=1 ∧ carry R i=1 ∧
    carry U (L-(i+1))=1 ∧ carry T (L-(i+1))=1 ∧
    carry R (L-(i+1))=0 at entry
  obtain ⟨inside,matched,u15,t11,r4,ul,tl,rl,uh,th,rh⟩ := entry
  have pBit := row_bit P W (W-i) hP (Nat.sub_le _ _)
  have pValue := matched.1
  have different : P i≠10 := by omega
  have jInside : j<W := room_after_nonhead P W i hP inside hP0 different
  have jL : j<L := by omega
  have jlU : carry U j=1 := by
    have step := row_low U i
    change carry U j=(U i+carry U i)/10 at step
    simpa only [u15,ul,Nat.reduceAdd,Nat.reduceDiv] using step
  have jlT : carry T j=1 := by
    have step := row_low T i
    change carry T j=(T i+carry T i)/10 at step
    simpa only [t11,tl,Nat.reduceAdd,Nat.reduceDiv] using step
  have jlR : carry R j=0 := by
    have step := row_low R i
    change carry R j=(R i+carry R i)/10 at step
    simpa only [r4,rl,Nat.reduceAdd,Nat.reduceDiv] using step
  have uHigh : (U j+a)/10=1 := by
    have step := row_high U L j hU jL
    change carry U (L-(i+1))=(U j+a)/10 at step
    rw [uh] at step
    exact step.symm
  have tHigh : (T j+b)/10=1 := by
    have step := row_high T L j hT jL
    change carry T (L-(i+1))=(T j+b)/10 at step
    rw [th] at step
    exact step.symm
  have rHigh : (R j+c)/10=0 := by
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
  have eq : R j%10+(R j+c)%10=16 := by
    have step := row_ng R L j hR jL hcR
    change Q j=(R j+carry R j)%10+(R j+c)%10 at step
    rw [qSixteen,jlR,Nat.add_zero] at step
    exact step.symm
  obtain ⟨uj,tj,rj,aa,bb,cc⟩ := sixteen_scalar (U j) (T j) (R j) a b c
    (hU.2.2.1 j jL)
    (row_bit U L (L-(j+1)) hU (Nat.sub_le _ _))
    (row_bit T L (L-(j+1)) hT (Nat.sub_le _ _))
    (row_bit R L (L-(j+1)) hR (Nat.sub_le _ _))
    uHigh tHigh rHigh et er eq
  have phase := (same_matched_ancestor_phase_step P U W i 6 hP jInside
    hGrowP hPU (by decide) matched).2
  change (∃ base,base≤9 ∧ Matched P W j base ∧ U j=6+base) ∨
    (LowerMismatch P W j ∧ U j+1=6) ∨
    (UpperMismatch P W j ∧ U j=6+10) at phase
  have upper : UpperMismatch P W j := by
    rcases phase with ⟨base,bounded,_matched,emission⟩ |
      ⟨_lower,emission⟩ | ⟨atUpper,_emission⟩
    · omega
    · omega
    · exact atUpper
  have afterU : carry U (j+1)=1 := by
    have step := row_low U j
    simpa only [uj,jlU,Nat.reduceAdd,Nat.reduceDiv] using step
  have afterT : carry T (j+1)=1 := by
    have step := row_low T j
    simpa only [tj,jlT,Nat.reduceAdd,Nat.reduceDiv] using step
  have afterR : carry R (j+1)=0 := by
    have step := row_low R j
    simpa only [rj,jlR,Nat.reduceAdd,Nat.reduceDiv] using step
  change carry R (L-(j+1))=0 at cc
  have indexAfter : j+1=i+2 := by omega
  rw [indexAfter] at cc
  exact ⟨⟨jInside,upper,afterU,afterT,afterR,aa,bb⟩,uj,tj,rj,qSixteen,cc⟩

private theorem upper_high_t_continued_row
    (P U : Nat → Nat) (W L i : Nat)
    (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hcU : carry U L=0)
    (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (frame : UpperLow110High01Frame P U W L i)
    (nextInside : i+1<W) (nextPhase : UpperMismatch P W (i+1))
    (nextNine : U (i+1)=9) :
    UpperLow110High01Frame P U W L (i+1) ∧ U (i+1)=9 ∧
      nextColumns U L (i+1)=9 ∧
      nextColumns (nextColumns U L) L (i+1)=0 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (i+1)=
        carry (nextColumns (nextColumns U L) L) (L-((i+1)+1)) := by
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
  change j<W at nextInside
  change UpperMismatch P W j at nextPhase
  change U j=9 at nextNine
  change i<W ∧ UpperMismatch P W i ∧
    carry U j=1 ∧ carry T j=1 ∧ carry R j=0 ∧
    carry U (L-j)=0 ∧ carry T (L-j)=1 at frame
  obtain ⟨_inside,_phase,ul,tl,rl,uh,th⟩ := frame
  have jL : j<L := by omega
  have aBit : a≤1 := row_bit U L (L-(j+1)) hU (Nat.sub_le _ _)
  have bBit : b≤1 := row_bit T L (L-(j+1)) hT (Nat.sub_le _ _)
  have cBit : c≤1 := row_bit R L (L-(j+1)) hR (Nat.sub_le _ _)
  have aZero : a=0 := by
    have step := row_high U L j hU jL
    change carry U (L-j)=(U j+a)/10 at step
    rw [uh,nextNine] at step
    omega
  have tNine : T j=9 := by
    have step := row_ng U L j hU jL hcU
    change T j=(U j+carry U j)%10+(U j+a)%10 at step
    simpa only [nextNine,ul,aZero,Nat.reduceAdd,Nat.reduceMod] using step
  have bOne : b=1 := by
    have step := row_high T L j hT jL
    change carry T (L-j)=(T j+b)/10 at step
    rw [th,tNine] at step
    omega
  have rZero : R j=0 := by
    have step := row_ng T L j hT jL hcT
    change R j=(T j+carry T j)%10+(T j+b)%10 at step
    simpa only [tNine,tl,bOne,Nat.reduceAdd,Nat.reduceMod] using step
  have cSmall : c<10 := by omega
  have qActual : Q j=c := by
    have step := row_ng R L j hR jL hcR
    change Q j=(R j+carry R j)%10+(R j+c)%10 at step
    simpa only [rZero,rl,Nat.reduceAdd,Nat.reduceMod,Nat.zero_add,
      Nat.mod_eq_of_lt cSmall] using step
  have afterU : carry U (j+1)=1 := by
    simpa only [nextNine,ul,Nat.reduceAdd,Nat.reduceDiv] using row_low U j
  have afterT : carry T (j+1)=1 := by
    simpa only [tNine,tl,Nat.reduceAdd,Nat.reduceDiv] using row_low T j
  have afterR : carry R (j+1)=0 := by
    simpa only [rZero,rl,Nat.reduceAdd,Nat.reduceDiv] using row_low R j
  exact ⟨⟨nextInside,nextPhase,afterU,afterT,afterR,aZero,bOne⟩,
    nextNine,tNine,rZero,qActual⟩

private theorem upper_transient_edge
    (P U : Nat → Nat) (W i : Nat)
    (upper : UpperMismatch P W i)
    (edge : HeadTenTransientStep P U W i) :
    UpperMismatch P W (i+1) ∧ U (i+1)=9 := by
  have noLower : ¬LowerMismatch P W i := by
    intro lower
    have a := upper.2.1
    have b := lower.2.1
    omega
  have noZero : ¬Matched P W i 0 := by
    intro zero
    have a := upper.2.1
    have b := upper.2.2
    have equal := zero.2
    omega
  rcases edge with ⟨lower,_,_⟩ | ⟨lower,_,_⟩ |
    ⟨zero,_,_⟩ | ⟨zero,_,_⟩ | ⟨_,next,nine⟩
  · exact False.elim (noLower lower)
  · exact False.elim (noLower lower)
  · exact False.elim (noZero zero)
  · exact False.elim (noZero zero)
  · exact ⟨next,nine⟩

private theorem low110_high01_exit_scalar (u t r a b c rho : Nat)
    (uBound : u≤8) (aBit : a≤1) (bBit : b≤1) (cBit : c≤1)
    (tHigh : (t+b)/10=1) (rHigh : (r+c)/10=rho)
    (tEmission : t=(u+1)%10+(u+a)%10)
    (rEmission : r=(t+1)%10+(t+b)%10) :
    4≤u ∧ (rho=0 → u≤6) ∧ (rho=1 → 6≤u) := by
  have uLowSmall : u+1<10 := by omega
  have uHighSmall : u+a<10 := by omega
  rw [Nat.mod_eq_of_lt uLowSmall,Nat.mod_eq_of_lt uHighSmall] at tEmission
  have tBalance : t=2*u+1+a := by omega
  have tLower : 9≤t := by omega
  have tUpper : t≤18 := by omega
  have tLowDiv : (t+1)/10=1 := by omega
  have leftT := Nat.mod_add_div (t+1) 10
  have rightT := Nat.mod_add_div (t+b) 10
  rw [tLowDiv] at leftT
  rw [tHigh] at rightT
  have rBalance : r+20=2*t+1+b := by omega
  refine ⟨by omega,?_,?_⟩
  · intro zero
    rw [zero] at rHigh
    omega
  · intro one
    rw [one] at rHigh
    omega

private theorem upper_high_t_exit_ports
    (P U : Nat → Nat) (W L i base : Nat)
    (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hcU : carry U L=0)
    (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (frame : UpperLow110High01Frame P U W L i) (nextInside : i+1<W)
    (bound : base≤9) (emission : U (i+1)+1=base) :
    (base=5 ∨ base=6 ∨ base=7 ∨ base=8 ∨ base=9) ∧
      UpperLow110High01ExitPorts U L (i+1) base := by
  let j := i+1
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  let a := carry U (L-(j+1))
  let b := carry T (L-(j+1))
  let c := carry R (L-(j+1))
  let rho := carry R (L-j)
  change Admissible L T at hT
  change Admissible L R at hR
  change carry T L=0 at hcT
  change carry R L=0 at hcR
  change j<W at nextInside
  change U j+1=base at emission
  change i<W ∧ UpperMismatch P W i ∧
    carry U j=1 ∧ carry T j=1 ∧ carry R j=0 ∧
    carry U (L-j)=0 ∧ carry T (L-j)=1 at frame
  obtain ⟨_inside,_upper,ul,tl,rl,uh,th⟩ := frame
  have jL : j<L := by omega
  have uBound : U j≤8 := by omega
  have aBit : a≤1 := row_bit U L (L-(j+1)) hU (Nat.sub_le _ _)
  have bBit : b≤1 := row_bit T L (L-(j+1)) hT (Nat.sub_le _ _)
  have cBit : c≤1 := row_bit R L (L-(j+1)) hR (Nat.sub_le _ _)
  have tHigh : (T j+b)/10=1 := by
    have step := row_high T L j hT jL
    change carry T (L-j)=(T j+b)/10 at step
    rw [th] at step
    exact step.symm
  have rHigh : (R j+c)/10=rho := by
    have step := row_high R L j hR jL
    change rho=(R j+c)/10 at step
    exact step.symm
  have et : T j=(U j+1)%10+(U j+a)%10 := by
    have step := row_ng U L j hU jL hcU
    change T j=(U j+carry U j)%10+(U j+a)%10 at step
    simpa only [ul] using step
  have er : R j=(T j+1)%10+(T j+b)%10 := by
    have step := row_ng T L j hT jL hcT
    change R j=(T j+carry T j)%10+(T j+b)%10 at step
    simpa only [tl] using step
  have eq : Q j=R j%10+(R j+c)%10 := by
    have step := row_ng R L j hR jL hcR
    change Q j=(R j+carry R j)%10+(R j+c)%10 at step
    simpa only [rl,Nat.add_zero] using step
  obtain ⟨uLower,zeroBound,oneBound⟩ :=
    low110_high01_exit_scalar (U j) (T j) (R j) a b c rho
      uBound aBit bBit cBit tHigh rHigh et er
  have bases : base=5 ∨ base=6 ∨ base=7 ∨ base=8 ∨ base=9 := by omega
  refine ⟨bases,ul,tl,rl,uh,th,et,er,eq,?_,?_⟩
  · intro zero
    have uUpper := zeroBound zero
    omega
  · intro one
    have uAtLeastSix := oneBound one
    omega

private theorem upper_high_t_finite_return
    (P U : Nat → Nat) (W L k : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ j,j<W+1 → nextColumns P W j=U j) (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (frame : UpperLow110High01Frame P U W L k) :
    ∃ finish base, UpperLow110High01ReturnAt P U W L k finish base ∧
      (base=5 ∨ base=6 ∨ base=7 ∨ base=8 ∨ base=9) := by
  let T := nextColumns U L
  let R := nextColumns T L
  let Q := nextColumns R L
  have initialInside : k<W := frame.1
  have initialUpper : UpperMismatch P W k := frame.2.1
  have original := same_head_ten_transient_finite_positive_exit
    P U W k hP hGrowP hPU hP0 initialInside (Or.inr (Or.inr initialUpper))
  obtain ⟨finish,after,room,atExit,states,steps⟩ := original
  have transport : ∀ s,k≤s → s≤finish →
      UpperLow110High01Frame P U W L s ∧
        (k<s → U s=9 ∧ T s=9 ∧ R s=0 ∧
          Q s=carry R (L-(s+1))) := by
    intro s
    induction s using Nat.strongRecOn with
    | ind s ih =>
      intro low high
      by_cases same : s=k
      · subst s
        refine ⟨frame,?_⟩
        intro impossible
        omega
      · let prev := s-1
        have index : prev+1=s := by omega
        have prevLess : prev<s := by omega
        have prevAfter : k≤prev := by omega
        have prevBefore : prev≤finish := by omega
        have preserved := ih prev prevLess prevAfter prevBefore
        have edge := steps prev prevAfter (by omega)
        have atUpper : UpperMismatch P W prev := preserved.1.2.1
        obtain ⟨nextUpper,nextNine⟩ := upper_transient_edge P U W prev atUpper edge
        have nextInside : prev+1<W := by omega
        have moved := upper_high_t_continued_row
          P U W L prev hU hT hR hLW hcU hcT hcR
          preserved.1 nextInside nextUpper nextNine
        rw [index] at moved
        refine ⟨moved.1,?_⟩
        intro _strict
        exact moved.2
  have backZero : ∀ s,k≤s → s<finish → carry R (L-(s+1))=0 := by
    intro s low high
    have nextRows := (transport (s+1) (by omega) (by omega)).2 (by omega)
    have rZero : R (s+1)=0 := nextRows.2.2.1
    have nextL : s+1<L := by omega
    have step := row_high R L (s+1) hR nextL
    have cBit := row_bit R L (L-((s+1)+1)) hR (Nat.sub_le _ _)
    have cSmall : carry R (L-((s+1)+1))<10 := by omega
    simpa only [rZero,Nat.zero_add,Nat.div_eq_of_lt cSmall] using step
  have exitFrame := (transport finish after (Nat.le_refl _)).1
  have upper : UpperMismatch P W finish := exitFrame.2.1
  obtain ⟨base,positive,bounded,matched,kind⟩ := atExit
  have emission : U (finish+1)+1=base := by
    rcases kind with ⟨lower,_,_⟩ | ⟨zero,_⟩ | ⟨_,value⟩
    · have a := upper.2.1
      have b := lower.2.1
      omega
    · have a := upper.2.1
      have b := upper.2.2
      have equal := zero.2
      omega
    · exact value
  obtain ⟨bases,ports⟩ := upper_high_t_exit_ports
    P U W L finish base hU hT hR hLW hcU hcT hcR exitFrame room bounded emission
  have baseLower : 5≤base := by omega
  have pBit := row_bit P W (W-(finish+1)) hP (Nat.sub_le _ _)
  have pValue := matched.1
  have different : P (finish+1)≠10 := by omega
  have extra := room_after_nonhead P W (finish+1) hP room hP0 different
  have extraRoom : finish+2<W := by omega
  refine ⟨finish,base,?_,bases⟩
  refine ⟨after,room,positive,bounded,matched,upper,emission,states,steps,
    ?_,?_,backZero,?_,ports,extraRoom⟩
  · intro s low high
    exact (transport s low high).1
  · intro s strict high
    exact (transport s (by omega) high).2 strict
  · intro s strict high
    have qActual : Q s=carry R (L-(s+1)) :=
      ((transport s (by omega) (by omega)).2 strict).2.2.2
    exact qActual.trans (backZero s (by omega) high)

theorem same_fifteen_nine_next_sixteen_first_return
theorem same_fifteen_nine_next_eighteen_impossible
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ j,j<W+1 → nextColumns P W j=U j) (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (entry : FifteenNineEntry P U W L i)
    (qSixteen : nextColumns (nextColumns (nextColumns U L) L) L (i+1)=16) :
    False
    FifteenSixteenFirstReturn P U W L i := by
  obtain ⟨frame,uSixteen,tThirteen,rEight,qSixteenValue,reflectedRZero⟩ :=
    fifteen_sixteen_upper P U W L i hP hU hT hR hLW hGrowP hPU hP0
      hcU hcT hcR entry qSixteen
  obtain ⟨finish,base,trace,bases⟩ :=
    upper_high_t_finite_return P U W L (i+1) hP hU hT hR hLW hGrowP hPU hP0
      hcU hcT hcR frame
  exact ⟨frame,uSixteen,tThirteen,rEight,qSixteenValue,reflectedRZero,
    finish,base,trace,bases⟩

#check same_fifteen_nine_next_sixteen_first_return
#print axioms same_fifteen_nine_next_sixteen_first_return

end P196.Research.OneEightLow111FifteenSixteenFirstReturn
