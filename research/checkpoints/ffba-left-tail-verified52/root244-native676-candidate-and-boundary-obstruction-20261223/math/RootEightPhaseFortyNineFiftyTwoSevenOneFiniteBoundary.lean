import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyNineFiftyTwoSevenOnePrefixPeel

/-! Exact finite-boundary closure of one right peel on the SAME P,H,T.
Seven bit fields and one decimal digit remain bounded after every step.
The entire actual parent is retained. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseThirtyThreeTwelveTerminalSources
open PhaseFortyThreeSevenLaterSources
open PhaseFortyTwoFortyFiveSevenOneFollowing
open PhaseFortyFiveFortyNineSevenOneFollowing
open PhaseFortyFiveFortyNineSevenOneTerminal
open PhaseFortyThreeFortyFiveSevenOneTerminalPairs
open PhaseFortyThreeFortyFiveSevenOneLength
open PhaseFortyOneFortyThreeSevenOneTerminalSources
open PhaseFortyTwoFortyNineSevenOneThreeCellRows
open PhaseFortyTwoFortyNineSevenOneThreeCellActual
open PhaseFortyThreeFortyFiveSevenOneTerminalSixteenLength
open PhaseFortyNineFiftyTwoHeadRows
open PhaseFortySixFiftyComplete
open PhaseFortyNineFiftySevenOneThreeCellActual
open PhaseFortyNineFiftySevenOneThreeCellExclusion
open PhaseFortyNineFiftySevenOneTerminalSources
open PhaseFiftyOneFiftyThreeComplete
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

open PhaseFortyNineFiftyTwoSevenOneResidual

open PhaseFortyNineFiftyTwoSevenOneTerminalRows


open PhaseFortyNineFiftyTwoSevenOnePrefixPeel

namespace PhaseFortyNineFiftyTwoSevenOneFiniteBoundary

structure Boundary where
  pHigh : Nat
  hHigh : Nat
  tHigh : Nat
  terminalDigit : Nat
  pLow : Nat
  hLow : Nat
  tLow : Nat
  hReverse : Nat

structure BoundaryBounds (s : Boundary) : Prop where
  pHigh : s.pHigh≤1
  hHigh : s.hHigh≤1
  tHigh : s.tHigh≤1
  terminalDigit : s.terminalDigit≤9
  pLow : s.pLow≤1
  hLow : s.hLow≤1
  tLow : s.tLow≤1
  hReverse : s.hReverse≤1

def rawPrefixScan (H : List Nat) (p z : Nat) : List Nat :=
  List.zipWith (·+·) (digits H 0++[z])
    ((1+exitCarry H.reverse p)::(digits H.reverse p).reverse)

structure PrefixState (P H T : List Nat) (s : Boundary) : Prop where
  boundedP : bounded P
  boundedH : bounded H
  boundedT : bounded T
  bounds : BoundaryBounds s
  alignedH : H=aligned P 1 s.pHigh
  scanT : T=rawPrefixScan H s.hHigh s.terminalDigit
  pLow : exitCarry P 1=s.pLow
  hLow : exitCarry H 0=s.hLow
  tLow : exitCarry T 0=s.tLow
  hReverse : exitCarry H.reverse s.hHigh=s.hReverse
  highP : exitCarry P.reverse s.pHigh=0
  highT : exitCarry T.reverse s.tHigh=0

structure BoundaryStep (s s' : Boundary) (a d t : Nat) : Prop where
  boundA : a≤18
  boundD : d≤18
  boundT : t≤18
  sourceHigh : s'.pHigh=(a+s.pHigh)/10
  middleHigh : s'.hHigh=(d+s.hHigh)/10
  targetHigh : s'.tHigh=(t+s.tHigh)/10
  terminalDigit : s'.terminalDigit=(d+s'.hLow)%10
  sourceLow : s.pLow=(a+s'.pLow)/10
  middleLow : s.hLow=(d+s'.hLow)/10
  targetLow : s.tLow=(t+s'.tLow)/10
  middleCell : d=(a+s'.pLow)%10+(a+s.pHigh)%10
  targetCell : t=s.terminalDigit+(d+s.hHigh)%10
  reverseOutlet : s'.hReverse=s.hReverse

def boundaryCode (s : Boundary) : Nat :=
  s.pHigh+2*(s.hHigh+2*(s.tHigh+2*(s.pLow+2*(s.hLow+
    2*(s.tLow+2*(s.hReverse+2*s.terminalDigit))))))

private theorem bit_split (a b a' b' : Nat)
    (ha : a≤1) (ha' : a'≤1) (h : a+2*b=a'+2*b') :
    a=a' ∧ b=b' := by
  omega

private theorem quotient_bit (a c : Nat) (ha : a≤18) (hc : c≤1) :
    (a+c)/10≤1 := by
  omega

private theorem quotient_zero_small (a : Nat) (h : a/10=0) :
    a<10 := by
  omega

private theorem initial_digit_bound (p v q : Nat)
    (hp : p≤1) (hv : v≤1) (hq : q≤1) :
    4-p+4*v+q≤9 := by
  omega

private theorem raw_prefix_scan_snoc
    (H : List Nat) (d p z : Nat) :
    rawPrefixScan (H++[d]) p z=
      rawPrefixScan H ((d+p)/10) ((d+exitCarry H 0)%10)++
        [z+(d+p)%10] := by
  have hlen : (digits H 0++[(d+exitCarry H 0)%10]).length=
      ((1+exitCarry H.reverse ((d+p)/10))::
        (digits H.reverse ((d+p)/10)).reverse).length := by
    simp [digits_length]
  have hj := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁' := [z]) (l₂' := [(d+p)%10]) hlen
  simpa only [rawPrefixScan,List.reverse_append,List.reverse_cons,
    List.reverse_nil,List.nil_append,List.singleton_append,
    digits_append,digits,exitCarry,List.append_assoc,List.cons_append,
    List.zipWith_cons_cons,List.zipWith_nil_left] using hj

theorem boundary_code_lt (s : Boundary) (h : BoundaryBounds s) :
    boundaryCode s<1280 := by
  rcases h with ⟨hu,hp,hl,hz,hr,hq,hv,hk⟩
  unfold boundaryCode
  omega

theorem boundary_code_injective
    (s t : Boundary) (hs : BoundaryBounds s) (ht : BoundaryBounds t)
    (heq : boundaryCode s=boundaryCode t) : s=t := by
  rcases bit_split _ _ _ _ hs.pHigh ht.pHigh
    (by simpa only [boundaryCode] using heq) with ⟨hu,e0⟩
  rcases bit_split _ _ _ _ hs.hHigh ht.hHigh e0 with ⟨hp,e1⟩
  rcases bit_split _ _ _ _ hs.tHigh ht.tHigh e1 with ⟨hl,e2⟩
  rcases bit_split _ _ _ _ hs.pLow ht.pLow e2 with ⟨hr,e3⟩
  rcases bit_split _ _ _ _ hs.hLow ht.hLow e3 with ⟨hq,e4⟩
  rcases bit_split _ _ _ _ hs.tLow ht.tLow e4 with ⟨hv,e5⟩
  rcases bit_split _ _ _ _ hs.hReverse ht.hReverse e5 with ⟨hk,hz⟩
  cases s
  cases t
  cases hu
  cases hp
  cases hl
  cases hr
  cases hq
  cases hv
  cases hk
  cases hz
  rfl

theorem prefix_state_right_peel
    (P H T : List Nat) (s : Boundary) (h : PrefixState P H T s)
    (hPne : P≠[]) :
    ∃ R K V : List Nat, ∃ a d t : Nat, ∃ s' : Boundary,
      P=R++[a] ∧ H=K++[d] ∧ T=V++[t] ∧
      PrefixState R K V s' ∧ BoundaryStep s s' a d t ∧
      R.length+1=P.length ∧ K.length+1=H.length ∧
      V.length+1=T.length ∧ boundaryCode s'<1280 := by
  obtain ⟨R,a,hPword⟩ := ffba_next1_tail_split_last P hPne
  let u' := (a+s.pHigh)/10
  let K := aligned R 1 u'
  let d := (a+exitCarry R 1)%10+(a+s.pHigh)%10
  have hHword : H=K++[d] := by
    calc
      H=aligned (R++[a]) 1 s.pHigh := by
        simpa only [hPword] using h.alignedH
      _=K++[d] := by
        rw [aligned_append]
        rfl
  let p' := (d+s.hHigh)/10
  let z' := (d+exitCarry K 0)%10
  let V := rawPrefixScan K p' z'
  let t := s.terminalDigit+(d+s.hHigh)%10
  have hTword : T=V++[t] := by
    calc
      T=rawPrefixScan (K++[d]) s.hHigh s.terminalDigit := by
        simpa only [hHword] using h.scanT
      _=V++[t] := raw_prefix_scan_snoc K d s.hHigh s.terminalDigit
  have ha : a≤18 := by
    apply h.boundedP a
    rw [hPword]
    exact List.mem_append_right _ (List.mem_singleton_self a)
  have hd : d≤18 := by
    apply h.boundedH d
    rw [hHword]
    exact List.mem_append_right _ (List.mem_singleton_self d)
  have ht : t≤18 := by
    apply h.boundedT t
    rw [hTword]
    exact List.mem_append_right _ (List.mem_singleton_self t)
  have hR : bounded R := by
    intro x hx
    apply h.boundedP x
    rw [hPword]
    exact List.mem_append_left _ hx
  have hK : bounded K := by
    intro x hx
    apply h.boundedH x
    rw [hHword]
    exact List.mem_append_left _ hx
  have hV : bounded V := by
    intro x hx
    apply h.boundedT x
    rw [hTword]
    exact List.mem_append_left _ hx
  have hRport : exitCarry R.reverse u'=0 := by
    simpa only [hPword,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append,exitCarry] using h.highP
  have hVport : exitCarry V.reverse ((t+s.tHigh)/10)=0 := by
    simpa only [hTword,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append,exitCarry] using h.highT
  have hKport : exitCarry K.reverse p'=s.hReverse := by
    simpa only [hHword,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append,exitCarry] using h.hReverse
  let s' : Boundary := {
    pHigh := u'
    hHigh := p'
    tHigh := (t+s.tHigh)/10
    terminalDigit := z'
    pLow := exitCarry R 1
    hLow := exitCarry K 0
    tLow := exitCarry V 0
    hReverse := s.hReverse }
  have hs' : BoundaryBounds s' := by
    refine ⟨quotient_bit a s.pHigh ha h.bounds.pHigh,
      quotient_bit d s.hHigh hd h.bounds.hHigh,
      quotient_bit t s.tHigh ht h.bounds.tHigh,?_,
      exit_bound R 1 (by decide) hR,
      exit_bound K 0 (by decide) hK,
      exit_bound V 0 (by decide) hV,h.bounds.hReverse⟩
    exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  have hNew : PrefixState R K V s' := {
    boundedP := hR
    boundedH := hK
    boundedT := hV
    bounds := hs'
    alignedH := rfl
    scanT := rfl
    pLow := rfl
    hLow := rfl
    tLow := rfl
    hReverse := hKport
    highP := hRport
    highT := hVport }
  have hStep : BoundaryStep s s' a d t := by
    refine {
      boundA := ha
      boundD := hd
      boundT := ht
      sourceHigh := rfl
      middleHigh := rfl
      targetHigh := rfl
      terminalDigit := rfl
      sourceLow := ?_
      middleLow := ?_
      targetLow := ?_
      middleCell := rfl
      targetCell := rfl
      reverseOutlet := rfl }
    · simpa only [hPword,exit_append,exitCarry] using h.pLow.symm
    · simpa only [hHword,exit_append,exitCarry] using h.hLow.symm
    · simpa only [hTword,exit_append,exitCarry] using h.tLow.symm
  refine ⟨R,K,V,a,d,t,s',hPword,hHword,hTword,hNew,hStep,?_,?_,?_,
    boundary_code_lt s' hs'⟩
  · simp only [hPword,List.length_append,List.length_cons,List.length_nil,
      Nat.reduceAdd]
  · simp only [hHword,List.length_append,List.length_cons,List.length_nil,
      Nat.reduceAdd]
  · simp only [hTword,List.length_append,List.length_cons,List.length_nil,
      Nat.reduceAdd]

theorem prefix_state_empty
    (H T : List Nat) (s : Boundary) (h : PrefixState [] H T s) :
    H=[] ∧ T=[s.terminalDigit+(1+s.hHigh)] ∧
    s.pHigh=0 ∧ s.pLow=1 ∧ s.hLow=0 ∧ s.tLow=0 ∧
    s.hReverse=s.hHigh ∧
    s.terminalDigit+(1+s.hHigh)+s.tHigh<10 := by
  have hH : H=[] := by
    simpa only [aligned,digits,List.reverse_nil,List.zipWith_nil_left]
      using h.alignedH
  have hu : s.pHigh=0 := by
    simpa only [List.reverse_nil,exitCarry] using h.highP
  have hPL : s.pLow=1 := by
    simpa only [exitCarry] using h.pLow.symm
  have hHL : s.hLow=0 := by
    simpa only [hH,exitCarry] using h.hLow.symm
  have hHigh : s.hReverse=s.hHigh := by
    simpa only [hH,List.reverse_nil,exitCarry] using h.hReverse.symm
  have hT : T=[s.terminalDigit+(1+s.hHigh)] := by
    simpa only [hH,rawPrefixScan,digits,exitCarry,List.reverse_nil,
      List.nil_append,List.zipWith_cons_cons,List.zipWith_nil_left] using h.scanT
  have hDiv : (s.terminalDigit+(1+s.hHigh)+s.tHigh)/10=0 := by
    simpa only [hT,List.reverse_cons,List.reverse_nil,List.nil_append,
      exitCarry] using h.highT
  have hSmall : s.terminalDigit+(1+s.hHigh)+s.tHigh<10 :=
    quotient_zero_small _ hDiv
  have hTerm : s.terminalDigit+(1+s.hHigh)<10 := by omega
  have hTL : s.tLow=0 := by
    have hzero := Nat.div_eq_of_lt hTerm
    simpa only [hT,exitCarry,Nat.add_zero,hzero] using h.tLow.symm
  exact ⟨hH,hT,hu,hPL,hHL,hTL,hHigh,hSmall⟩


abbrev SamePrefixFiniteBoundaryTrace (A D E F : List Nat) : Prop :=
  ∃ B C T P H : List Nat, ∃ b c : Nat,
    SamePrefixWitness A D E F B C T ∧
    bounded P ∧ bounded H ∧ B=P++[b] ∧ C=H++[c] ∧
    H=aligned P 1 (exitCarry B 1) ∧ b/10=exitCarry B 1 ∧
    FourTerminalRows b c (exitCarry P 1) (exitCarry B 1)
      (exitCarry C 0) (exitCarry T 0) ∧
    exitCarry P 1≤1 ∧ exitCarry B 1≤1 ∧ exitCarry T 0≤1 ∧
    b=2+4*exitCarry P 1+2*exitCarry T 0+10*exitCarry B 1 ∧
    c=4+9*exitCarry P 1+4*exitCarry T 0 ∧
    exitCarry C 0=exitCarry P 1 ∧
    exitCarry P.reverse (exitCarry B 1)=0 ∧
    exitCarry T.reverse 1=0 ∧
    T=paddedScan H 0 (exitCarry P 1)
      (1+exitCarry H.reverse (exitCarry P 1))
      (4-exitCarry P 1+4*exitCarry T 0) ∧
    P.length+1=B.length ∧ H.length+1=C.length ∧
    ∃ s : Boundary, PrefixState P H T s ∧
      s.pHigh=exitCarry B 1 ∧ s.hHigh=exitCarry P 1 ∧
      s.tHigh=1 ∧
      s.terminalDigit=4-exitCarry P 1+4*exitCarry T 0+exitCarry H 0 ∧
      s.pLow=exitCarry P 1 ∧ s.hLow=exitCarry H 0 ∧
      s.tLow=exitCarry T 0 ∧
      s.hReverse=exitCarry H.reverse (exitCarry P 1) ∧
      boundaryCode s<1280

theorem same_prefix_initial_boundary
    (A D E F : List Nat) (hPrior : SamePrefixPeelTrace A D E F) :
    SamePrefixFiniteBoundaryTrace A D E F := by
  obtain ⟨B,C,T,P,H,b,c,hSame,hP,hH,hBword,hCword,hHword,hBdiv,hRows,
    hp,hu,hv,hb,hc,hCout,hPr,hTr,hTword,hPlen,hHlen⟩ := hPrior
  have hq : exitCarry H 0≤1 := exit_bound H 0 (by decide) hH
  have hk : exitCarry H.reverse (exitCarry P 1)≤1 :=
    exit_bound H.reverse (exitCarry P 1) hp
      (fun x hx => hH x (List.mem_reverse.mp hx))
  let s : Boundary := {
    pHigh := exitCarry B 1
    hHigh := exitCarry P 1
    tHigh := 1
    terminalDigit := 4-exitCarry P 1+4*exitCarry T 0+exitCarry H 0
    pLow := exitCarry P 1
    hLow := exitCarry H 0
    tLow := exitCarry T 0
    hReverse := exitCarry H.reverse (exitCarry P 1) }
  have hs : BoundaryBounds s := by
    exact ⟨hu,hp,by decide,
      initial_digit_bound _ _ _ hp hv hq,hp,hq,hv,hk⟩
  have hState : PrefixState P H T s := {
    boundedP := hP
    boundedH := hH
    boundedT := hSame.2.2.1
    bounds := hs
    alignedH := hHword
    scanT := by simpa only [paddedScan,rawPrefixScan] using hTword
    pLow := rfl
    hLow := rfl
    tLow := rfl
    hReverse := rfl
    highP := hPr
    highT := hTr }
  exact ⟨B,C,T,P,H,b,c,hSame,hP,hH,hBword,hCword,hHword,hBdiv,hRows,
    hp,hu,hv,hb,hc,hCout,hPr,hTr,hTword,hPlen,hHlen,
    s,hState,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,boundary_code_lt s hs⟩

theorem returning_phase39_seven_one_finite_boundary
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) (W : List Nat)
    (hPrefix : Q 39=11::6::10::13::7::1::W) :
    ((( (
  (
(
(
  (
  (
  (    ((((SevenOneFortyFiveFollowingBounds Q W ∧
      ((Q 37).tail.tail.tail.tail.tail.headD 0=10 ->
        SevenContinuationTrace Q ∧
        (Q 47).headD 0=16 ∧ (Q 48).headD 0=14 ∧
        (Q 49).headD 0=7 ∧ exitCarry (Q 49).tail.reverse 0=0)) ∧
      ((Q 37).tail.tail.tail.tail.tail.headD 0=10 ->
        SevenOneFortyNineWords Q)) ∧
    ((Q 37).tail.tail.tail.tail.tail.headD 0=10 ->
      SevenOneTerminalTailTrace Q ∧
      ((Q 45).getLastD 0=9 ∨ (Q 45).getLastD 0=12 ∨
       (Q 45).getLastD 0=14 ∨ (Q 45).getLastD 0=16))) ∧
    ((Q 37).tail.tail.tail.tail.tail.headD 0=10 ->
      SevenOneFortyThreeTerminalPairs Q ∧ 8≤(Q 43).length)) ∧
    ((Q 37).tail.tail.tail.tail.tail.headD 0=10 ->
      SevenOnePhase42LengthTrace Q ∧ 9≤(Q 43).length)
  ) ∧
    ((Q 37).tail.tail.tail.tail.tail.headD 0=10 →
      SevenOneEarlyTerminalTrace Q ∧
      (((Q 41).getLastD 0=10 ∧ (Q 42).getLastD 0=2) ∨
       ((Q 41).getLastD 0=15 ∧ (Q 42).getLastD 0=11)))
  ) ∧
    ((Q 37).tail.tail.tail.tail.tail.headD 0=10 →
      (Q 43).length=9 →
        ThreeCellLateRows [Q 43,Q 44,Q 45,Q 46,Q 47,Q 48,Q 49])
  ) ∧
    ((Q 37).tail.tail.tail.tail.tail.headD 0=10 →
      (Q 45).getLastD 0=16 → 10≤(Q 43).length)
  ) ∧
    ((Q 37).tail.tail.tail.tail.tail.headD 0=10 →
      (Q 43).length=9 →
        FortyNineFiftyTwoTrace Q ∧ ThreeCellPhaseFiftyRows (Q 49) (Q 50))
  ) ∧ FortyNineFiftyTwoTrace Q ∧
    ((Q 37).tail.tail.tail.tail.tail.headD 0=10 →
      10≤(Q 43).length)
  ) ∧ Phase49FiftyTerminalTrace (Q 49) (Q 50)
  ) ∧ FiftyOneFiftyThreeTrace Q ∧
    SamePrefixFiftyTwoTrace (Q 49) (Q 50) (Q 51) (Q 52)) ∧
      SamePrefixTerminalRowsTrace (Q 49) (Q 50) (Q 51) (Q 52)) ∧
      SamePrefixPeelTrace (Q 49) (Q 50) (Q 51) (Q 52)) ∧
      SamePrefixFiniteBoundaryTrace (Q 49) (Q 50) (Q 51) (Q 52) := by
  have hKeep := returning_phase39_seven_one_fiftytwo_prefix_peel Q h W hPrefix
  exact ⟨hKeep,same_prefix_initial_boundary
    (Q 49) (Q 50) (Q 51) (Q 52) hKeep.2⟩

#print axioms boundary_code_lt
#print axioms boundary_code_injective
#print axioms prefix_state_right_peel
#print axioms prefix_state_empty
#print axioms same_prefix_initial_boundary
#print axioms returning_phase39_seven_one_finite_boundary

end PhaseFortyNineFiftyTwoSevenOneFiniteBoundary
end UniformCapLeftTailDynamics
