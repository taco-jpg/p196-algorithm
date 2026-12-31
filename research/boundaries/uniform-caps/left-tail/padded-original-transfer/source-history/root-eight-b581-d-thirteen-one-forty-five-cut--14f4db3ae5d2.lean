import P196.UniformCapLeftTailDynamics.RootEightB581DPositiveZeroFortyFiveSix

/-! The complementary second13 / following-one arm on the SAME retained
positive/zero record. Full40 fixes the actual second41 coefficient and
its carry correlation. When that carry is one, full44 forces second45
between5 and6 and the actual phase45 following reverse-inlet1 carry zero.
All complete maps and literal terminal borders remain retained.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse PhaseThirtyNinePrefixFilters
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open B581DPositiveZeroFortyFiveSix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581DThirteenOneFortyFiveCut

private theorem head_word (X : List Nat) (hX : X≠[]) :
    X=X.headD 0::X.tail := by
  cases X with
  | nil => exact False.elim (hX rfl)
  | cons x A => rfl

private theorem positive_second42_bounds
    (nu theta rho g : Nat)
    (hnu : nu≤1) (hTheta : theta≤1) (hRho : rho≤1)
    (hPositive : 1≤nu+theta)
    (hg : g=(9+nu)%10+(9+nu+theta)%10) :
    1≤(g+1)%10+(1+(g+rho)/10) ∧
      (g+1)%10+(1+(g+rho)/10)≤3 := by
  have hNuCases : nu=0 ∨ nu=1 := by omega
  rcases hNuCases with rfl | rfl
  · have hThetaOne : theta=1 := by omega
    subst theta
    have hG : g=9 := by
      simpa only [Nat.reduceAdd,Nat.reduceMod] using hg
    rw [hG]
    clear hg hG g
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.zero_add]
    constructor <;> omega
  · have hOther : (10+theta)%10=theta := by omega
    have hG : g=theta := by
      simpa only [Nat.reduceAdd,Nat.reduceMod,hOther,Nat.zero_add] using hg
    rw [hG]
    clear hg hG g
    have hDiv : (theta+rho)/10=0 := by omega
    have hMod : (theta+1)%10=theta+1 := by omega
    simp only [hDiv,hMod]
    constructor <;> omega

structure ThirteenOneFortyOneData
    (W V P Z U T S L : List Nat) (a : Nat) : Prop where
  earlier : ThirteenFortyFiveSixData W V P Z U T S L a
  following35_one : exitCarry P.tail.tail.reverse 1=1
  phase37_second : Z.tail.headD 0=12
  following37_bit : exitCarry Z.tail.tail.reverse 0≤1
  following39_bit : exitCarry U.tail.tail.reverse 1≤1
  image40_following_bit : exitCarry (aligned U.tail.tail 0 1).reverse 1≤1
  following41_tail_bit : exitCarry T.tail.tail.reverse 1≤1
  word39 : U=5::(7+exitCarry Z.tail.tail.reverse 0)::U.tail.tail
  image40_tail_word : aligned U.tail 0 1=
    (14+2*exitCarry Z.tail.tail.reverse 0+exitCarry U.tail.tail.reverse 1)::
      aligned U.tail.tail 0 1
  image40_tail_reverse : exitCarry (aligned U.tail 0 1).reverse 1=1
  phase40_tail : paddedScan (aligned U.tail 0 1) 1 1 2 4=T.tail++[10]
  following41_nonempty : T.tail≠[]
  word41 : T=5::
    (7+2*exitCarry Z.tail.tail.reverse 0+exitCarry U.tail.tail.reverse 1)::
      T.tail.tail
  phase41_second : T.tail.headD 0=
    7+2*exitCarry Z.tail.tail.reverse 0+exitCarry U.tail.tail.reverse 1
  following41_carry : exitCarry T.tail.reverse 1=
    (7+2*exitCarry Z.tail.tail.reverse 0+exitCarry U.tail.tail.reverse 1+
      exitCarry T.tail.tail.reverse 1)/10
  following41_one_iff : exitCarry T.tail.reverse 1=1 ↔
    exitCarry Z.tail.tail.reverse 0=1 ∧
      1≤exitCarry U.tail.tail.reverse 1+exitCarry T.tail.tail.reverse 1
  phase41_tail_state : Terminal16State (T.tail.tail++[10,13])
    (5+2*exitCarry Z.tail.tail.reverse 0+exitCarry U.tail.tail.reverse 1)
  phase40_residual : paddedScan (aligned U.tail.tail 0 1) 1 1
    (4+2*exitCarry Z.tail.tail.reverse 0+exitCarry U.tail.tail.reverse 1+
      exitCarry (aligned U.tail.tail 0 1).reverse 1) 4=T.tail.tail++[10]

/-- The complementary beta1 arm fixes the complete phase40 second cell
and relates the actual phase41 following carry to the same e, nu and theta. -/
theorem phase35_thirteen_one_phase41
    (W V P Z U T S L : List Nat) (a : Nat)
    (h : ThirteenFortyFiveSixData W V P Z U T S L a)
    (hBetaOne : exitCarry P.tail.tail.reverse 1=1) :
    ThirteenOneFortyOneData W V P Z U T S L a := by
  have hRaw := h.earlier.earlier
  have hFull := hRaw.earlier.later.full_data
  rcases hRaw.earlier.later.literal_cut with
    ⟨s,r,v,c,k,hs,hr,hv,hc,hk,hsBit,hrBit,hvBit,hcBit,hkBit,
      hSum,hCases,hZWord,hUWord,hTWord,hSWord,hZImage,hZImageReverse,
      hUImage,hUImageReverse,hPrefixReverse,hMap38,hMap40,hMap42,
      hTState,hTailState⟩
  have hsOne : s=1 := hs.trans hRaw.phase37_tail_reverse
  have hrZero : r=0 := hr.trans hRaw.phase39_tail_reverse
  let e := exitCarry Z.tail.tail.reverse 0
  have he : e≤1 := h.following37_bit
  let nu := exitCarry U.tail.tail.reverse 1
  have hUTailTail : bounded U.tail.tail := fun n hn =>
    hFull.bounded39 n (List.mem_of_mem_tail (List.mem_of_mem_tail hn))
  have hnu : nu≤1 := exit_bound U.tail.tail.reverse 1 (by decide)
    (fun n hn => hUTailTail n (List.mem_reverse.mp hn))
  have hZSecond : Z.tail.headD 0=12 := by
    simpa only [hBetaOne,Nat.reduceAdd] using h.phase37_second
  have hUSecond : U.tail.headD 0=7+e := by
    simpa only [hBetaOne,Nat.reduceMul,Nat.reduceAdd,e] using h.phase39_second
  have hUTailWord : U.tail=(7+e)::U.tail.tail :=
    (head_word U.tail hRaw.phase39_tail_nonempty).trans
      (congrArg (fun n : Nat => n::U.tail.tail) hUSecond)
  let G := aligned U.tail.tail 0 1
  have hForwardU : (7+e+0)/10=0 := by omega
  have hLeftU : (7+e+0)%10=7+e := by omega
  have hRightU : (7+e+nu)%10=7+e+nu := by omega
  have hSumU : (7+e)+(7+e+nu)=14+2*e+nu := by omega
  have hUTailImage : aligned U.tail 0 1=(14+2*e+nu)::G := by
    have hh := (congrArg (fun X : List Nat => aligned X 0 1) hUTailWord).trans
      (aligned_cons (7+e) U.tail.tail 0 1)
    change aligned U.tail 0 1=((7+e+0)%10+(7+e+nu)%10)::
      aligned U.tail.tail ((7+e+0)/10) 1 at hh
    simpa only [hForwardU,hLeftU,hRightU,hSumU,G] using hh
  have hWholeImage : aligned U 1 1=11::aligned U.tail 0 1 := by
    simpa only [hsOne,hrZero,Nat.reduceMul,Nat.reduceAdd] using hUImage
  have hUTailImageBound : bounded (aligned U.tail 0 1) := fun n hn =>
    hFull.image40_bounded n
      (by rw [hWholeImage]; exact List.mem_cons_of_mem 11 hn)
  have hG : bounded G := fun n hn =>
    hUTailImageBound n
      (by rw [hUTailImage]; exact List.mem_cons_of_mem (14+2*e+nu) hn)
  let q := exitCarry G.reverse 1
  have hq : q≤1 := exit_bound G.reverse 1 (by decide)
    (fun n hn => hG n (List.mem_reverse.mp hn))
  have hUTailImageReverse : exitCarry (aligned U.tail 0 1).reverse 1=1 := by
    rw [hUTailImage,List.reverse_cons,exit_append]
    change (14+2*e+nu+q)/10=1
    omega
  have hcOne : c=1 := hc.trans hUTailImageReverse
  have hMap40Two : paddedScan (aligned U.tail 0 1) 1 1 2 4=T.tail++[10] := by
    simpa only [hsOne,hrZero,hcOne,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub]
      using hMap40
  have hTTailNe : T.tail≠[] := by
    intro hNil
    have hh := congrArg List.length hMap40Two
    simp only [padded_scan_length,aligned_length,hNil,List.length_append,
      List.length_cons,List.length_nil,Nat.zero_add] at hh
    have hLength : U.tail.length=0 := by omega
    exact hRaw.phase39_tail_nonempty (List.length_eq_zero_iff.mp hLength)
  have hHead40 : (14+2*e+nu+1)%10+2=7+2*e+nu := by omega
  have hDiv40 : (14+2*e+nu+1)/10=1 := by omega
  have hPad40 : (14+2*e+nu+q)%10=4+2*e+nu+q := by omega
  have hFull40 :
      (7+2*e+nu)::paddedScan G 1 1 (4+2*e+nu+q) 4=T.tail++[10] := by
    have hh := hMap40Two
    rw [hUTailImage,padded_scan_cons] at hh
    change ((14+2*e+nu+1)%10+2)::paddedScan G ((14+2*e+nu+1)/10) 1
      ((14+2*e+nu+q)%10) 4=T.tail++[10] at hh
    simpa only [hHead40,hDiv40,hPad40] using hh
  have hTSecond : T.tail.headD 0=7+2*e+nu := by
    obtain ⟨z,D,hTD⟩ := List.exists_cons_of_ne_nil hTTailNe
    have hh := congrArg (fun X : List Nat => X.headD 0) hFull40
    simpa only [hTD,List.cons_append,List.headD_cons] using hh.symm
  have hTTailWord : T.tail=(7+2*e+nu)::T.tail.tail :=
    (head_word T.tail hTTailNe).trans
      (congrArg (fun n : Nat => n::T.tail.tail) hTSecond)
  have hTTailTail : bounded T.tail.tail := fun n hn =>
    hFull.bounded41 n (List.mem_of_mem_tail (List.mem_of_mem_tail hn))
  let theta := exitCarry T.tail.tail.reverse 1
  have hTheta : theta≤1 := exit_bound T.tail.tail.reverse 1 (by decide)
    (fun n hn => hTTailTail n (List.mem_reverse.mp hn))
  have hTCarry : exitCarry T.tail.reverse 1=(7+2*e+nu+theta)/10 := by
    have hh := congrArg (fun X : List Nat => exitCarry X.reverse 1) hTTailWord
    simpa only [List.reverse_cons,exit_append,exitCarry,theta] using hh
  have hOneIff : exitCarry T.tail.reverse 1=1 ↔ e=1 ∧ 1≤nu+theta := by
    constructor
    · intro hd
      have hEq : (7+2*e+nu+theta)/10=1 := hTCarry.symm.trans hd
      omega
    · rintro ⟨heOne,hSumOne⟩
      have hEq : (7+2*e+nu+theta)/10=1 := by omega
      exact hTCarry.trans hEq
  have hStateInput : Terminal16State (T.tail++[10,13]) 2 := by
    simpa only [hsOne,hrZero,Nat.reduceMul,Nat.reduceAdd] using hTailState
  have hStateCons :
      Terminal16State ((7+2*e+nu)::(T.tail.tail++[10,13])) 2 := by
    have hh := hStateInput
    rw [hTTailWord,List.cons_append] at hh
    exact hh
  have hState := terminal16_normal_step (T.tail.tail++[10,13]) 2
    (7+2*e+nu) hStateCons (by omega) (by omega)
  have hSub : 7+2*e+nu-2=5+2*e+nu := by omega
  have hResidual40 : paddedScan G 1 1 (4+2*e+nu+q) 4=T.tail.tail++[10] := by
    have hh := hFull40
    rw [hTTailWord,List.cons_append] at hh
    simpa only [List.tail_cons] using congrArg List.tail hh
  exact {
    earlier := h
    following35_one := hBetaOne
    phase37_second := hZSecond
    following37_bit := he
    following39_bit := hnu
    image40_following_bit := hq
    following41_tail_bit := hTheta
    word39 := h.earlier.word39.trans
      (congrArg (fun X : List Nat => 5::X) hUTailWord)
    image40_tail_word := hUTailImage
    image40_tail_reverse := hUTailImageReverse
    phase40_tail := hMap40Two
    following41_nonempty := hTTailNe
    word41 := h.earlier.word41.trans
      (congrArg (fun X : List Nat => 5::X) hTTailWord)
    phase41_second := hTSecond
    following41_carry := hTCarry
    following41_one_iff := hOneIff
    phase41_tail_state := by simpa only [hSub] using hState
    phase40_residual := hResidual40 }

structure ThirteenOnePositiveFortyFiveData
    (W V P Z U T S L : List Nat) (a : Nat) : Prop where
  earlier : ThirteenOneFortyOneData W V P Z U T S L a
  following41_one : exitCarry T.tail.reverse 1=1
  following37_one : exitCarry Z.tail.tail.reverse 0=1
  actual_positive_sum :
    1≤exitCarry U.tail.tail.reverse 1+exitCarry T.tail.tail.reverse 1
  word39 : U=5::8::U.tail.tail
  word41 : T=5::(9+exitCarry U.tail.tail.reverse 1)::T.tail.tail
  word43 : S=11::5::S.tail.tail
  following43_bit : exitCarry S.tail.tail.reverse 0≤1
  image44_following_bit : exitCarry (aligned S.tail.tail 0 0).reverse 0≤1
  image44_tail_word : aligned S.tail 1 0=
    (11+exitCarry S.tail.tail.reverse 0)::aligned S.tail.tail 0 0
  image44_tail_reverse : exitCarry (aligned S.tail 1 0).reverse 0=1
  phase44_tail : paddedScan (aligned S.tail 1 0) 0 0 4 8=L.tail++[16]
  following45_nonempty : L.tail≠[]
  word45 : L=6::(5+exitCarry S.tail.tail.reverse 0)::L.tail.tail
  phase45_second : L.tail.headD 0=5+exitCarry S.tail.tail.reverse 0
  following45_zero : exitCarry L.tail.reverse 1=0
  phase43_tail_nonempty : S.tail.tail≠[]
  phase45_tail_nonempty : L.tail.tail≠[]
  phase45_tail_state : Terminal16State (L.tail.tail++[16,16])
    (2+exitCarry S.tail.tail.reverse 0)
  phase42_residual : paddedScan (aligned T.tail 0 1) 1 0
    (1+exitCarry (aligned T.tail 0 1).reverse 0) 2=S.tail.tail++[4]
  phase44_residual : paddedScan (aligned S.tail.tail 0 0) 1 0
    (1+exitCarry S.tail.tail.reverse 0+
      exitCarry (aligned S.tail.tail 0 0).reverse 0) 8=L.tail.tail++[16]

  phase43_third_bounds : 1≤S.tail.tail.headD 0 ∧ S.tail.tail.headD 0≤3
  phase43_following_zero : exitCarry S.tail.tail.reverse 0=0
  phase42_second_cut : ∃ g F,
    F=aligned T.tail.tail ((9+exitCarry U.tail.tail.reverse 1)/10) 1 ∧
    g=(9+exitCarry U.tail.tail.reverse 1)%10+
      (9+exitCarry U.tail.tail.reverse 1+exitCarry T.tail.tail.reverse 1)%10 ∧
    bounded F ∧ aligned T.tail 0 1=g::F ∧
    S.tail.tail.headD 0=(g+1)%10+(1+(g+exitCarry F.reverse 0)/10) ∧
    paddedScan F ((g+1)/10) 0 ((g+exitCarry F.reverse 0)%10) 2=
      S.tail.tail.tail++[4]
  word45_fixed : L=6::5::L.tail.tail
  phase45_tail_state_two : Terminal16State (L.tail.tail++[16,16]) 2

/-- In the beta1 arm, actual following41 carry1 forces S second5.
The complete44 map then forces L second5-or6 and its following carry0,
with the full residual and literal [16,16] terminal state retained. -/
theorem phase35_thirteen_one_positive_phase45
    (W V P Z U T S L : List Nat) (a : Nat)
    (h : ThirteenOneFortyOneData W V P Z U T S L a)
    (hOne : exitCarry T.tail.reverse 1=1) :
    ThirteenOnePositiveFortyFiveData W V P Z U T S L a := by
  have hSix := h.earlier.earlier
  have hRaw := hSix.earlier
  have hFull := hRaw.earlier.later.full_data
  let nu := exitCarry U.tail.tail.reverse 1
  let theta := exitCarry T.tail.tail.reverse 1
  have hnu : nu≤1 := h.following39_bit
  have hTheta : theta≤1 := h.following41_tail_bit
  obtain ⟨hEOne,hSum⟩ := h.following41_one_iff.mp hOne
  have hUShape : U=5::8::U.tail.tail := by
    simpa only [hEOne,Nat.reduceAdd] using h.word39
  have hTShape : T=5::(9+exitCarry U.tail.tail.reverse 1)::T.tail.tail := by
    simpa only [hEOne,Nat.reduceMul,Nat.reduceAdd] using h.word41
  have hSShape : S=11::5::S.tail.tail := by
    simpa only [hOne,Nat.reduceAdd] using hSix.word43
  have hSTailWord : S.tail=5::S.tail.tail := by
    simpa only [List.tail_cons] using congrArg List.tail hSShape
  have hSTailTail : bounded S.tail.tail := fun n hn =>
    hFull.bounded43 n (List.mem_of_mem_tail (List.mem_of_mem_tail hn))
  let eta := exitCarry S.tail.tail.reverse 0
  have hEta : eta≤1 := exit_bound S.tail.tail.reverse 0 (by decide)
    (fun n hn => hSTailTail n (List.mem_reverse.mp hn))
  have hTTailWord : T.tail=(9+nu)::T.tail.tail := by
    simpa only [List.tail_cons] using congrArg List.tail hTShape
  let F := aligned T.tail.tail ((9+nu)/10) 1
  let g := (9+nu)%10+(9+nu+theta)%10
  have hTTailImage : aligned T.tail 0 1=g::F := by
    have hh := (congrArg (fun X : List Nat => aligned X 0 1) hTTailWord).trans
      (aligned_cons (9+nu) T.tail.tail 0 1)
    change aligned T.tail 0 1=((9+nu+0)%10+(9+nu+theta)%10)::
      aligned T.tail.tail ((9+nu+0)/10) 1 at hh
    simpa only [Nat.add_zero,g,F] using hh
  have hWholeTImage : aligned T 0 1=11::aligned T.tail 0 1 := by
    simpa only [hOne,Nat.reduceAdd] using hSix.image42_word
  have hTTailImageBound : bounded (aligned T.tail 0 1) := fun n hn =>
    hFull.image42_bounded n
      (by rw [hWholeTImage]; exact List.mem_cons_of_mem 11 hn)
  have hF : bounded F := fun n hn =>
    hTTailImageBound n (by rw [hTTailImage]; exact List.mem_cons_of_mem g hn)
  let rho := exitCarry F.reverse 0
  have hRho : rho≤1 := exit_bound F.reverse 0 (by decide)
    (fun n hn => hF n (List.mem_reverse.mp hn))
  have hTTailImageReverse :
      exitCarry (aligned T.tail 0 1).reverse 0=(g+rho)/10 := by
    have hh := congrArg (fun X : List Nat => exitCarry X.reverse 0) hTTailImage
    simpa only [List.reverse_cons,exit_append,exitCarry,rho] using hh
  let b := (g+1)%10+(1+(g+rho)/10)
  have hHeadBounds : 1≤b ∧ b≤3 :=
    positive_second42_bounds nu theta rho g hnu hTheta hRho hSum rfl
  have hbLow : 1≤b := hHeadBounds.1
  have hbHigh : b≤3 := hHeadBounds.2
  have hFull42 :
      b::paddedScan F ((g+1)/10) 0 ((g+rho)%10) 2=S.tail.tail++[4] := by
    have hh := hSix.phase42_residual
    rw [hOne,hTTailImageReverse,hTTailImage,padded_scan_cons] at hh
    change b::paddedScan F ((g+1)/10) 0 ((g+rho)%10) 2=S.tail.tail++[4] at hh
    exact hh
  have hBNe : S.tail.tail≠[] := by
    intro hNil
    have hh := congrArg (fun X : List Nat => X.headD 0) hFull42
    have hBad : b=4 := by
      simpa only [hNil,List.nil_append,List.headD_cons] using hh
    omega
  have hBHead : S.tail.tail.headD 0=b := by
    obtain ⟨y,B,hSB⟩ := List.exists_cons_of_ne_nil hBNe
    have hh := congrArg (fun X : List Nat => X.headD 0) hFull42
    simpa only [hSB,List.cons_append,List.headD_cons] using hh.symm
  have hBWord : S.tail.tail=b::S.tail.tail.tail :=
    (head_word S.tail.tail hBNe).trans
      (congrArg (fun n : Nat => n::S.tail.tail.tail) hBHead)
  have hSThirdTail : bounded S.tail.tail.tail := fun n hn =>
    hSTailTail n (List.mem_of_mem_tail hn)
  let sigma := exitCarry S.tail.tail.tail.reverse 0
  have hSigma : sigma≤1 := exit_bound S.tail.tail.tail.reverse 0 (by decide)
    (fun n hn => hSThirdTail n (List.mem_reverse.mp hn))
  have hEtaZero : eta=0 := by
    change exitCarry S.tail.tail.reverse 0=0
    rw [hBWord,List.reverse_cons,exit_append]
    change (b+sigma)/10=0
    omega
  have hResidual42 :
      paddedScan F ((g+1)/10) 0 ((g+rho)%10) 2=S.tail.tail.tail++[4] := by
    have hh := hFull42
    rw [hBWord,List.cons_append] at hh
    simpa only [List.tail_cons] using congrArg List.tail hh
  let H := aligned S.tail.tail 0 0
  have hModFive : (5+eta)%10=5+eta := by omega
  have hSumFive : 6+(5+eta)=11+eta := by omega
  have hSTailImage : aligned S.tail 1 0=(11+eta)::H := by
    have hh := (congrArg (fun X : List Nat => aligned X 1 0) hSTailWord).trans
      (aligned_cons 5 S.tail.tail 1 0)
    change aligned S.tail 1 0=((5+1)%10+(5+eta)%10)::
      aligned S.tail.tail ((5+1)/10) 0 at hh
    simpa only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,hModFive,hSumFive,H]
      using hh
  have hSTailImageBound : bounded (aligned S.tail 1 0) := fun n hn =>
    hFull.image44_bounded n
      (by rw [hSix.image44_word]; exact List.mem_cons_of_mem 3 hn)
  have hH : bounded H := fun n hn =>
    hSTailImageBound n
      (by rw [hSTailImage]; exact List.mem_cons_of_mem (11+eta) hn)
  let z := exitCarry H.reverse 0
  have hz : z≤1 := exit_bound H.reverse 0 (by decide)
    (fun n hn => hH n (List.mem_reverse.mp hn))
  have hSTailImageReverse : exitCarry (aligned S.tail 1 0).reverse 0=1 := by
    rw [hSTailImage,List.reverse_cons,exit_append]
    change (11+eta+z)/10=1
    omega
  have hMap44Four : paddedScan (aligned S.tail 1 0) 0 0 4 8=L.tail++[16] := by
    simpa only [hSTailImageReverse,Nat.reduceAdd] using hSix.phase44_residual
  have hHead44 : (11+eta+0)%10+4=5+eta := by omega
  have hDiv44 : (11+eta+0)/10=1 := by omega
  have hPad44 : (11+eta+z)%10=1+eta+z := by omega
  have hFull44 :
      (5+eta)::paddedScan H 1 0 (1+eta+z) 8=L.tail++[16] := by
    have hh := hMap44Four
    rw [hSTailImage,padded_scan_cons] at hh
    change ((11+eta+0)%10+4)::paddedScan H ((11+eta+0)/10) 0
      ((11+eta+z)%10) 8=L.tail++[16] at hh
    simpa only [hHead44,hDiv44,hPad44] using hh
  have hLTailNe : L.tail≠[] := by
    intro hNil
    have hh := congrArg (fun X : List Nat => X.headD 0) hFull44
    have hBad : 5+eta=16 := by
      simpa only [hNil,List.nil_append,List.headD_cons] using hh
    omega
  have hLSecond : L.tail.headD 0=5+eta := by
    obtain ⟨ell,R,hLR⟩ := List.exists_cons_of_ne_nil hLTailNe
    have hh := congrArg (fun X : List Nat => X.headD 0) hFull44
    simpa only [hLR,List.cons_append,List.headD_cons] using hh.symm
  have hLTailWord : L.tail=(5+eta)::L.tail.tail :=
    (head_word L.tail hLTailNe).trans
      (congrArg (fun n : Nat => n::L.tail.tail) hLSecond)
  have hLTailTail : bounded L.tail.tail := fun n hn =>
    hFull.bounded45 n (List.mem_of_mem_tail (List.mem_of_mem_tail hn))
  let chi := exitCarry L.tail.tail.reverse 1
  have hChi : chi≤1 := exit_bound L.tail.tail.reverse 1 (by decide)
    (fun n hn => hLTailTail n (List.mem_reverse.mp hn))
  have hLReverse : exitCarry L.tail.reverse 1=0 := by
    rw [hLTailWord,List.reverse_cons,exit_append]
    change (5+eta+chi)/10=0
    omega
  have hResidual44 : paddedScan H 1 0 (1+eta+z) 8=L.tail.tail++[16] := by
    have hh := hFull44
    rw [hLTailWord,List.cons_append] at hh
    simpa only [List.tail_cons] using congrArg List.tail hh
  have hSTailTailNe : S.tail.tail≠[] := hBNe
  have hLTailTailNe : L.tail.tail≠[] := by
    intro hNil
    have hh := congrArg List.length hResidual44
    simp only [padded_scan_length,H,aligned_length,hNil,List.length_append,
      List.length_cons,List.length_nil,Nat.zero_add] at hh
    have hLength : S.tail.tail.length=0 := by omega
    exact hSTailTailNe (List.length_eq_zero_iff.mp hLength)
  have hState := padded_terminal16_state H (L.tail.tail++[16]) 1 0
    (1+eta+z) 8 (2+eta) hH (by decide) (by decide) (by decide)
    (by change 1+eta+z+1=2+eta+z; omega) hResidual44.symm
  have hStateFinal : Terminal16State (L.tail.tail++[16,16]) (2+eta) := by
    simpa only [Nat.reduceAdd,List.append_assoc,List.cons_append,List.nil_append]
      using hState
  exact {
    earlier := h
    following41_one := hOne
    following37_one := hEOne
    actual_positive_sum := hSum
    word39 := hUShape
    word41 := hTShape
    word43 := hSShape
    following43_bit := hEta
    image44_following_bit := hz
    image44_tail_word := hSTailImage
    image44_tail_reverse := hSTailImageReverse
    phase44_tail := hMap44Four
    following45_nonempty := hLTailNe
    word45 := hSix.word45.trans (congrArg (fun X : List Nat => 6::X) hLTailWord)
    phase45_second := hLSecond
    following45_zero := hLReverse
    phase43_tail_nonempty := hSTailTailNe
    phase45_tail_nonempty := hLTailTailNe
    phase45_tail_state := hStateFinal
    phase42_residual := by
      simpa only [hOne] using hSix.phase42_residual
    phase44_residual := hResidual44
    phase43_third_bounds := by simpa only [hBHead] using hHeadBounds
    phase43_following_zero := hEtaZero
    phase42_second_cut := ⟨g,F,rfl,rfl,hF,hTTailImage,hBHead,hResidual42⟩
    word45_fixed := by
      simpa only [hEtaZero,Nat.reduceAdd] using
        hSix.word45.trans (congrArg (fun X : List Nat => 6::X) hLTailWord)
    phase45_tail_state_two := by
      simpa only [hEtaZero,Nat.reduceAdd] using hStateFinal }

end B581DThirteenOneFortyFiveCut
end UniformCapLeftTailDynamics
#print axioms UniformCapLeftTailDynamics.B581DThirteenOneFortyFiveCut.phase35_thirteen_one_phase41
#print axioms UniformCapLeftTailDynamics.B581DThirteenOneFortyFiveCut.phase35_thirteen_one_positive_phase45
