import P196.UniformCapLeftTailDynamics.RootEightB581DHeadTenPositiveZeroPredecessor

/-! Complete positive/zero coupling through phase44.
The SAME retained record already forces phase45 head6. The phase35
second13 specialization additionally preserves its exact phase36/38
correlation. No new following-port or original-caller guard is assumed.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse PhaseThirtyNinePrefixFilters
open B581DHeadTenPositiveZeroPredecessor
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581DPositiveZeroFortyFiveSix

private theorem head_word (X : List Nat) (hX : X≠[]) :
    X=X.headD 0::X.tail := by
  cases X with
  | nil => exact False.elim (hX rfl)
  | cons x A => rfl

structure PositiveZeroFortyFiveSixData
    (W V P Z U T S L : List Nat) (a : Nat) : Prop where
  earlier : PositiveZeroPredecessorData W V P Z U T S L a
  word39 : U=5::U.tail
  word41 : T=5::T.tail
  following41_bit : exitCarry T.tail.reverse 1≤1
  image42_word : aligned T 0 1=
    (10+exitCarry T.tail.reverse 1)::aligned T.tail 0 1
  image42_reverse : exitCarry (aligned T 0 1).reverse 0=1
  following43_nonempty : S.tail≠[]
  word43 : S=11::(4+exitCarry T.tail.reverse 1)::S.tail.tail
  following43_reverse : exitCarry S.tail.reverse 0=0
  image44_word : aligned S 1 0=3::aligned S.tail 1 0
  image44_reverse : exitCarry (aligned S 1 0).reverse 0=0
  word45 : L=6::L.tail
  phase45_head : L.headD 0=6
  phase42_residual : paddedScan (aligned T.tail 0 1) 1 0
    (exitCarry T.tail.reverse 1+exitCarry (aligned T.tail 0 1).reverse 0) 2=
      S.tail.tail++[4]
  phase44_residual : paddedScan (aligned S.tail 1 0) 0 0
    (3+exitCarry (aligned S.tail 1 0).reverse 0) 8=L.tail++[16]

/-- The complete positive/zero arm forces the phase45 head6.
The phase35 second13 premise is unnecessary for this consequence. -/
theorem positive_zero_phase45_six
    (W V P Z U T S L : List Nat) (a : Nat)
    (h : PositiveZeroPredecessorData W V P Z U T S L a) :
    PositiveZeroFortyFiveSixData W V P Z U T S L a := by
  have hFull := h.earlier.later.full_data
  rcases h.earlier.later.literal_cut with
    ⟨s,r,v,c,k,hs,hr,hv,hc,hk,hsBit,hrBit,hvBit,hcBit,hkBit,
      hSum,hCases,hZWord,hUWord,hTWord,hSWord,hZImage,hZImageReverse,
      hUImage,hUImageReverse,hPrefixReverse,hMap38,hMap40,hMap42,
      hTState,hTailState⟩
  have hsOne : s=1 := hs.trans h.phase37_tail_reverse
  have hrZero : r=0 := hr.trans h.phase39_tail_reverse
  have hUFive : U=5::U.tail := by
    simpa only [hsOne,Nat.reduceAdd] using hUWord
  have hTFive : T=5::T.tail := by
    simpa only [hsOne,hrZero,Nat.reduceMul,Nat.reduceAdd] using hTWord
  let d := exitCarry T.tail.reverse 1
  have hTTail : bounded T.tail := fun n hn =>
    hFull.bounded41 n (List.mem_of_mem_tail hn)
  have hd : d≤1 := exit_bound T.tail.reverse 1 (by decide)
    (fun n hn => hTTail n (List.mem_reverse.mp hn))
  let K := aligned T.tail 0 1
  have hModFive : (5+d)%10=5+d := by omega
  have hSumFive : 5+(5+d)=10+d := by omega
  have hImageT : aligned T 0 1=(10+d)::K := by
    have hh := (congrArg (fun X : List Nat => aligned X 0 1) hTFive).trans
      (aligned_cons 5 T.tail 0 1)
    change aligned T 0 1=((5+0)%10+(5+d)%10)::
      aligned T.tail ((5+0)/10) 1 at hh
    simpa only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,hModFive,hSumFive,K]
      using hh
  have hK : bounded K := fun n hn =>
    hFull.image42_bounded n
      (by rw [hImageT]; exact List.mem_cons_of_mem (10+d) hn)
  let q := exitCarry K.reverse 0
  have hq : q≤1 := exit_bound K.reverse 0 (by decide)
    (fun n hn => hK n (List.mem_reverse.mp hn))
  have hImageTReverse : exitCarry (aligned T 0 1).reverse 0=1 := by
    rw [hImageT,List.reverse_cons,exit_append]
    change (10+d+q)/10=1
    omega
  have hkOne : k=1 := hk.trans hImageTReverse
  have hMap42Three : paddedScan (aligned T 0 1) 1 0 3 2=S.tail++[4] := by
    simpa only [hkOne,Nat.reduceAdd] using hMap42
  have hSTailNe : S.tail≠[] := by
    intro hNil
    have hh := congrArg List.length hMap42Three
    simp only [padded_scan_length,aligned_length,hNil,List.length_append,
      List.length_cons,List.length_nil,Nat.add_zero] at hh
    have hLength : T.length=0 := by omega
    exact hFull.nonempty41 (List.length_eq_zero_iff.mp hLength)
  have hHead42 : (10+d+1)%10+3=4+d := by omega
  have hDiv42 : (10+d+1)/10=1 := by omega
  have hPad42 : (10+d+q)%10=d+q := by omega
  have hFull42 : (4+d)::paddedScan K 1 0 (d+q) 2=S.tail++[4] := by
    have hh := hMap42Three
    rw [hImageT,padded_scan_cons] at hh
    change ((10+d+1)%10+3)::paddedScan K ((10+d+1)/10) 0
      ((10+d+q)%10) 2=S.tail++[4] at hh
    simpa only [hHead42,hDiv42,hPad42] using hh
  have hSHead : S.tail.headD 0=4+d := by
    obtain ⟨z,D,hSD⟩ := List.exists_cons_of_ne_nil hSTailNe
    have hh := congrArg (fun X : List Nat => X.headD 0) hFull42
    simpa only [hSD,List.cons_append,List.headD_cons] using hh.symm
  have hSTailWord : S.tail=(4+d)::S.tail.tail :=
    (head_word S.tail hSTailNe).trans
      (congrArg (fun n : Nat => n::S.tail.tail) hSHead)
  have hSTailTail : bounded S.tail.tail := fun n hn =>
    hFull.bounded43 n (List.mem_of_mem_tail (List.mem_of_mem_tail hn))
  let eta := exitCarry S.tail.tail.reverse 0
  have hEta : eta≤1 := exit_bound S.tail.tail.reverse 0 (by decide)
    (fun n hn => hSTailTail n (List.mem_reverse.mp hn))
  have hSReverse : exitCarry S.tail.reverse 0=0 := by
    rw [hSTailWord,List.reverse_cons,exit_append]
    change (4+d+eta)/10=0
    omega
  have hSShape : S=11::(4+d)::S.tail.tail :=
    hSWord.trans (congrArg (fun X : List Nat => 11::X) hSTailWord)
  let J := aligned S.tail 1 0
  have hImageS : aligned S 1 0=3::J := by
    have hh := (congrArg (fun X : List Nat => aligned X 1 0) hSWord).trans
      (aligned_cons 11 S.tail 1 0)
    simpa only [hSReverse,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,J] using hh
  have hJ : bounded J := fun n hn =>
    hFull.image44_bounded n
      (by rw [hImageS]; exact List.mem_cons_of_mem 3 hn)
  let u := exitCarry J.reverse 0
  have hu : u≤1 := exit_bound J.reverse 0 (by decide)
    (fun n hn => hJ n (List.mem_reverse.mp hn))
  have hImageSReverse : exitCarry (aligned S 1 0).reverse 0=0 := by
    rw [hImageS,List.reverse_cons,exit_append]
    change (3+u)/10=0
    omega
  have hPad44 : (3+u)%10=3+u := by omega
  have hFull44 : 6::paddedScan J 0 0 (3+u) 8=L++[16] := by
    have hh := hFull.map44
    rw [hImageSReverse,hImageS,padded_scan_cons] at hh
    change ((3+0)%10+(3+0))::paddedScan J ((3+0)/10) 0
      ((3+u)%10) 8=L++[16] at hh
    simpa only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,hPad44] using hh
  have hLHead : L.headD 0=6 := by
    obtain ⟨ell,R,hLR⟩ := List.exists_cons_of_ne_nil hFull.nonempty45
    have hh := congrArg (fun X : List Nat => X.headD 0) hFull44
    simpa only [hLR,List.cons_append,List.headD_cons] using hh.symm
  have hLWord : L=6::L.tail :=
    (head_word L hFull.nonempty45).trans
      (congrArg (fun n : Nat => n::L.tail) hLHead)
  have hResidual42 : paddedScan K 1 0 (d+q) 2=S.tail.tail++[4] := by
    have hh := hFull42
    rw [hSTailWord,List.cons_append] at hh
    simpa only [List.tail_cons] using congrArg List.tail hh
  have hResidual44 : paddedScan J 0 0 (3+u) 8=L.tail++[16] := by
    have hh := hFull44
    rw [hLWord,List.cons_append] at hh
    simpa only [List.tail_cons] using congrArg List.tail hh
  exact {
    earlier := h
    word39 := hUFive
    word41 := hTFive
    following41_bit := hd
    image42_word := hImageT
    image42_reverse := hImageTReverse
    following43_nonempty := hSTailNe
    word43 := hSShape
    following43_reverse := hSReverse
    image44_word := hImageS
    image44_reverse := hImageSReverse
    word45 := hLWord
    phase45_head := hLHead
    phase42_residual := hResidual42
    phase44_residual := hResidual44 }

structure ThirteenFortyFiveSixData
    (W V P Z U T S L : List Nat) (a : Nat) : Prop where
  earlier : PositiveZeroFortyFiveSixData W V P Z U T S L a
  phase35_second : P.tail.headD 0=13
  following35_bit : exitCarry P.tail.tail.reverse 1≤1
  following37_bit : exitCarry Z.tail.tail.reverse 0≤1
  phase37_second : Z.tail.headD 0=11+exitCarry P.tail.tail.reverse 1
  phase39_second : U.tail.headD 0=
    5+2*exitCarry P.tail.tail.reverse 1+exitCarry Z.tail.tail.reverse 0
  image36_word : aligned P.tail 1 1=
    (7+exitCarry P.tail.tail.reverse 1)::aligned P.tail.tail 1 1
  image36_reverse : exitCarry (aligned P.tail 1 1).reverse 0=0
  image38_word : aligned Z.tail 1 0=
    (3+2*exitCarry P.tail.tail.reverse 1+exitCarry Z.tail.tail.reverse 0)::
      aligned Z.tail.tail 1 0
  image38_reverse : exitCarry (aligned Z.tail 1 0).reverse 0=0
  phase36_residual : paddedScan (aligned P.tail.tail 1 1) 0 0
    (7+exitCarry P.tail.tail.reverse 1+
      exitCarry (aligned P.tail.tail 1 1).reverse 0) 2=Z.tail.tail++[4]
  phase38_residual : phase38Scan (aligned Z.tail.tail 1 0) 0
    (3+2*exitCarry P.tail.tail.reverse 1+exitCarry Z.tail.tail.reverse 0+
      exitCarry (aligned Z.tail.tail 1 0).reverse 0)=U.tail.tail

/-- The second13 row retains its exact phase36/38 correlation together
with the full phase42/44 head6 consequence. All ports are actual word ports. -/
theorem phase35_thirteen_phase45_six
    (W V P Z U T S L : List Nat) (a : Nat)
    (h : PositiveZeroPredecessorData W V P Z U T S L a)
    (hThirteen : P.tail.headD 0=13) :
    ThirteenFortyFiveSixData W V P Z U T S L a := by
  have hAll := positive_zero_phase45_six W V P Z U T S L a h
  rcases h.phase36_cut with
    ⟨beta,q,g,hBeta,hq,hBetaBit,hqBit,hgLow,hgHigh,hg,
      hGBounded,hImageP,hZHead,hMap36⟩
  rcases h.phase38_cut with
    ⟨e,u,j,hE,hu,hEBit,huBit,hj,hJBounded,hImageZ,hUHead,hMap38⟩
  have hMod13 : (13+beta)%10=3+beta := by omega
  have hSum13 : 4+(3+beta)=7+beta := by omega
  have hG : g=7+beta := by
    simpa only [hThirteen,Nat.reduceAdd,Nat.reduceMod,hMod13,hSum13] using hg
  have hGDiv : (g+q)/10=0 := by omega
  have hZSecond : Z.tail.headD 0=11+beta := by omega
  have hLeft : (11+beta+1)%10=2+beta := by omega
  have hRight : (11+beta+e)%10=1+beta+e := by omega
  have hSum : (2+beta)+(1+beta+e)=3+2*beta+e := by omega
  have hJ : j=3+2*beta+e := by
    simpa only [hZSecond,hLeft,hRight,hSum] using hj
  have hJMod : j%10=j := by omega
  have hJDiv : j/10=0 := by omega
  have hJReverse : (j+u)/10=0 := by omega
  have hUSecond : U.tail.headD 0=5+2*beta+e := by omega
  have hPImageZero : exitCarry (aligned P.tail 1 1).reverse 0=0 := by
    rw [hImageP,List.reverse_cons,exit_append]
    change (g+exitCarry (aligned P.tail.tail 1 1).reverse 0)/10=0
    simpa only [hq] using hGDiv
  have hZImageZero : exitCarry (aligned Z.tail 1 0).reverse 0=0 := by
    rw [hImageZ,List.reverse_cons,exit_append]
    change (j+exitCarry (aligned Z.tail.tail 1 0).reverse 0)/10=0
    simpa only [hu] using hJReverse
  have hPad36 : (g+q)%10=7+beta+q := by omega
  have hPad38 : (j+u)%10=3+2*beta+e+u := by omega
  exact {
    earlier := hAll
    phase35_second := hThirteen
    following35_bit := by simpa only [hBeta] using hBetaBit
    following37_bit := by simpa only [hE] using hEBit
    phase37_second := by simpa only [hBeta] using hZSecond
    phase39_second := by simpa only [hBeta,hE] using hUSecond
    image36_word := by simpa only [hG,hBeta] using hImageP
    image36_reverse := hPImageZero
    image38_word := by simpa only [hJ,hBeta,hE] using hImageZ
    image38_reverse := hZImageZero
    phase36_residual := by
      have hh := hMap36
      rw [hPad36] at hh
      simpa only [hBeta,hq] using hh
    phase38_residual := by
      have hh := hMap38
      rw [hJDiv,hPad38] at hh
      simpa only [hBeta,hE,hu] using hh }

end B581DPositiveZeroFortyFiveSix
end UniformCapLeftTailDynamics
#print axioms UniformCapLeftTailDynamics.B581DPositiveZeroFortyFiveSix.positive_zero_phase45_six
#print axioms UniformCapLeftTailDynamics.B581DPositiveZeroFortyFiveSix.phase35_thirteen_phase45_six
