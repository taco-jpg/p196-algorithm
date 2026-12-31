import P196.UniformCapLeftTailDynamics.RootEightB581DPositiveZeroFortyFiveSix

/-! The second13 / following-zero specialization on the SAME positive/zero
record. The full phase40 map forces a small second coefficient at phase41,
so its actual reverse-inlet1 carry is zero and phase43 has prefix[11,4].
All earlier maps and the phase45 head6 consequence remain retained.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse PhaseThirtyNinePrefixFilters
open B581DPositiveZeroFortyFiveSix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581DThirteenZeroFortyOneCut

private theorem head_word (X : List Nat) (hX : X≠[]) :
    X=X.headD 0::X.tail := by
  cases X with
  | nil => exact False.elim (hX rfl)
  | cons x A => rfl

structure ThirteenZeroFortyOneData
    (W V P Z U T S L : List Nat) (a : Nat) : Prop where
  earlier : ThirteenFortyFiveSixData W V P Z U T S L a
  following35_zero : exitCarry P.tail.tail.reverse 1=0
  phase37_second : Z.tail.headD 0=11
  following37_bit : exitCarry Z.tail.tail.reverse 0≤1
  following39_bit : exitCarry U.tail.tail.reverse 1≤1
  image40_following_bit : exitCarry (aligned U.tail.tail 0 1).reverse 1≤1
  word39 : U=5::(5+exitCarry Z.tail.tail.reverse 0)::U.tail.tail
  image40_tail_word : aligned U.tail 0 1=
    (10+2*exitCarry Z.tail.tail.reverse 0+exitCarry U.tail.tail.reverse 1)::
      aligned U.tail.tail 0 1
  image40_tail_reverse : exitCarry (aligned U.tail 0 1).reverse 1=1
  phase40_tail : paddedScan (aligned U.tail 0 1) 1 1 2 4=T.tail++[10]
  following41_nonempty : T.tail≠[]
  word41 : T=5::
    (3+2*exitCarry Z.tail.tail.reverse 0+exitCarry U.tail.tail.reverse 1)::
      T.tail.tail
  phase41_second : T.tail.headD 0=
    3+2*exitCarry Z.tail.tail.reverse 0+exitCarry U.tail.tail.reverse 1
  following41_zero : exitCarry T.tail.reverse 1=0
  word43 : S=11::4::S.tail.tail
  phase43_second : S.tail.headD 0=4
  phase36_residual : paddedScan (aligned P.tail.tail 1 1) 0 0
    (7+exitCarry (aligned P.tail.tail 1 1).reverse 0) 2=Z.tail.tail++[4]
  phase38_residual : phase38Scan (aligned Z.tail.tail 1 0) 0
    (3+exitCarry Z.tail.tail.reverse 0+
      exitCarry (aligned Z.tail.tail 1 0).reverse 0)=U.tail.tail
  phase40_residual : paddedScan (aligned U.tail.tail 0 1) 1 1
    (2*exitCarry Z.tail.tail.reverse 0+exitCarry U.tail.tail.reverse 1+
      exitCarry (aligned U.tail.tail 0 1).reverse 1) 4=T.tail.tail++[10]
  phase42_residual : paddedScan (aligned T.tail 0 1) 1 0
    (exitCarry (aligned T.tail 0 1).reverse 0) 2=S.tail.tail++[4]

/-- The actual phase35 following carry zero fixes the phase41 following
carry zero and phase43 second4; all complete predecessor records remain. -/
theorem phase35_thirteen_zero_phase41_phase43
    (W V P Z U T S L : List Nat) (a : Nat)
    (h : ThirteenFortyFiveSixData W V P Z U T S L a)
    (hBetaZero : exitCarry P.tail.tail.reverse 1=0) :
    ThirteenZeroFortyOneData W V P Z U T S L a := by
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
  have hZSecond : Z.tail.headD 0=11 := by
    simpa only [hBetaZero,Nat.add_zero] using h.phase37_second
  have hUSecond : U.tail.headD 0=5+e := by
    simpa only [hBetaZero,Nat.mul_zero,Nat.add_zero,e] using h.phase39_second
  have hUTailWord : U.tail=(5+e)::U.tail.tail :=
    (head_word U.tail hRaw.phase39_tail_nonempty).trans
      (congrArg (fun n : Nat => n::U.tail.tail) hUSecond)
  let G := aligned U.tail.tail 0 1
  have hForwardU : (5+e+0)/10=0 := by omega
  have hLeftU : (5+e+0)%10=5+e := by omega
  have hRightU : (5+e+nu)%10=5+e+nu := by omega
  have hSumU : (5+e)+(5+e+nu)=10+2*e+nu := by omega
  have hUTailImage : aligned U.tail 0 1=(10+2*e+nu)::G := by
    have hh := (congrArg (fun X : List Nat => aligned X 0 1) hUTailWord).trans
      (aligned_cons (5+e) U.tail.tail 0 1)
    change aligned U.tail 0 1=((5+e+0)%10+(5+e+nu)%10)::
      aligned U.tail.tail ((5+e+0)/10) 1 at hh
    simpa only [hForwardU,hLeftU,hRightU,hSumU,G] using hh
  have hWholeImage : aligned U 1 1=11::aligned U.tail 0 1 := by
    simpa only [hsOne,hrZero,Nat.reduceMul,Nat.reduceAdd] using hUImage
  have hUTailImageBound : bounded (aligned U.tail 0 1) := fun n hn =>
    hFull.image40_bounded n
      (by rw [hWholeImage]; exact List.mem_cons_of_mem 11 hn)
  have hG : bounded G := fun n hn =>
    hUTailImageBound n
      (by rw [hUTailImage]; exact List.mem_cons_of_mem (10+2*e+nu) hn)
  let q := exitCarry G.reverse 1
  have hq : q≤1 := exit_bound G.reverse 1 (by decide)
    (fun n hn => hG n (List.mem_reverse.mp hn))
  have hUTailImageReverse : exitCarry (aligned U.tail 0 1).reverse 1=1 := by
    rw [hUTailImage,List.reverse_cons,exit_append]
    change (10+2*e+nu+q)/10=1
    omega
  have hcOne : c=1 := hc.trans hUTailImageReverse
  have hMap40Two : paddedScan (aligned U.tail 0 1) 1 1 2 4=T.tail++[10] := by
    simpa only [hsOne,hrZero,hcOne,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub]
      using hMap40
  have hHead40 : (10+2*e+nu+1)%10+2=3+2*e+nu := by omega
  have hDiv40 : (10+2*e+nu+1)/10=1 := by omega
  have hPad40 : (10+2*e+nu+q)%10=2*e+nu+q := by omega
  have hFull40 :
      (3+2*e+nu)::paddedScan G 1 1 (2*e+nu+q) 4=T.tail++[10] := by
    have hh := hMap40Two
    rw [hUTailImage,padded_scan_cons] at hh
    change ((10+2*e+nu+1)%10+2)::paddedScan G ((10+2*e+nu+1)/10) 1
      ((10+2*e+nu+q)%10) 4=T.tail++[10] at hh
    simpa only [hHead40,hDiv40,hPad40] using hh
  have hTTailNe : T.tail≠[] := by
    intro hNil
    have hh := congrArg (fun X : List Nat => X.headD 0) hFull40
    have hBad : 3+2*e+nu=10 := by
      simpa only [hNil,List.nil_append,List.headD_cons] using hh
    omega
  have hTSecond : T.tail.headD 0=3+2*e+nu := by
    obtain ⟨z,D,hTD⟩ := List.exists_cons_of_ne_nil hTTailNe
    have hh := congrArg (fun X : List Nat => X.headD 0) hFull40
    simpa only [hTD,List.cons_append,List.headD_cons] using hh.symm
  have hTTailWord : T.tail=(3+2*e+nu)::T.tail.tail :=
    (head_word T.tail hTTailNe).trans
      (congrArg (fun n : Nat => n::T.tail.tail) hTSecond)
  have hTTailTail : bounded T.tail.tail := fun n hn =>
    hFull.bounded41 n (List.mem_of_mem_tail (List.mem_of_mem_tail hn))
  let eta := exitCarry T.tail.tail.reverse 1
  have hEta : eta≤1 := exit_bound T.tail.tail.reverse 1 (by decide)
    (fun n hn => hTTailTail n (List.mem_reverse.mp hn))
  have hTReverse : exitCarry T.tail.reverse 1=0 := by
    rw [hTTailWord,List.reverse_cons,exit_append]
    change (3+2*e+nu+eta)/10=0
    omega
  have hTShape : T=5::(3+2*e+nu)::T.tail.tail :=
    h.earlier.word41.trans (congrArg (fun X : List Nat => 5::X) hTTailWord)
  have hSShape : S=11::4::S.tail.tail := by
    simpa only [hTReverse,Nat.reduceAdd] using h.earlier.word43
  have hSSecond : S.tail.headD 0=4 := by
    simpa only [List.tail_cons,List.headD_cons] using
      congrArg (fun X : List Nat => X.tail.headD 0) hSShape
  have hResidual40 : paddedScan G 1 1 (2*e+nu+q) 4=T.tail.tail++[10] := by
    have hh := hFull40
    rw [hTTailWord,List.cons_append] at hh
    simpa only [List.tail_cons] using congrArg List.tail hh
  exact {
    earlier := h
    following35_zero := hBetaZero
    phase37_second := hZSecond
    following37_bit := he
    following39_bit := hnu
    image40_following_bit := hq
    word39 := h.earlier.word39.trans
      (congrArg (fun X : List Nat => 5::X) hUTailWord)
    image40_tail_word := hUTailImage
    image40_tail_reverse := hUTailImageReverse
    phase40_tail := hMap40Two
    following41_nonempty := hTTailNe
    word41 := hTShape
    phase41_second := hTSecond
    following41_zero := hTReverse
    word43 := hSShape
    phase43_second := hSSecond
    phase36_residual := by
      simpa only [hBetaZero,Nat.add_zero] using h.phase36_residual
    phase38_residual := by
      simpa only [hBetaZero,Nat.mul_zero,Nat.add_zero] using h.phase38_residual
    phase40_residual := hResidual40
    phase42_residual := by
      simpa only [hTReverse,Nat.zero_add] using h.earlier.phase42_residual }

end B581DThirteenZeroFortyOneCut
end UniformCapLeftTailDynamics
#print axioms UniformCapLeftTailDynamics.B581DThirteenZeroFortyOneCut.phase35_thirteen_zero_phase41_phase43
