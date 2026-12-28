import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyTwoFortyNineSevenOneThreeCellRows

/-! The minimal three-cell alternatives belong to the SAME actual words.
Q45 identifies the late suffix and its head parameter. The two complete
terminal-pad maps are retained, and the full previous physical return
is returned unchanged. SOURCE_ONLY_UNCOMPILED. -/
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
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFortyTwoFortyNineSevenOneThreeCellActual

private theorem six_prefix_length
    (A : List Nat) (a b c d e f : Nat)
    (h : (a::b::c::d::e::f::A).length=9) : A.length=3 := by
  simp only [List.length_cons] at h
  omega

private theorem take_padded_prefix
    (A : List Nat) (p n : Nat) (hA : A.length=n) :
    (A++[p]).take n=A := by
  have h := List.take_append (l₁:=A) (l₂:=[p]) 0
  simpa only [Nat.add_zero,List.take_zero,List.append_nil,hA] using h

private theorem singleton_prefix_pair_rows
    (R A : List Nat) (b a m : Nat)
    (hR : R=A++[b,a]) (hLen : R.length=3)
    (hRows : SevenOneTailPairRows b a (exitCarry A 1) m) :
    SevenOneTailPairRows (R.tail.headD 0) (R.tail.tail.headD 0)
      (exitCarry [R.headD 0] 1) m := by
  have hA : A.length=1 := by
    have hh := congrArg List.length hR
    simp only [List.length_append,List.length_cons,List.length_nil,hLen] at hh
    clear hR hLen hRows
    omega
  cases A with
  | nil =>
    simp only [List.length_nil] at hA
    exact Nat.noConfusion hA
  | cons v V =>
    cases V with
    | nil =>
      simpa only [hR,List.cons_append,List.nil_append,List.tail_cons,
        List.headD_cons] using hRows
    | cons x X =>
      clear hR hLen hRows
      simp only [List.length_cons] at hA
      omega

/-- The same Q45 equality identifies both the late suffix and w before
any canonical finite-state row is used. All complete parent predicates
are preserved in the result. -/
theorem seven_one_actual_three_cell_rows
    (Q : Nat → List Nat) (W : List Nat)
    (hCurrent : SevenOneFortyFiveFollowingBounds Q W)
    (hTen : (Q 37).tail.tail.tail.tail.tail.headD 0=10)
    (hLate : SevenOneFortyNineWords Q)
    (hLastQ : (Q 45).getLastD 0=9 ∨ (Q 45).getLastD 0=12 ∨
      (Q 45).getLastD 0=14 ∨ (Q 45).getLastD 0=16)
    (hLenQ : (Q 43).length=9) :
    SevenOneFortyFiveFollowingBounds Q W ∧ SevenOneFortyNineWords Q ∧
      ThreeCellLateRows [Q 43,Q 44,Q 45,Q 46,Q 47,Q 48,Q 49] := by
  have hCurrentSaved := hCurrent
  have hLateSaved := hLate
  obtain ⟨C,H,R,T,S,r,q,z,w,hC,hCne,hCf,hrdef,hr,hHdef,hH,hHne,hHlen,
    h42word,h43word,hR,hRne,hRf,h42Residual,hRlen,hqdef,hq,hTdef,hT,hTne,
    hTlen,h44word,hzdef,hz,h45word,hS,hSne,h44Residual,hTail,hSlen,hw,
    hwUpper,hCellRows,h45six⟩ := hCurrent.2 hTen
  have hRthree : R.length=3 := six_prefix_length R 6 7 9 11 14 (14+r)
    (by simpa only [h43word] using hLenQ)
  have hCthree : C.length=3 :=
    hHlen.symm.trans (hRlen.symm.trans hRthree)
  have hTthree : T.length=3 := hTlen.trans hRthree
  have hSthree : S.length=3 := hSlen.trans hTthree
  have hCut := seven_one_phase42_terminal_source_cut C H R r
    hC hCne hCf hHdef hH h42Residual
  have hLastEq : (Q 45).getLastD 0=S.getLastD 0 := by
    rw [h45word]
    cases S with
    | nil => exact False.elim (hSne rfl)
    | cons a A => simp only [List.getLastD_cons]
  have hLast : S.getLastD 0=9 ∨ S.getLastD 0=12 ∨
      S.getLastD 0=14 ∨ S.getLastD 0=16 := by
    simpa only [hLastEq] using hLastQ
  have hMap :
      paddedScan T 1 0
        ((9+2*r+exitCarry R.reverse 0+exitCarry T.reverse 0)%10) 8=S++[16] := by
    simpa only [hqdef,hzdef] using hTail
  obtain ⟨A,b,a,hA,hRpair,hPairRows⟩ :=
    seven_one_phase44_terminal_pairs R T S r hR hRne hRf hTdef hT hr hMap hLast
  have hPair := singleton_prefix_pair_rows R A b a (S.getLastD 0)
    hRpair hRthree hPairRows
  obtain ⟨S',J,P,B,D,F,w',p,k,s,f,d,t,e,hS',hSne',hSf,hwUpper',
    hpdef,hp,hJdef,hJ,hJne,hJlen,hkdef,hk,hsdef,hs,hfdef,hf,hFone,
    hPdef,hP,hPne,hPlen,hBdef,hB,hBne,hddef,hd,hDdef,hD,hDne,hDlen,
    htdef,htLow,htUpper,hedef,he,hF,hFne,hFlen,hFexit,
    h45late,h46word,h47word,h48word,h49word,h48Residual⟩ := hLate
  have hJoinS := congrArg (fun L : List Nat => L.drop 6)
    (h45late.symm.trans h45word)
  change S'=S at hJoinS
  have hJoinW := congrArg (fun L : List Nat =>
      L.tail.tail.tail.tail.tail.headD 0) (h45late.symm.trans h45word)
  change w'=w at hJoinW
  subst S'
  subst w'
  have hJthree : J.length=3 := hJlen.trans hSthree
  have hPfour : P.length=4 := by
    simpa only [hJthree] using hPlen
  have hBfive : B.length=5 := by
    simp only [hBdef,List.length_cons,hPfour]
  have hDfive : D.length=5 := hDlen.trans hBfive
  have hFfive : F.length=5 := hFlen.trans hDfive
  have hRtake : (sevenOnePhase42Residual H r).take 3=R := by
    rw [h42Residual]
    exact take_padded_prefix R 4 3 hRthree
  have hStake :
      (paddedScan T 1 0 ((9+2*r+q+z)%10) 8).take 3=S := by
    rw [hTail]
    exact take_padded_prefix S 16 3 hSthree
  have hFtake : (sevenOnePhase48Inner D t e).take 5=F := by
    rw [h48Residual]
    exact take_padded_prefix F 4 5 hFfive
  have hState : threeCellState C=
      { H:=H, R:=R, T:=T, S:=S, J:=J, P:=P, B:=B, D:=D, F:=F,
        scan42:=sevenOnePhase42Residual H r,
        scan44:=paddedScan T 1 0 ((9+2*r+q+z)%10) 8,
        scan48:=sevenOnePhase48Inner D t e,
        r:=r, q:=q, z:=z, w:=w, p:=p, k:=k, s:=s, f:=f, d:=d, t:=t, e:=e } := by
    simp only [threeCellState,←hrdef,←hHdef,hRtake,←hqdef,←hTdef,
      ←hzdef,←hw,hStake,←hpdef,←hJdef,←hkdef,←hsdef,←hfdef,
      ←hPdef,←hBdef,←hddef,←hDdef,←htdef,←hedef,hFtake]
  have hConditions : ThreeCellConditions C := by
    unfold ThreeCellConditions
    rw [hState]
    exact ⟨hCf,h42Residual,hRf,hwUpper,hTail,hPair,hSf,h48Residual,hFexit⟩
  have hRows := three_cell_late_rows C
    (three_cell_source_rows C H hC hCthree hCut hConditions)
  have hWords : [Q 43,Q 44,Q 45,Q 46,Q 47,Q 48,Q 49]=threeCellLateWords C := by
    simp only [threeCellLateWords,hState,h43word,h44word,h45word,
      h46word,h47word,h48word,h49word,List.cons_append,List.nil_append]
  exact ⟨hCurrentSaved,hLateSaved,by simpa only [←hWords] using hRows⟩

theorem returning_phase39_seven_one_three_cell_rows
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) (W : List Nat)
    (hPrefix : Q 39=11::6::10::13::7::1::W) :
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
        ThreeCellLateRows [Q 43,Q 44,Q 45,Q 46,Q 47,Q 48,Q 49]) := by
  have hKeep := returning_phase39_seven_one_early_terminal_cut Q h W hPrefix
  refine ⟨hKeep,?_⟩
  intro hTen hLength
  exact (seven_one_actual_three_cell_rows Q W hKeep.1.1.1.1.1.1 hTen
    (hKeep.1.1.1.1.2 hTen) (hKeep.1.1.1.2 hTen).2 hLength).2.2

#print axioms seven_one_actual_three_cell_rows
#print axioms returning_phase39_seven_one_three_cell_rows

end PhaseFortyTwoFortyNineSevenOneThreeCellActual
end UniformCapLeftTailDynamics
