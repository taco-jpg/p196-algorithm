import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyFiveFortyNineSevenOneFollowing
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyThreeTwelveTerminalSources
import Lean.PrivateName

/-! A terminal pullback for the SAME next1 ten-arm suffixes.
The complete phase46 padded word and phase48 terminal4 equation are
retained. Every carry below is the exit of an actual named prefix.
No new physical premise or freely selected carry is introduced.
The generic terminal lemmas are reused from accepted568.
SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseFortyThreeSevenLaterSources
open PhaseFortyTwoFortyFiveSevenOneFollowing
open PhaseFortyFiveFortyNineSevenOneFollowing
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

macro "ffba_next1_tail_split_last" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyThreeTwelveTerminalSources
    `UniformCapLeftTailDynamics.PhaseThirtyThreeTwelveTerminalSources.split_last))
macro "ffba_next1_tail_full_zip_last" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyThreeTwelveTerminalSources
    `UniformCapLeftTailDynamics.PhaseThirtyThreeTwelveTerminalSources.full_zip_last))
macro "ffba_next1_tail_aligned_last" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyThreeTwelveTerminalSources
    `UniformCapLeftTailDynamics.PhaseThirtyThreeTwelveTerminalSources.aligned_last))
macro "ffba_next1_tail_terminal10" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyThreeTwelveTerminalSources
    `UniformCapLeftTailDynamics.PhaseThirtyThreeTwelveTerminalSources.terminal10_scalar))
macro "ffba_next1_tail_terminal4" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyThreeTwelveTerminalSources
    `UniformCapLeftTailDynamics.PhaseThirtyThreeTwelveTerminalSources.terminal4_scalar))
macro "ffba_next1_tail_aligned_linear" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyThreeTwelveTerminalSources
    `UniformCapLeftTailDynamics.PhaseThirtyThreeTwelveTerminalSources.aligned_terminal_linear))

namespace PhaseFortyFiveFortyNineSevenOneTerminal

private theorem padded_terminal_five_sources
    (j y : Nat) (hj : j≤18) (hy : y≤1)
    (h : 4+(j+y)/10+(j+1)%10=5) :
    j=0 ∨ (j=9 ∧ y=1) := by
  by_cases hlo : j<9
  · have hd : (j+y)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : (j+1)%10=j+1 := Nat.mod_eq_of_lt (by omega)
    rw [hd,hm] at h
    exact Or.inl (by omega)
  · by_cases h9 : j=9
    · have hy1 : y=1 := by
        simp only [h9,Nat.reduceAdd,Nat.reduceMod] at h
        omega
      exact Or.inr ⟨h9,hy1⟩
    · have hi : 10≤j := by omega
      have hd : (j+y)/10=1 := by omega
      have hm : (j+1)%10=j-9 := by omega
      rw [hd,hm] at h
      omega

/-- Only the actual last cell n and its actual preceding carry z occur.
The interval4..14 follows from the preceding padded terminal cell. -/
private theorem aligned_padded_terminal_cells
    (n z : Nat) (hnlo : 4≤n) (hnhi : n≤14) (hz : z≤1)
    (h : (n+z)%10+(n+1)%10=2 ∨
      (n+z)%10+(n+1)%10=11) :
    (n=5 ∧ z=0) ∨ (n=10 ∧ z=1) := by
  by_cases hlo : n<9
  · have hm0 : (n+z)%10=n+z := Nat.mod_eq_of_lt (by omega)
    have hm1 : (n+1)%10=n+1 := Nat.mod_eq_of_lt (by omega)
    simp only [hm0,hm1] at h
    exact Or.inl ⟨by omega,by omega⟩
  · by_cases h9 : n=9
    · have hzCases : z=0 ∨ z=1 := by omega
      rcases hzCases with hz0 | hz1
      · simp only [h9,hz0,Nat.reduceAdd,Nat.reduceMod] at h
        omega
      · simp only [h9,hz1,Nat.reduceAdd,Nat.reduceMod] at h
        omega
    · have hi : 10≤n := by omega
      have hm0 : (n+z)%10=n+z-10 := by omega
      have hm1 : (n+1)%10=n-9 := by omega
      simp only [hm0,hm1] at h
      exact Or.inr ⟨by omega,by omega⟩

/-- Reuse the accepted complete linear terminal identity. The four
implications add only the four newly selected output values. -/
private theorem aligned_four_terminal_preimages
    (a x j : Nat) (ha : a≤18) (hx : x≤1)
    (hout : (a+x)/10=1)
    (hj : j=(a+x)%10+(a+1)%10) :
    (j=0 → a=9 ∧ x=1) ∧
    (j=5 → a=12 ∧ x=0) ∧
    (j=9 → a=14 ∧ x=0) ∧
    (j=14 → a=16 ∧ x=1) := by
  have hlin := ffba_next1_tail_aligned_linear a x ha hx hout
  simp only [←hj] at hlin
  clear hout hj
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    intro hv
    rcases hlin with ⟨ha9,hx1,hj0⟩ | ⟨ha10,hjline⟩
    · omega
    · omega

abbrev SevenOneTerminalSourceRows
    (S J P : List Nat) (b : Nat) (D : List Nat) : Prop :=
  ∃ A E, bounded A ∧ bounded E ∧
    ((S=A++[9] ∧ exitCarry A 0=1 ∧
      J=aligned A 0 1++[0] ∧ P=E++[5] ∧
      exitCarry (b::E) 1=0 ∧
      D=aligned (b::E) 1 0++[11]) ∨
     (S=A++[12] ∧ exitCarry A 0=0 ∧
      J=aligned A 0 1++[5] ∧ P=E++[10] ∧
      exitCarry (b::E) 1=1 ∧
      D=aligned (b::E) 1 1++[2]) ∨
     (S=A++[14] ∧ exitCarry A 0=0 ∧
      J=aligned A 0 1++[9] ∧
      exitCarry (aligned A 0 1) 0=1 ∧ P=E++[5] ∧
      exitCarry (b::E) 1=0 ∧
      D=aligned (b::E) 1 0++[11]) ∨
     (S=A++[16] ∧ exitCarry A 0=1 ∧
      J=aligned A 0 1++[14] ∧ P=E++[10] ∧
      exitCarry (b::E) 1=1 ∧
      D=aligned (b::E) 1 1++[2]))

/-- Complete-word terminal pullback. The initial padded values alpha
and beta are retained without restriction; they do not supply the last
cell. The same P occurs both in its complete scan and in b::P. -/
theorem seven_one_terminal_source_rows
    (S J P D F : List Nat) (b alpha beta : Nat)
    (hS : bounded S) (hSne : S≠[]) (hSf : exitCarry S 0=1)
    (hJword : J=aligned S 0 1) (hJ : bounded J)
    (hPword : P=paddedScan J 0 1 alpha 4)
    (hP : bounded P) (hPne : P≠[])
    (hB : bounded (b::P)) (hDword : D=aligned (b::P) 1 1)
    (hD : bounded D)
    (hTerminal : paddedScan D 1 0 beta 2=F++[4]) :
    SevenOneTerminalSourceRows S J P b D := by
  obtain ⟨A,a,hSa⟩ := ffba_next1_tail_split_last S hSne
  have hA : bounded A := by
    intro c hc
    apply hS c
    rw [hSa]
    exact List.mem_append.mpr (Or.inl hc)
  have ha : a≤18 := by
    apply hS a
    rw [hSa]
    exact List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl))
  let x := exitCarry A 0
  have hx : x≤1 := exit_bound A 0 (by decide) hA
  have hport : (a+x)/10=1 := by
    rw [hSa,exit_append] at hSf
    simpa only [exitCarry,x] using hSf
  have hahi : (a+1)/10=1 := by omega
  let j := (a+x)%10+(a+1)%10
  let J0 := aligned A 0 1
  have hJsplit : J=J0++[j] := by
    rw [hJword,hSa,ffba_next1_tail_aligned_last,hahi]
  have hJ0 : bounded J0 := by
    intro c hc
    apply hJ c
    rw [hJsplit]
    exact List.mem_append.mpr (Or.inl hc)
  have hj : j≤18 := by
    apply hJ j
    rw [hJsplit]
    exact List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl))
  let y := exitCarry J0 0
  have hy : y≤1 := exit_bound J0 0 (by decide) hJ0
  obtain ⟨E,n,hPsplit⟩ := ffba_next1_tail_split_last P hPne
  have hE : bounded E := by
    intro c hc
    apply hP c
    rw [hPsplit]
    exact List.mem_append.mpr (Or.inl hc)
  have hn : n=4+(j+y)/10+(j+1)%10 := by
    have hh := congrArg (fun L : List Nat => L.getLastD 0) hPword
    rw [hPsplit,List.getLastD_concat,hJsplit] at hh
    simpa only [paddedScan,ffba_next1_tail_full_zip_last,
      exit_append,exitCarry,y] using hh
  have hjq : (j+y)/10≤1 := by omega
  have hjm : (j+1)%10<10 := Nat.mod_lt _ (by decide)
  have hnlo : 4≤n := by omega
  have hnhi : n≤14 := by omega
  have hbword : b::P=(b::E)++[n] := by
    rw [hPsplit]
    rfl
  have hBE : bounded (b::E) := by
    intro c hc
    apply hB c
    rw [hbword]
    exact List.mem_append.mpr (Or.inl hc)
  let z := exitCarry (b::E) 1
  have hz : z≤1 := exit_bound (b::E) 1 (by decide) hBE
  let d := (n+z)%10+(n+1)%10
  let D0 := aligned (b::E) 1 ((n+1)/10)
  have hDsplit : D=D0++[d] := by
    rw [hDword,hbword,ffba_next1_tail_aligned_last]
  have hD0 : bounded D0 := by
    intro c hc
    apply hD c
    rw [hDsplit]
    exact List.mem_append.mpr (Or.inl hc)
  have hd : d≤18 := by
    apply hD d
    rw [hDsplit]
    exact List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl))
  let q := exitCarry D0 1
  have hq : q≤1 := exit_bound D0 1 (by decide) hD0
  have hlast : 2+(d+q)/10+d%10=4 := by
    have hh := congrArg (fun L : List Nat => L.getLastD 0) hTerminal
    rw [hDsplit] at hh
    simpa only [paddedScan,ffba_next1_tail_full_zip_last,
      List.getLastD_concat,exit_append,exitCarry,Nat.add_zero,q] using hh
  have hdcases := ffba_next1_tail_terminal4 d q hd hq hlast
  have hnz := aligned_padded_terminal_cells n z hnlo hnhi hz hdcases
  have hpre := aligned_four_terminal_preimages a x j ha hx hport rfl
  change J=aligned A 0 1++[j] at hJsplit
  change D=aligned (b::E) 1 ((n+1)/10)++
    [(n+z)%10+(n+1)%10] at hDsplit
  rcases hnz with ⟨hn5,hz0⟩ | ⟨hn10,hz1⟩
  · have hjs := padded_terminal_five_sources j y hj hy (hn.symm.trans hn5)
    rcases hjs with hj0 | ⟨hj9,hy1⟩
    · obtain ⟨ha9,hx1⟩ := hpre.1 hj0
      refine ⟨A,E,hA,hE,Or.inl ⟨?_,hx1,?_,?_,hz0,?_⟩⟩
      · simpa only [ha9] using hSa
      · simpa only [hj0] using hJsplit
      · simpa only [hn5] using hPsplit
      · simpa only [hn5,hz0,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
          using hDsplit
    · obtain ⟨ha14,hx0⟩ := hpre.2.2.1 hj9
      refine ⟨A,E,hA,hE,Or.inr (Or.inr (Or.inl
        ⟨?_,hx0,?_,hy1,?_,hz0,?_⟩))⟩
      · simpa only [ha14] using hSa
      · simpa only [hj9] using hJsplit
      · simpa only [hn5] using hPsplit
      · simpa only [hn5,hz0,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
          using hDsplit
  · have hjs := ffba_next1_tail_terminal10 j y hj hy (hn.symm.trans hn10)
    rcases hjs with hj5 | hj14
    · obtain ⟨ha12,hx0⟩ := hpre.2.1 hj5
      refine ⟨A,E,hA,hE,Or.inr (Or.inl ⟨?_,hx0,?_,?_,hz1,?_⟩)⟩
      · simpa only [ha12] using hSa
      · simpa only [hj5] using hJsplit
      · simpa only [hn10] using hPsplit
      · simpa only [hn10,hz1,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
          using hDsplit
    · obtain ⟨ha16,hx1⟩ := hpre.2.2.2 hj14
      refine ⟨A,E,hA,hE,Or.inr (Or.inr (Or.inr
        ⟨?_,hx1,?_,?_,hz1,?_⟩))⟩
      · simpa only [ha16] using hSa
      · simpa only [hj14] using hJsplit
      · simpa only [hn10] using hPsplit
      · simpa only [hn10,hz1,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
          using hDsplit

abbrev SevenOneTerminalTailTrace (Q : Nat → List Nat) : Prop :=
  ∃ (S J P B D F : List Nat) (w p k s f d t e : Nat),
    p=exitCarry S.reverse 1 ∧ J=aligned S 0 1 ∧ k=2*w+p ∧
    s=exitCarry J.reverse 1 ∧ f=(k+s)/10 ∧
    P=sevenOnePhase46Inner J k s ∧ B=(k+(9+f)%10)::P ∧
    d=exitCarry B.reverse 1 ∧ D=aligned B 1 1 ∧
    t=10+2*f+d ∧ e=exitCarry D.reverse 0 ∧
    Q 45=8::9::5::13::4::w::S ∧
    Q 46=(18::11::6::9::k::J)++[14] ∧
    Q 47=16::11::8::(15+f)::(k+(9+f)%10)::P ∧
    Q 48=14::3::18::t::D ∧ Q 49=7::8::12::t::F ∧
    sevenOnePhase48Inner D t e=F++[4] ∧
    SevenOneTerminalSourceRows S J P (k+(9+f)%10) D

/-- The SAME six witnesses from the complete phase49 parent are reused.
The entire old return remains first, including every bound and length. -/
theorem seven_one_fortynine_terminal_sources
    (Q : Nat → List Nat) (hWords : SevenOneFortyNineWords Q) :
    SevenOneFortyNineWords Q ∧ SevenOneTerminalTailTrace Q := by
  have hKeep := hWords
  obtain ⟨S,J,P,B,D,F,w,p,k,s,f,d,t,e,hS,hSne,hSf,hw,hpdef,hp,
    hJword,hJ,hJne,hJlen,hkdef,hk,hsdef,hs,hfdef,hf,hfcases,
    hPword,hP,hPne,hPlen,hBword,hB,hBne,hddef,hd,hDword,hD,hDne,
    hDlen,htdef,htlo,hthi,hedef,he,hF,hFne,hFlen,hFf,
    hQ45,hQ46,hQ47,hQ48,hQ49,hCut⟩ := hWords
  have hBraw : bounded ((k+(9+f)%10)::P) := by
    simpa only [hBword] using hB
  have hDraw : D=aligned ((k+(9+f)%10)::P) 1 1 := by
    simpa only [hBword] using hDword
  have hRows := seven_one_terminal_source_rows S J P D F
    (k+(9+f)%10) ((k+s)%10) ((t+e)%10)
    hS hSne hSf hJword hJ hPword hP hPne hBraw hDraw hD hCut
  exact ⟨hKeep,S,J,P,B,D,F,w,p,k,s,f,d,t,e,
    hpdef,hJword,hkdef,hsdef,hfdef,hPword,hBword,hddef,hDword,
    htdef,hedef,hQ45,hQ46,hQ47,hQ48,hQ49,hCut,hRows⟩

/-- The terminal coefficient is a cell of the actual Q45 word. No
leading prefix or terminal padding can replace it. -/
theorem seven_one_actual_fortyfive_last_cells
    (Q : Nat → List Nat) (h : SevenOneTerminalTailTrace Q) :
    (Q 45).getLastD 0=9 ∨ (Q 45).getLastD 0=12 ∨
    (Q 45).getLastD 0=14 ∨ (Q 45).getLastD 0=16 := by
  obtain ⟨S,J,P,B,D,F,w,p,k,s,f,d,t,e,_,_,_,_,_,_,_,_,_,_,_,
    hQ45,_,_,_,_,_,hRows⟩ := h
  obtain ⟨A,E,_,_,hCases⟩ := hRows
  rcases hCases with h9 | h12 | h14 | h16
  · have hq : Q 45=(8::9::5::13::4::w::A)++[9] := by
      rw [hQ45,h9.1]
      rfl
    exact Or.inl (by rw [hq,List.getLastD_concat])
  · have hq : Q 45=(8::9::5::13::4::w::A)++[12] := by
      rw [hQ45,h12.1]
      rfl
    exact Or.inr (Or.inl (by rw [hq,List.getLastD_concat]))
  · have hq : Q 45=(8::9::5::13::4::w::A)++[14] := by
      rw [hQ45,h14.1]
      rfl
    exact Or.inr (Or.inr (Or.inl (by rw [hq,List.getLastD_concat])))
  · have hq : Q 45=(8::9::5::13::4::w::A)++[16] := by
      rw [hQ45,h16.1]
      rfl
    exact Or.inr (Or.inr (Or.inr (by rw [hq,List.getLastD_concat])))

/-- The complete preceding physical return is literal and first.
The ten-arm condition is tested internally as before. -/
theorem returning_phase39_seven_one_terminal_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) (W : List Nat)
    (hPrefix : Q 39=11::6::10::13::7::1::W) :
    ((SevenOneFortyFiveFollowingBounds Q W ∧
      ((Q 37).tail.tail.tail.tail.tail.headD 0=10 ->
        SevenContinuationTrace Q ∧
        (Q 47).headD 0=16 ∧ (Q 48).headD 0=14 ∧
        (Q 49).headD 0=7 ∧ exitCarry (Q 49).tail.reverse 0=0)) ∧
      ((Q 37).tail.tail.tail.tail.tail.headD 0=10 ->
        SevenOneFortyNineWords Q)) ∧
    ((Q 37).tail.tail.tail.tail.tail.headD 0=10 ->
      SevenOneTerminalTailTrace Q ∧
      ((Q 45).getLastD 0=9 ∨ (Q 45).getLastD 0=12 ∨
       (Q 45).getLastD 0=14 ∨ (Q 45).getLastD 0=16)) := by
  have hKeep := returning_phase39_seven_one_following_fortynine_words Q h W hPrefix
  refine ⟨hKeep,?_⟩
  intro hTen
  have hTail := (seven_one_fortynine_terminal_sources Q (hKeep.2 hTen)).2
  exact ⟨hTail,seven_one_actual_fortyfive_last_cells Q hTail⟩

#print axioms seven_one_terminal_source_rows
#print axioms seven_one_fortynine_terminal_sources
#print axioms seven_one_actual_fortyfive_last_cells
#print axioms returning_phase39_seven_one_terminal_sources

end PhaseFortyFiveFortyNineSevenOneTerminal
end UniformCapLeftTailDynamics
