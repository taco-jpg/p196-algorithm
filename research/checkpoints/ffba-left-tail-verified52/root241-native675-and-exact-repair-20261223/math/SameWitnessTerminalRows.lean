import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyNineFiftyTwoSevenOneResidual

/-! Four correlated terminal states for the SAME actual B,C,T through phases49--52.
The full previous physical return is retained; this is a necessary residual relation.
DRAFT_SOURCE_ONLY_UNCOMPILED. -/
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

namespace PhaseFortyNineFiftyTwoSevenOneTerminalRows

abbrev SamePrefixWitness (A D E F B C T : List Nat) : Prop :=
  bounded B ∧ bounded C ∧ bounded T ∧
    B≠[] ∧ C≠[] ∧ C=aligned B 1 0 ∧
    ((A=B++[4] ∧ exitCarry B 1=0 ∧
      D=C++[8] ∧ exitCarry D 0=0 ∧
      E=paddedScan C 0 0 (1+exitCarry C.reverse 0) 8) ∨
     (A=B++[8] ∧ exitCarry B 1=1 ∧
      D=C++[17] ∧ exitCarry D 0=1 ∧
      E=paddedScan C 0 1 (1+exitCarry C.reverse 1) 7)) ∧
    ((E=T++[12] ∧ exitCarry T 0=0 ∧
      F=aligned T 0 1++[5] ∧ exitCarry F 1=0) ∨
     (E=T++[16] ∧ exitCarry T 0=1 ∧
      F=aligned T 0 1++[14] ∧ exitCarry F 1=1))

abbrev FourTerminalRows (b c p u k v : Nat) : Prop :=
  (c=4 ∧ b=2+10*u ∧ p=0 ∧ k=0 ∧ v=0) ∨
  (c=13 ∧ b=6+10*u ∧ p=1 ∧ k=1 ∧ v=0) ∨
  (c=8 ∧ b=4+10*u ∧ p=0 ∧ k=0 ∧ v=1) ∨
  (c=17 ∧ b=8+10*u ∧ p=1 ∧ k=1 ∧ v=1)

abbrev SamePrefixTerminalRowsTrace (A D E F : List Nat) : Prop :=
  ∃ B C T P H : List Nat, ∃ b c : Nat,
    SamePrefixWitness A D E F B C T ∧
    bounded P ∧ bounded H ∧
    B=P++[b] ∧ C=H++[c] ∧
    H=aligned P 1 (exitCarry B 1) ∧ b/10=exitCarry B 1 ∧
    FourTerminalRows b c (exitCarry P 1) (exitCarry B 1)
      (exitCarry C 0) (exitCarry T 0)

private theorem phase50_padded_terminal_scalar
    (c q u z v : Nat) (hc : c≤18) (hq : q≤1) (hu : u≤1)
    (hCell : (8-u)+(c+q)/10+(c+u)%10=z)
    (hRows : (z=12 ∧ v=0) ∨ (z=16 ∧ v=1)) :
    (c=4 ∧ (c+q)/10=0 ∧ v=0) ∨
    (c=13 ∧ (c+q)/10=1 ∧ v=0) ∨
    (c=8 ∧ (c+q)/10=0 ∧ v=1) ∨
    (c=17 ∧ (c+q)/10=1 ∧ v=1) := by
  by_cases hLow : c<9
  · have hd : (c+q)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : (c+u)%10=c+u := Nat.mod_eq_of_lt (by omega)
    rw [hd,hm] at hCell
    rcases hRows with h12 | h16
    · exact Or.inl ⟨by omega,hd,h12.2⟩
    · exact Or.inr (Or.inr (Or.inl ⟨by omega,hd,h16.2⟩))
  · by_cases hNine : c=9
    · have hd : (c+q)/10≤1 := by omega
      have hBits : u=0 ∨ u=1 := by omega
      rcases hBits with hZero | hOne
      · simp only [hNine,hZero] at hCell
        rcases hRows with h12 | h16 <;> omega
      · simp only [hNine,hOne] at hCell
        rcases hRows with h12 | h16 <;> omega
    · have hHigh : 10≤c := by omega
      have hd : (c+q)/10=1 := by omega
      have hm : (c+u)%10=c+u-10 := by omega
      rw [hd,hm] at hCell
      rcases hRows with h12 | h16
      · exact Or.inr (Or.inl ⟨by omega,hd,h12.2⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨by omega,hd,h16.2⟩))

private theorem phase49_aligned_terminal_preimage
    (b p u c : Nat) (hb : b≤18) (hp : p≤1) (hu : u≤1)
    (hout : (b+p)/10=u)
    (hCell : c=(b+p)%10+b%10)
    (hAllowed : c=4 ∨ c=13 ∨ c=8 ∨ c=17) :
    b/10=u ∧
    (c=4 → b=2+10*u ∧ p=0) ∧
    (c=13 → b=6+10*u ∧ p=1) ∧
    (c=8 → b=4+10*u ∧ p=0) ∧
    (c=17 → b=8+10*u ∧ p=1) := by
  have hLinear : b/10=u ∧ 2*b+p=20*u+c := by
    by_cases hLow : b<10
    · by_cases hNine : b=9
      · have hBits : p=0 ∨ p=1 := by omega
        rcases hBits with hZero | hOne
        · simp only [hNine,hZero] at hCell
          rcases hAllowed with h4 | h13 | h8 | h17 <;> omega
        · simp only [hNine,hOne] at hCell
          rcases hAllowed with h4 | h13 | h8 | h17 <;> omega
      · have hSmall : b+p<10 := by omega
        have hd : (b+p)/10=0 := Nat.div_eq_of_lt hSmall
        have hbd : b/10=0 := Nat.div_eq_of_lt hLow
        have hm : (b+p)%10=b+p := Nat.mod_eq_of_lt hSmall
        have hbm : b%10=b := Nat.mod_eq_of_lt hLow
        have hZero : u=0 := hout.symm.trans hd
        rw [hm,hbm] at hCell
        exact ⟨hbd.trans hZero.symm,by omega⟩
    · have hHigh : 10≤b := by omega
      have hd : (b+p)/10=1 := by omega
      have hbd : b/10=1 := by omega
      have hm : (b+p)%10=b+p-10 := by omega
      have hbm : b%10=b-10 := by omega
      have hOne : u=1 := hout.symm.trans hd
      rw [hm,hbm] at hCell
      exact ⟨hbd.trans hOne.symm,by omega⟩
  refine ⟨hLinear.1,?_,?_,?_,?_⟩
  · intro h4
    omega
  · intro h13
    omega
  · intro h8
    omega
  · intro h17
    omega

theorem phase49_fiftytwo_same_prefix_terminal_rows
    (A D E F : List Nat) (hPrior : SamePrefixFiftyTwoTrace A D E F) :
    SamePrefixTerminalRowsTrace A D E F := by
  obtain ⟨B,C,T,hB,hC,hT,hBne,hCne,hCword,hShapes,hLater⟩ := hPrior
  have hSame : SamePrefixWitness A D E F B C T :=
    ⟨hB,hC,hT,hBne,hCne,hCword,hShapes,hLater⟩
  obtain ⟨P,b,hBword⟩ := ffba_next1_tail_split_last B hBne
  obtain ⟨H,c,hCsplit⟩ := ffba_next1_tail_split_last C hCne
  have hP : bounded P := by
    intro x hx
    apply hB x
    rw [hBword]
    exact List.mem_append_left _ hx
  have hH : bounded H := by
    intro x hx
    apply hC x
    rw [hCsplit]
    exact List.mem_append_left _ hx
  have hb : b≤18 := by
    apply hB b
    rw [hBword]
    exact List.mem_append_right _ (List.mem_singleton_self b)
  have hc : c≤18 := by
    apply hC c
    rw [hCsplit]
    exact List.mem_append_right _ (List.mem_singleton_self c)
  have hp : exitCarry P 1≤1 := exit_bound P 1 (by decide) hP
  have hq : exitCarry H 0≤1 := exit_bound H 0 (by decide) hH
  have hu : exitCarry B 1≤1 := exit_bound B 1 (by decide) hB
  have hFactor : C=aligned P 1 (b/10)++
      [(b+exitCarry P 1)%10+b%10] := by
    calc
      C=aligned (P++[b]) 1 0 := by simpa only [hBword] using hCword
      _=aligned P 1 (b/10)++[(b+exitCarry P 1)%10+b%10] := by
        rw [aligned_append]
        rfl
  have hCell : c=(b+exitCarry P 1)%10+b%10 := by
    have hh := congrArg (fun L : List Nat => L.getLastD 0) hFactor
    simpa only [hCsplit,List.getLastD_concat] using hh
  have hBout : (b+exitCarry P 1)/10=exitCarry B 1 := by
    symm
    simp only [hBword,exit_append,exitCarry]
  have hCout : exitCarry C 0=(c+exitCarry H 0)/10 := by
    simp only [hCsplit,exit_append,exitCarry]
  have hEpad : E=paddedScan C 0 (exitCarry B 1)
      (1+exitCarry C.reverse (exitCarry B 1)) (8-exitCarry B 1) := by
    rcases hShapes with h4 | h8
    · rw [h4.2.1]
      exact h4.2.2.2.2
    · rw [h8.2.1]
      exact h8.2.2.2.2
  have hLast : E.getLastD 0=
      (8-exitCarry B 1)+exitCarry C 0+(c+exitCarry B 1)%10 := by
    have hh := congrArg (fun L : List Nat => L.getLastD 0) hEpad
    simpa only [hCsplit,paddedScan,ffba_next1_tail_full_zip_last] using hh
  have hEnds : (E.getLastD 0=12 ∧ exitCarry T 0=0) ∨
      (E.getLastD 0=16 ∧ exitCarry T 0=1) := by
    rcases hLater with h12 | h16
    · exact Or.inl ⟨by simpa only [h12.1,List.getLastD_concat],h12.2.1⟩
    · exact Or.inr ⟨by simpa only [h16.1,List.getLastD_concat],h16.2.1⟩
  have hTerminal := phase50_padded_terminal_scalar c (exitCarry H 0)
    (exitCarry B 1) (E.getLastD 0) (exitCarry T 0) hc hq hu
    (by simpa only [hCout] using hLast.symm) hEnds
  have hAllowed : c=4 ∨ c=13 ∨ c=8 ∨ c=17 := by
    rcases hTerminal with h4 | h13 | h8 | h17
    · exact Or.inl h4.1
    · exact Or.inr (Or.inl h13.1)
    · exact Or.inr (Or.inr (Or.inl h8.1))
    · exact Or.inr (Or.inr (Or.inr h17.1))
  have hBack := phase49_aligned_terminal_preimage b (exitCarry P 1)
    (exitCarry B 1) c hb hp hu hBout hCell hAllowed
  have hHword : H=aligned P 1 (exitCarry B 1) := by
    have hh : H++[c]=aligned P 1 (b/10)++
        [(b+exitCarry P 1)%10+b%10] := hCsplit.symm.trans hFactor
    rw [←hCell,hBack.1] at hh
    exact List.append_cancel_right hh
  refine ⟨B,C,T,P,H,b,c,hSame,hP,hH,hBword,hCsplit,hHword,hBack.1,?_⟩
  rcases hTerminal with h4 | h13 | h8 | h17
  · have hPair := hBack.2.1 h4.1
    exact Or.inl ⟨h4.1,hPair.1,hPair.2,hCout.trans h4.2.1,h4.2.2⟩
  · have hPair := hBack.2.2.1 h13.1
    exact Or.inr (Or.inl
      ⟨h13.1,hPair.1,hPair.2,hCout.trans h13.2.1,h13.2.2⟩)
  · have hPair := hBack.2.2.2.1 h8.1
    exact Or.inr (Or.inr (Or.inl
      ⟨h8.1,hPair.1,hPair.2,hCout.trans h8.2.1,h8.2.2⟩))
  · have hPair := hBack.2.2.2.2 h17.1
    exact Or.inr (Or.inr (Or.inr
      ⟨h17.1,hPair.1,hPair.2,hCout.trans h17.2.1,h17.2.2⟩)))

theorem returning_phase39_seven_one_fiftytwo_terminal_rows
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) (W : List Nat)
    (hPrefix : Q 39=11::6::10::13::7::1::W) :
    ( (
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
      SamePrefixTerminalRowsTrace (Q 49) (Q 50) (Q 51) (Q 52) := by
  have hKeep := returning_phase39_seven_one_fiftytwo_same_prefix Q h W hPrefix
  exact ⟨hKeep,phase49_fiftytwo_same_prefix_terminal_rows
    (Q 49) (Q 50) (Q 51) (Q 52) hKeep.2.2⟩

#print axioms phase49_fiftytwo_same_prefix_terminal_rows
#print axioms returning_phase39_seven_one_fiftytwo_terminal_rows

end PhaseFortyNineFiftyTwoSevenOneTerminalRows
end UniformCapLeftTailDynamics
