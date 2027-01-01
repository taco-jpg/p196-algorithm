import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenSevenOpeningRows
import Lean.PrivateName

/-! The even phase49 second-cell alternatives share one actual opening
calculation. All source words, computed ports, and complete terminal14/4
equations are retained. This source has not been compiled. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFortyThreeSevenLaterSources PhaseFortyThreeSevenSevenEarlier
open PhaseFortyThreeSevenSevenOpeningRows
open PhaseFortyThreeSevenPhaseFortyTwoLower
open PhaseTwelveTwoSecondNineContinuation
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

macro "ffba_seven_even_tail_bound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenSevenOpeningRows
    `UniformCapLeftTailDynamics.PhaseFortyThreeSevenSevenOpeningRows.tail_reverse_bound))
macro "ffba_seven_even_reverse_head" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenSevenOpeningRows
    `UniformCapLeftTailDynamics.PhaseFortyThreeSevenSevenOpeningRows.reverse_head))
macro "ffba_seven_even_aligned_head" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenSevenOpeningRows
    `UniformCapLeftTailDynamics.PhaseFortyThreeSevenSevenOpeningRows.aligned_head))
macro "ffba_seven_even_padded_head" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenSevenOpeningRows
    `UniformCapLeftTailDynamics.PhaseFortyThreeSevenSevenOpeningRows.padded_head))

namespace PhaseFortyThreeSevenEvenOpening

def SevenEvenOpeningRows (w q n r y e h : Nat) : Prop :=
  h=6+2*q ∧
    ((w=5 ∧ n=10+q ∧ r=0 ∧ y=1+2*q ∧ e=0) ∨
     (w=7 ∧ n=14+q ∧ r=1 ∧ y=10+2*q ∧ e=1))

private theorem nonempty_of_length_two (A : List Nat) (h : 2≤A.length) :
    A≠[] := by
  intro hnil
  subst A
  simp only [List.length_nil] at h
  omega

private theorem even_zero_quotient_bounds (w q : Nat)
    (h : (w+q)/10=0) : w<10 ∧ w+q<10 := by
  constructor <;> omega

private theorem even_double_head (w q n : Nat)
    (h : n=w+(w+q)) : n=2*w+q := by
  omega

private theorem fourteen_remainder (e : Nat) (he : e≤1) :
    (14+e)%10=4+e := by
  omega

private theorem even_row_n_bounds (w q n r y e h : Nat)
    (hq : q≤1) (hrows : SevenEvenOpeningRows w q n r y e h) :
    10≤n ∧ n≤15 ∧ (n+1)/10=1 := by
  rcases hrows.2 with h5 | h7 <;> omega

/-- The two even target heads use the same source calculation. The
parameter v is the actual following reverse-zero outlet of Y. -/
theorem seven_even_head_scalar
    (w q n r y v e h : Nat)
    (hw : w=5 ∨ w=7 ∨ w=8) (hq : q≤1) (hr : r≤1) (hv : v≤1)
    (hn : n=2*w+q)
    (hy : y=(n+1)%10+(n+r)%10)
    (he : e=(y+v)/10)
    (hh : h=(y+1)%10+4+e)
    (hEven : h=6 ∨ h=8) :
    SevenEvenOpeningRows w q n r y e h := by
  have hqcases : q=0 ∨ q=1 := by omega
  have hrcases : r=0 ∨ r=1 := by omega
  have hvcases : v=0 ∨ v=1 := by omega
  rcases hw with rfl | rfl | rfl
  all_goals rcases hqcases with rfl | rfl
  all_goals simp only [Nat.reduceMul,Nat.reduceAdd] at hn
  all_goals subst n
  all_goals rcases hrcases with rfl | rfl
  all_goals simp only [Nat.reduceAdd,Nat.reduceMod] at hy
  all_goals subst y
  all_goals rcases hvcases with rfl | rfl
  all_goals simp only [Nat.reduceAdd,Nat.reduceDiv] at he
  all_goals subst e
  all_goals simp only [Nat.reduceAdd,Nat.reduceMod] at hh
  all_goals subst h
  all_goals simp_all [SevenEvenOpeningRows]

/-- Each tail is attached to the literal original Q. The phase46 source
still ends in14; the full phase48 equation still ends in4. The earlier
record returned beside this one retains the complete phase44 terminal16. -/
abbrev SevenEvenOpeningTrace (Q : Nat → List Nat) : Prop :=
  ∃ (w q n r y e h : Nat) (P A K D R : List Nat),
    Q 45=8::9::w::P ∧ Q 46=(18::n::A)++[14] ∧
    Q 47=16::n::K ∧ Q 48=14::y::D ∧ Q 49=7::h::R ∧
    bounded P ∧ bounded A ∧ bounded K ∧ bounded D ∧ bounded R ∧
    P≠[] ∧ A≠[] ∧ K≠[] ∧ D≠[] ∧ R≠[] ∧
    q=exitCarry P.reverse 1 ∧ r=exitCarry K.reverse 1 ∧
    e=exitCarry (y::D).reverse 0 ∧ q≤1 ∧ r≤1 ∧ e≤1 ∧
    exitCarry P 0=1 ∧ exitCarry K 1=1 ∧ exitCarry R 0=0 ∧
    A=aligned P 0 1 ∧ D=aligned K 1 1 ∧
    n::K=sevenPhase46Residual (n::A) 1 0 ∧
    sevenPhase48Residual (y::D) 14=(h::R)++[4] ∧
    A.length=P.length ∧ K.length=P.length+1 ∧
    D.length=K.length ∧ R.length=K.length ∧
    SevenEvenOpeningRows w q n r y e h

/-- The original complete earlier record and all existing opening facts
are preserved. No independent source or following carry is selected. -/
theorem seven_even_opening_sources
    (Q : Nat → List Nat) (hEarlier : SevenSevenEarlierTrace Q)
    (hEven : (Q 49).tail.headD 0=6 ∨ (Q 49).tail.headD 0=8) :
    SevenSevenEarlierTrace Q ∧ SevenSevenOpeningFacts Q ∧
      SevenEvenOpeningTrace Q := by
  have hSaved := hEarlier
  have hFacts := (seven_seven_earlier_opening Q hEarlier).2
  obtain ⟨L,M,W,N,Z,Y,H,h43,h44word,h45,h46word,h47,h48word,h49,
    hL,hM,hW,hN,hZ,hY,hH,hLne,hMne,hWne,hNne,hZtwo,hYtwo,hHtwo,
    hLf,hLr,hWf,hWr,hZf,hZr,hHf,hHr,hMdef,hNdef,hYdef,
    h44,h46,h48,hML,hWL,hNW,hZW,hYZ,hHZ,hL9,hL15,hH4⟩ := hEarlier
  have hZne : Z≠[] := nonempty_of_length_two Z hZtwo
  have hYne : Y≠[] := nonempty_of_length_two Y hYtwo
  have hHne : H≠[] := nonempty_of_length_two H hHtwo
  have hOpening := seven_seven_opening_rows L M W N Z Y H
    hL hM hW hN hZ hY hLne hMne hWne hNne hZne hYne hHne
    hL15 hLr hWr hHr hMdef hNdef hYdef h44 h46 h48
  have hq : exitCarry W.tail.reverse 1≤1 :=
    ffba_seven_even_tail_bound W 1 hW (by decide)
  have hr : exitCarry Z.tail.reverse 1≤1 :=
    ffba_seven_even_tail_bound Z 1 hZ (by decide)
  have hv : exitCarry Y.tail.reverse 0≤1 :=
    ffba_seven_even_tail_bound Y 0 hY (by decide)
  have he : exitCarry Y.reverse 0≤1 := exit_bound Y.reverse 0 (by decide)
    (fun x hx => hY x (List.mem_reverse.mp hx))
  have hWquot : (W.headD 0+exitCarry W.tail.reverse 1)/10=0 :=
    (ffba_seven_even_reverse_head W 1 hWne).symm.trans hWr
  have hWbounds := even_zero_quotient_bounds (W.headD 0)
    (exitCarry W.tail.reverse 1) hWquot
  have hWsmall : W.headD 0<10 := hWbounds.1
  have hWsum : W.headD 0+exitCarry W.tail.reverse 1<10 := hWbounds.2
  have hnRaw : N.headD 0=W.headD 0%10+
      (W.headD 0+exitCarry W.tail.reverse 1)%10 := by
    simpa only [Nat.add_zero] using
      ffba_seven_even_aligned_head W N 0 1 hWne hNdef
  have hn : N.headD 0=2*W.headD 0+exitCarry W.tail.reverse 1 := by
    rw [Nat.mod_eq_of_lt hWsmall,Nat.mod_eq_of_lt hWsum] at hnRaw
    exact even_double_head (W.headD 0) (exitCarry W.tail.reverse 1)
      (N.headD 0) hnRaw
  have hy : Y.headD 0=(N.headD 0+1)%10+
      (N.headD 0+exitCarry Z.tail.reverse 1)%10 := by
    have hh := ffba_seven_even_aligned_head Z Y 1 1 hZne hYdef
    simpa only [hOpening.2.2.1] using hh
  have heq := ffba_seven_even_reverse_head Y 0 hYne
  have hpad : (14+exitCarry Y.reverse 0)%10=4+exitCarry Y.reverse 0 :=
    fourteen_remainder (exitCarry Y.reverse 0) he
  have hh : H.headD 0=(Y.headD 0+1)%10+4+exitCarry Y.reverse 0 := by
    have ht := ffba_seven_even_padded_head Y H 1 0
      ((14+exitCarry Y.reverse 0)%10) (2+exitCarry Y 1) 4
      hYne hHne h48
    simpa only [hpad,Nat.add_assoc] using ht.symm
  have hHset : H.headD 0=6 ∨ H.headD 0=8 := by
    simpa only [h49,List.tail_cons] using hEven
  have hrows := seven_even_head_scalar
    (W.headD 0) (exitCarry W.tail.reverse 1) (N.headD 0)
    (exitCarry Z.tail.reverse 1) (Y.headD 0)
    (exitCarry Y.tail.reverse 0) (exitCarry Y.reverse 0) (H.headD 0)
    hOpening.2.1 hq hr hv hn hy heq hh hHset
  obtain ⟨w,P,hWshape⟩ := List.exists_cons_of_ne_nil hWne
  obtain ⟨n,A,hNshape⟩ := List.exists_cons_of_ne_nil hNne
  obtain ⟨z,K,hZshape0⟩ := List.exists_cons_of_ne_nil hZne
  obtain ⟨y,D,hYshape⟩ := List.exists_cons_of_ne_nil hYne
  obtain ⟨h,R,hHshape⟩ := List.exists_cons_of_ne_nil hHne
  have hzn : z=n := by
    simpa only [hZshape0,hNshape,List.headD_cons] using hOpening.2.2.1
  have hZshape : Z=n::K := by simpa only [hzn] using hZshape0
  have hrowsActual :
      SevenEvenOpeningRows w (exitCarry P.reverse 1) n
        (exitCarry K.reverse 1) y (exitCarry (y::D).reverse 0) h := by
    simpa only [hWshape,hNshape,hZshape,hYshape,hHshape,
      List.headD_cons,List.tail_cons] using hrows
  have hw57 : w=5 ∨ w=7 := by
    rcases hrowsActual.2 with hh | hh
    · exact Or.inl hh.1
    · exact Or.inr hh.1
  have hwq : w/10=0 := by rcases hw57 with rfl | rfl <;> decide
  have hqActual : exitCarry P.reverse 1≤1 := by
    simpa only [hWshape,List.tail_cons] using hq
  have hnrange := even_row_n_bounds w (exitCarry P.reverse 1) n
    (exitCarry K.reverse 1) y (exitCarry (y::D).reverse 0) h
    hqActual hrowsActual
  have hnq : (n+1)/10=1 := hnrange.2.2
  have hEvenActual : h=6 ∨ h=8 := by
    simpa only [hHshape,List.headD_cons] using hHset
  have hhq : h/10=0 := by rcases hEvenActual with rfl | rfl <;> decide
  have hP : bounded P := by
    intro x hx
    apply hW x
    rw [hWshape]
    exact List.mem_cons_of_mem w hx
  have hA : bounded A := by
    intro x hx
    apply hN x
    rw [hNshape]
    exact List.mem_cons_of_mem n hx
  have hK : bounded K := by
    intro x hx
    apply hZ x
    rw [hZshape]
    exact List.mem_cons_of_mem n hx
  have hD : bounded D := by
    intro x hx
    apply hY x
    rw [hYshape]
    exact List.mem_cons_of_mem y hx
  have hR : bounded R := by
    intro x hx
    apply hH x
    rw [hHshape]
    exact List.mem_cons_of_mem h hx
  have hPf : exitCarry P 0=1 := by
    simpa only [hWshape,exitCarry,Nat.add_zero,hwq] using hWf
  have hKf : exitCarry K 1=1 := by
    simpa only [hZshape,exitCarry,hnq] using hZf
  have hRf : exitCarry R 0=0 := by
    simpa only [hHshape,exitCarry,Nat.add_zero,hhq] using hHf
  have hAtail : A=aligned P 0 1 := by
    have ht := congrArg List.tail hNdef
    simpa only [hNshape,hWshape,aligned_cons,List.tail_cons,Nat.add_zero,hwq] using ht
  have hDtail : D=aligned K 1 1 := by
    have ht := congrArg List.tail hYdef
    simpa only [hYshape,hZshape,aligned_cons,List.tail_cons,hnq] using ht
  have hAP : A.length=P.length := by
    have ht := hNW
    simp only [hNshape,hWshape,List.length_cons] at ht
    exact Nat.add_right_cancel ht
  have hKP : K.length=P.length+1 := by
    have ht := hZW
    simp only [hZshape,hWshape,List.length_cons] at ht
    exact Nat.add_right_cancel ht
  have hDK : D.length=K.length := by
    have ht := hYZ
    simp only [hYshape,hZshape,List.length_cons] at ht
    exact Nat.add_right_cancel ht
  have hRK : R.length=K.length := by
    have ht := hHZ
    simp only [hHshape,hZshape,List.length_cons] at ht
    exact Nat.add_right_cancel ht
  have hPne : P≠[] := by
    intro hp
    have hz : (0:Nat)=1 := by simpa only [hp,exitCarry] using hPf
    exact Nat.zero_ne_one hz
  have hAne : A≠[] := by
    intro ha
    have hz : P.length=0 := hAP.symm.trans (by simp only [ha,List.length_nil])
    exact hPne (List.length_eq_zero_iff.mp hz)
  have hKne : K≠[] := by
    intro hk
    simp only [hk,List.length_nil] at hKP
    exact Nat.succ_ne_zero P.length hKP.symm
  have hDne : D≠[] := by
    intro hd
    exact hKne (List.length_eq_zero_iff.mp
      (hDK.symm.trans (by simp only [hd,List.length_nil])))
  have hRne : R≠[] := by
    intro hr0
    exact hKne (List.length_eq_zero_iff.mp
      (hRK.symm.trans (by simp only [hr0,List.length_nil])))
  have htrace : SevenEvenOpeningTrace Q := by
    refine ⟨w,exitCarry P.reverse 1,n,exitCarry K.reverse 1,y,
      exitCarry (y::D).reverse 0,h,P,A,K,D,R,?_,?_,?_,?_,?_,
      hP,hA,hK,hD,hR,hPne,hAne,hKne,hDne,hRne,rfl,rfl,rfl,
      hqActual,?_,?_,hPf,hKf,hRf,hAtail,hDtail,?_,?_,
      hAP,hKP,hDK,hRK,hrowsActual⟩
    · simpa only [hWshape] using h45
    · simpa only [hNshape] using h46word
    · simpa only [hZshape] using h47
    · simpa only [hYshape] using h48word
    · simpa only [hHshape] using h49
    · simpa only [hZshape,List.tail_cons] using hr
    · simpa only [hYshape] using he
    · simpa only [hNshape,hZshape] using h46
    · simpa only [hYshape,hHshape] using h48
  exact ⟨hSaved,hFacts,htrace⟩

#print axioms seven_even_head_scalar
#print axioms seven_even_opening_sources
end PhaseFortyThreeSevenEvenOpening
end UniformCapLeftTailDynamics
