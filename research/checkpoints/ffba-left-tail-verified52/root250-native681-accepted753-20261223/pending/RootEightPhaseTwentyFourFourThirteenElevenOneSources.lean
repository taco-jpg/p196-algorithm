import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtySixCommonInverseSources
import P196.UniformCapLeftTailDynamics.RootEightPhaseFourteenThirtySmallOnePrefixInverse
import Lean.PrivateName

/-! The SAME phase24 residual with aligned low inlet1 after image4/13 and next output11.
The existing odd-state7 inverse and non-neutral aligned inverse retain
the correlated source head, both true inlets and the entire terminal4 cut.
SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

macro "four_thirteen_eleven_one_odd_choices" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseThirtySixCommonInverseSources
    `UniformCapLeftTailDynamics.PhaseThirtySixCommonInverseSources.odd_source_state_choices))

namespace PhaseTwentyFourFourThirteenElevenOneSources

private theorem next_eleven_terminal_nonempty
    (C F V : List Nat) (l i p : Nat)
    (hF : F=aligned C l 1)
    (hstate : p+i=7+exitCarry F.reverse 0)
    (hmap : V++[4]=paddedScan F i 0 p 2) : C≠[] := by
  intro hn
  have hFnil : F=[] := by
    simpa only [hn,N152CarrySeparation.NeutralRunInverse.aligned,digits,List.reverse_nil,List.zipWith_nil_left] using hF
  have hs : p+i=7 := by
    simpa only [hFnil,List.reverse_nil,exitCarry,Nat.add_zero] using hstate
  have hh : (4:Nat)=(2+i)+p := by
    simpa only [hFnil,paddedScan,digits,exitCarry,List.reverse_append,
      List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,
      List.zipWith_cons_cons,List.zipWith_nil_left,List.headD_cons] using
      congrArg (fun X : List Nat => X.reverse.headD 0) hmap
  omega

abbrev NextElevenOneRows (D N V : List Nat) : Prop :=
  ∃ d C F, D=d::C ∧ bounded C ∧ bounded F ∧ C≠[] ∧
    ((exitCarry D.reverse 1=0 ∧ d=3 ∧ exitCarry C.reverse 1=0 ∧ F=aligned C 0 1 ∧ N=7::F ∧
        V++[4]=paddedScan F 0 0 (7+exitCarry F.reverse 0) 2) ∨
     (exitCarry D.reverse 1=0 ∧ d=7 ∧ exitCarry C.reverse 1=1 ∧ F=aligned C 0 1 ∧ N=16::F ∧
        V++[4]=paddedScan F 1 0 (6+exitCarry F.reverse 0) 2) ∨
     (exitCarry D.reverse 1=1 ∧ d=13 ∧ exitCarry C.reverse 1=0 ∧ F=aligned C 1 1 ∧ N=7::F ∧
        V++[4]=paddedScan F 0 0 (7+exitCarry F.reverse 0) 2) ∨
     (exitCarry D.reverse 1=1 ∧ d=17 ∧ exitCarry C.reverse 1=1 ∧ F=aligned C 1 1 ∧ N=16::F ∧
        V++[4]=paddedScan F 1 0 (6+exitCarry F.reverse 0) 2))

theorem phase24_four_thirteen_eleven_one_sources
    (D N V : List Nat) (hD : bounded D) (hN : bounded N)
    (hNword : N=aligned D 1 1)
    (hRows :
      (exitCarry D.reverse 1=0 ∧
        (11::V)++[4]=paddedScan N 0 0 (4+exitCarry N.reverse 0) 2) ∨
      (exitCarry D.reverse 1=1 ∧
        (11::V)++[4]=paddedScan N 1 0 (3+exitCarry N.reverse 0) 2)) :
    N=aligned D 1 1 ∧
    ((exitCarry D.reverse 1=0 ∧
        (11::V)++[4]=paddedScan N 0 0 (4+exitCarry N.reverse 0) 2) ∨
     (exitCarry D.reverse 1=1 ∧
        (11::V)++[4]=paddedScan N 1 0 (3+exitCarry N.reverse 0) 2)) ∧
      NextElevenOneRows D N V := by
  have hDne : D≠[] := by
    intro hn
    have hNnil : N=[] := by
      simpa only [hn,N152CarrySeparation.NeutralRunInverse.aligned,digits,List.reverse_nil,List.zipWith_nil_left] using hNword
    rcases hRows with h0|h1
    · have hbad : (11:Nat)=6 := by
        simpa only [hNnil,paddedScan,digits,exitCarry,List.reverse_nil,
          List.nil_append,List.zipWith_cons_cons,List.zipWith_nil_left,
          List.cons_append,List.headD_cons,Nat.reduceAdd] using
          congrArg (fun X : List Nat => X.headD 0) h0.2
      exact (by decide : (11:Nat)≠6) hbad
    · have hbad : (11:Nat)=6 := by
        simpa only [hNnil,paddedScan,digits,exitCarry,List.reverse_nil,
          List.nil_append,List.zipWith_cons_cons,List.zipWith_nil_left,
          List.cons_append,List.headD_cons,Nat.reduceAdd] using
          congrArg (fun X : List Nat => X.headD 0) h1.2
      exact (by decide : (11:Nat)≠6) hbad
  obtain ⟨d,C,hDshape⟩ : ∃ d C, D=d::C := by
    cases D with
    | nil => exact False.elim (hDne rfl)
    | cons d C => exact ⟨d,C,rfl⟩
  have hd : d≤18 := hD d (by rw [hDshape]; exact List.mem_cons_self)
  have hC : bounded C := by
    intro x hx
    apply hD x
    rw [hDshape]
    exact List.mem_cons_of_mem d hx
  let q := exitCarry C.reverse 1
  have hq : q≤1 := exit_bound C.reverse 1 (by decide)
    (fun x hx => hC x (List.mem_reverse.mp hx))
  let a := (d+1)%10+(d+q)%10
  let F := aligned C ((d+1)/10) 1
  have hNshape : N=a::F := by
    simpa only [hDshape,aligned_cons,Nat.add_zero,a,F,q] using hNword
  have ha : a≤18 := hN a (by rw [hNshape]; exact List.mem_cons_self)
  have hF : bounded F := by
    intro x hx
    apply hN x
    rw [hNshape]
    exact List.mem_cons_of_mem a hx
  let e := exitCarry F.reverse 0
  have he : e≤1 := exit_bound F.reverse 0 (by decide)
    (fun x hx => hF x (List.mem_reverse.mp hx))
  rcases hRows with h0|h1
  · have hquot : (d+q)/10=0 := by
      simpa only [hDshape,List.reverse_cons,exit_append,exitCarry,q] using h0.1
    have hcells : (a%10+(4+(a+e)/10))::
        paddedScan F (a/10) 0 ((a+e)%10) 2=11::(V++[4]) := by
      have hh := h0.2.symm
      rw [hNshape,padded_scan_cons] at hh
      simpa only [List.reverse_cons,exit_append,exitCarry,Nat.add_zero,e,
        List.cons_append] using hh
    have hhead : a%10+(4+(a+e)/10)=11 := (List.cons.inj hcells).1
    have hcut : paddedScan F (a/10) 0 ((a+e)%10) 2=V++[4] :=
      (List.cons.inj hcells).2
    have hs0 : a%10+(a+e)/10=7 :=
      Nat.add_left_cancel
        (show 4+(a%10+(a+e)/10)=4+7 from
          (Nat.add_left_comm 4 (a%10) ((a+e)/10)).trans hhead)
    have hs : (a+0)%10+(a+e)/10=7+0 := by
      simpa only [Nat.add_zero] using hs0
    have hc := four_thirteen_eleven_one_odd_choices a e 0 7 ha he (by decide)
      (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hs
    rcases hc.1 with ha7|haHigh
    · have hn : a≠9 := by rw [ha7]; decide
      have hsource := nonnine_cell_unique d 3 1 q 0 hd (by decide) (by decide) hq
        (by decide)
        (by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hquot)
        (by simpa only [Nat.add_zero,Nat.reduceMod,Nat.reduceAdd] using ha7) hn
      have hFword : F=aligned C 0 1 := by simp only [F,hsource.1,Nat.reduceAdd,Nat.reduceDiv]
      have hmod : (7+e)%10=7+e := Nat.mod_eq_of_lt (by omega)
      have hVmap : V++[4]=paddedScan F 0 0 (7+e) 2 := by
        simpa only [ha7,Nat.reduceAdd,Nat.reduceDiv,hmod] using hcut.symm
      have hCne : C≠[] := next_eleven_terminal_nonempty C F V 0 0 (7+e)
        hFword (by change (7+e)+0=7+e; omega) hVmap
      exact ⟨hNword,Or.inl h0,d,C,F,hDshape,hC,hF,hCne,
        Or.inl ⟨h0.1,hsource.1,hsource.2,hFword,
          by simpa only [ha7] using hNshape,hVmap⟩⟩
    · have ha16 : a=16 := by simpa only [Nat.reduceAdd] using haHigh
      have hn : a≠9 := by rw [ha16]; decide
      have hsource := nonnine_cell_unique d 7 1 q 1 hd (by decide) (by decide) hq
        (by decide)
        (by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hquot)
        (by simpa only [Nat.add_zero,Nat.reduceMod,Nat.reduceAdd] using ha16) hn
      have hFword : F=aligned C 0 1 := by simp only [F,hsource.1,Nat.reduceAdd,Nat.reduceDiv]
      have hmod : (16+e)%10=6+e := by omega
      have hVmap : V++[4]=paddedScan F 1 0 (6+e) 2 := by
        simpa only [ha16,Nat.reduceAdd,Nat.reduceDiv,hmod] using hcut.symm
      have hCne : C≠[] := next_eleven_terminal_nonempty C F V 0 1 (6+e)
        hFword (by change (6+e)+1=7+e; omega) hVmap
      exact ⟨hNword,Or.inl h0,d,C,F,hDshape,hC,hF,hCne,
        Or.inr (Or.inl ⟨h0.1,hsource.1,hsource.2,hFword,
          by simpa only [ha16] using hNshape,hVmap⟩)⟩
  · have hquot : (d+q)/10=1 := by
      simpa only [hDshape,List.reverse_cons,exit_append,exitCarry,q] using h1.1
    have hcells : ((a+1)%10+(3+(a+e)/10))::
        paddedScan F ((a+1)/10) 0 ((a+e)%10) 2=11::(V++[4]) := by
      have hh := h1.2.symm
      rw [hNshape,padded_scan_cons] at hh
      simpa only [List.reverse_cons,exit_append,exitCarry,e,List.cons_append] using hh
    have hhead : (a+1)%10+(3+(a+e)/10)=11 := (List.cons.inj hcells).1
    have hcut : paddedScan F ((a+1)/10) 0 ((a+e)%10) 2=V++[4] :=
      (List.cons.inj hcells).2
    have hs : (a+1)%10+(a+e)/10=7+1 :=
      Nat.add_left_cancel
        (show 3+((a+1)%10+(a+e)/10)=3+(7+1) from
          (Nat.add_left_comm 3 ((a+1)%10) ((a+e)/10)).trans hhead)
    have hc := four_thirteen_eleven_one_odd_choices a e 1 7 ha he (by decide)
      (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hs
    rcases hc.1 with ha7|haHigh
    · have hn : a≠9 := by rw [ha7]; decide
      have hsource := nonnine_cell_unique d 13 1 q 0 hd (by decide) (by decide) hq
        (by decide)
        (by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hquot)
        (by simpa only [Nat.add_zero,Nat.reduceMod,Nat.reduceAdd] using ha7) hn
      have hFword : F=aligned C 1 1 := by simp only [F,hsource.1,Nat.reduceAdd,Nat.reduceDiv]
      have hmod : (7+e)%10=7+e := Nat.mod_eq_of_lt (by omega)
      have hVmap : V++[4]=paddedScan F 0 0 (7+e) 2 := by
        simpa only [ha7,Nat.reduceAdd,Nat.reduceDiv,hmod] using hcut.symm
      have hCne : C≠[] := next_eleven_terminal_nonempty C F V 1 0 (7+e)
        hFword (by change (7+e)+0=7+e; omega) hVmap
      exact ⟨hNword,Or.inr h1,d,C,F,hDshape,hC,hF,hCne,
        Or.inr (Or.inr (Or.inl ⟨h1.1,hsource.1,hsource.2,hFword,
          by simpa only [ha7] using hNshape,hVmap⟩))⟩
    · have ha16 : a=16 := by simpa only [Nat.reduceAdd] using haHigh
      have hn : a≠9 := by rw [ha16]; decide
      have hsource := nonnine_cell_unique d 17 1 q 1 hd (by decide) (by decide) hq
        (by decide)
        (by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hquot)
        (by simpa only [Nat.add_zero,Nat.reduceMod,Nat.reduceAdd] using ha16) hn
      have hFword : F=aligned C 1 1 := by simp only [F,hsource.1,Nat.reduceAdd,Nat.reduceDiv]
      have hmod : (16+e)%10=6+e := by omega
      have hVmap : V++[4]=paddedScan F 1 0 (6+e) 2 := by
        simpa only [ha16,Nat.reduceAdd,Nat.reduceDiv,hmod] using hcut.symm
      have hCne : C≠[] := next_eleven_terminal_nonempty C F V 1 1 (6+e)
        hFword (by change (6+e)+1=7+e; omega) hVmap
      exact ⟨hNword,Or.inr h1,d,C,F,hDshape,hC,hF,hCne,
        Or.inr (Or.inr (Or.inr ⟨h1.1,hsource.1,hsource.2,hFword,
          by simpa only [ha16] using hNshape,hVmap⟩))⟩

#print axioms next_eleven_terminal_nonempty
#print axioms phase24_four_thirteen_eleven_one_sources
end PhaseTwentyFourFourThirteenElevenOneSources
end UniformCapLeftTailDynamics
