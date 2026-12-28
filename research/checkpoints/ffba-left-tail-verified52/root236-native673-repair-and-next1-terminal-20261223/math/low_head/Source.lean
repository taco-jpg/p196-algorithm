import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyOneCompleteHeadStates
import P196.UniformCapLeftTailDynamics.RootEightPhaseNineteenHeadPhysical
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyNinePrefixFilters
import Lean.PrivateName

/-! The actual phase21 head-three / phase23 head-six combination is
incompatible with the same complete phase20 and phase22 maps.
Both terminal borders are retained. The public origin theorem preserves
the complete earlier and later physical records. SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting N76UniformCapGluing
open PhaseTwentyPrefix PhaseTwentyOneCompleteHeadStates
open PhaseFourteenThirtySmallOnePrefixInverse PhaseThirtyNinePrefixFilters
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

macro "phase21_origin_scan_head_lower" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyNinePrefixFilters
    `UniformCapLeftTailDynamics.PhaseThirtyNinePrefixFilters.scan_head_lower))

namespace PhaseTwentyOneThreeSixExclusion

theorem phase20_three_zero_impossible
    (D Z : List Nat) (hD : bounded D) (hhead : D.headD 0=3)
    (hmap : phase20Prefix D=3::0::Z) : False := by
  cases D with
  | nil =>
    have hz : (0 : Nat)=3 := by simpa only [List.headD_nil] using hhead
    exact (by decide : (0 : Nat)≠3) hz
  | cons a R =>
    have ha : a=3 := by simpa only [List.headD_cons] using hhead
    subst a
    have hR : bounded R := by
      intro x hx
      exact hD x (List.mem_cons_of_mem 3 hx)
    have hr : exitCarry R.reverse 0≤1 :=
      exit_bound R.reverse 0 (by decide)
        (fun x hx => hR x (List.mem_reverse.mp hx))
    have hm : (3+exitCarry R.reverse 0)%10=
        3+exitCarry R.reverse 0 := Nat.mod_eq_of_lt (by omega)
    have hscan : paddedScan (3::R) 0 0
        (0+exitCarry (3::R).reverse 0) 8=3::0::Z := hmap
    rw [padded_scan_cons] at hscan
    have hcut : paddedScan R 0 0 (3+exitCarry R.reverse 0) 8=0::Z := by
      simpa only [Nat.add_zero,Nat.reduceDiv,hm] using
        (List.cons.inj hscan).2
    cases R with
    | nil =>
      have hz := congrArg (fun L : List Nat => L.headD 0) hcut
      change (11 : Nat)=0 at hz
      exact (by decide : (11 : Nat)≠0) hz
    | cons r T =>
      have hlo := phase21_origin_scan_head_lower
        (r::T) 0 (3+exitCarry (r::T).reverse 0)
      change 3+exitCarry (r::T).reverse 0≤
        (paddedScan (r::T) 0 0 (3+exitCarry (r::T).reverse 0) 8).headD 0 at hlo
      rw [hcut] at hlo
      simp only [List.headD_cons] at hlo
      omega

theorem phase22_three_six_sources
    (D Z : List Nat) (hD : bounded D)
    (hU : bounded (N152CarrySeparation.NeutralRunInverse.aligned D 0 1))
    (hhead : D.headD 0=3) (hr : exitCarry D.tail.reverse 1=0)
    (hmap : phase22Prefix
      (N152CarrySeparation.NeutralRunInverse.aligned D 0 1)=10::6::Z) :
    phase22Prefix
      (N152CarrySeparation.NeutralRunInverse.aligned D 0 1)=10::6::Z ∧
      ∃ T, bounded T ∧ D=3::0::T ∧ exitCarry T.reverse 1=0 := by
  refine ⟨hmap,?_⟩
  cases D with
  | nil =>
    have hz : (0 : Nat)=3 := by simpa only [List.headD_nil] using hhead
    exact False.elim ((by decide : (0 : Nat)≠3) hz)
  | cons a R =>
    have ha : a=3 := by simpa only [List.headD_cons] using hhead
    subst a
    have hR : bounded R := by
      intro x hx
      exact hD x (List.mem_cons_of_mem 3 hx)
    have hr0 : exitCarry R.reverse 1=0 := by
      simpa only [List.tail_cons] using hr
    have halign : N152CarrySeparation.NeutralRunInverse.aligned (3::R) 0 1=
        6::N152CarrySeparation.NeutralRunInverse.aligned R 0 1 := by
      rw [N152CarrySeparation.NeutralRunInverse.aligned_cons]
      simp only [hr0,Nat.add_zero,Nat.reduceMod,Nat.reduceDiv,Nat.reduceAdd]
    have hA : bounded (N152CarrySeparation.NeutralRunInverse.aligned R 0 1) := by
      intro x hx
      apply hU x
      rw [halign]
      exact List.mem_cons_of_mem 6 hx
    have hAr : exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned R 0 1).reverse 1≤1 :=
      exit_bound _ 1 (by decide)
        (fun x hx => hA x (List.mem_reverse.mp hx))
    have hm : (6+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned R 0 1).reverse 1)%10=
        6+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned R 0 1).reverse 1 :=
      Nat.mod_eq_of_lt (by omega)
    rw [halign] at hmap
    have hscan : paddedScan
        (6::N152CarrySeparation.NeutralRunInverse.aligned R 0 1) 0 1
        (4+exitCarry
          (6::N152CarrySeparation.NeutralRunInverse.aligned R 0 1).reverse 1) 4=
        10::6::Z := hmap
    rw [padded_scan_cons] at hscan
    have hcut : paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned R 0 1) 0 1
        (6+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned R 0 1).reverse 1) 4=
        6::Z := by
      simpa only [Nat.add_zero,Nat.reduceDiv,hm] using
        (List.cons.inj hscan).2
    cases R with
    | nil =>
      have hz := congrArg (fun L : List Nat => L.headD 0) hcut
      change (11 : Nat)=6 at hz
      exact False.elim ((by decide : (11 : Nat)≠6) hz)
    | cons a T =>
      have hT : bounded T := by
        intro x hx
        exact hR x (List.mem_cons_of_mem a hx)
      have hab : (a+exitCarry T.reverse 1)/10=0 := by
        simpa only [List.reverse_cons,exit_append,exitCarry] using hr0
      have hab10 : a+exitCarry T.reverse 1<10 := by omega
      have ha10 : a<10 := by omega
      have haq : a/10=0 := Nat.div_eq_of_lt ha10
      have halign2 :
          N152CarrySeparation.NeutralRunInverse.aligned (a::T) 0 1=
          (a+(a+exitCarry T.reverse 1))::
            N152CarrySeparation.NeutralRunInverse.aligned T 0 1 := by
        rw [N152CarrySeparation.NeutralRunInverse.aligned_cons]
        simp only [Nat.add_zero,Nat.mod_eq_of_lt ha10,
          Nat.mod_eq_of_lt hab10,haq]
      rw [halign2,padded_scan_cons] at hcut
      let g : Nat := a+(a+exitCarry T.reverse 1)
      have he : g%10+
          (6+(g+exitCarry
            (N152CarrySeparation.NeutralRunInverse.aligned T 0 1).reverse 1)/10)=6 := by
        simpa only [Nat.add_zero,List.reverse_cons,exit_append,exitCarry,g] using
          (List.cons.inj hcut).1
      have hq0 : (g+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned T 0 1).reverse 1)/10=0 := by
        omega
      have hg10 : g<10 := by omega
      rw [Nat.mod_eq_of_lt hg10] at he
      have hg0 : g=0 := by omega
      change a+(a+exitCarry T.reverse 1)=0 at hg0
      have ha0 : a=0 := by omega
      have ht0 : exitCarry T.reverse 1=0 := by omega
      exact ⟨T,hT,by simp only [ha0],ht0⟩

theorem phase19_three_six_impossible
    (Q : Nat → List Nat) (U : List Nat)
    (h19 : PhaseNineteenHeadTrace Q U)
    (h21 : (Q 21).headD 0=3) (h23 : (Q 23).headD 0=6) : False := by
  have h20 := h19.2.1
  have hrows := h19.2.2
  rcases hrows with ⟨ha11,hr19,_⟩|⟨_,_,h7⟩
  · rcases h20 with ⟨hW,_,hA,hm20,h22,_,_,hD,hm22,_,hheads⟩
    have hc : exitCarry (Q 21).tail.reverse 1=0 := by
      rcases hheads with ⟨_,h0⟩|⟨h7,_⟩
      · exact h0
      · exact False.elim ((by decide : (3 : Nat)≠7) (h21.symm.trans h7))
    have hWhead :
        (N152CarrySeparation.NeutralRunInverse.aligned (Q 19) 1 0).headD 0=3 := by
      cases he : Q 19 with
      | nil =>
        have hz : (0 : Nat)=11 := by
          simpa only [he,List.headD_nil] using ha11
        exact False.elim ((by decide : (0 : Nat)≠11) hz)
      | cons a R =>
        have ha : a=11 := by simpa only [he,List.headD_cons] using ha11
        have hr : exitCarry R.reverse 0=0 := by
          simpa only [he,List.tail_cons] using hr19
        rw [he,N152CarrySeparation.NeutralRunInverse.aligned_cons]
        simp only [List.headD_cons,ha,hr,Nat.add_zero,
          Nat.reduceAdd,Nat.reduceMod]
    cases he23 : Q 23 with
    | nil =>
      have hz : (0 : Nat)=6 := by simpa only [he23,List.headD_nil] using h23
      exact (by decide : (0 : Nat)≠6) hz
    | cons p Z =>
      have hp : p=6 := by simpa only [he23,List.headD_cons] using h23
      have hmap22 : phase22Prefix
          (N152CarrySeparation.NeutralRunInverse.aligned (Q 21) 0 1)=10::6::Z := by
        simpa only [h22,he23,hp] using hm22
      have hDb : bounded
          (N152CarrySeparation.NeutralRunInverse.aligned (Q 21) 0 1) := by
        simpa only [h22] using hD
      obtain ⟨_,T,_,hshape,_⟩ :=
        phase22_three_six_sources (Q 21) Z hA hDb h21 hc hmap22
      have hmap20 : phase20Prefix
          (N152CarrySeparation.NeutralRunInverse.aligned (Q 19) 1 0)=
          3::0::(T++[16]) := by
        simpa only [hshape,List.cons_append] using hm20
      exact phase20_three_zero_impossible
        (N152CarrySeparation.NeutralRunInverse.aligned (Q 19) 1 0)
        (T++[16]) hW hWhead hmap20
  · exact (by decide : (3 : Nat)≠7) (h21.symm.trans h7)

theorem phase19_phase23_six_origin
    (Q : Nat → List Nat) (U : List Nat)
    (h19 : PhaseNineteenHeadTrace Q U) (h23 : (Q 23).headD 0=6) :
    PhaseNineteenHeadTrace Q U ∧
      (Q 19).headD 0=13 ∧ exitCarry (Q 19).tail.reverse 0=0 ∧
      (Q 21).headD 0=7 := by
  refine ⟨h19,?_⟩
  rcases h19.2.2 with ⟨_,_,h3⟩|h13
  · exact False.elim (phase19_three_six_impossible Q U h19 h3 h23)
  · exact h13

theorem phase19_low_phase27_origin
    (Q : Nat → List Nat) (U : List Nat)
    (h19 : PhaseNineteenHeadTrace Q U)
    (h23 : PhaseTwentyThreeTwentySevenTrace Q (Q 23))
    (h27 : PhaseTwentySevenThirtyOneTrace Q (Q 27))
    (h27head : (Q 27).headD 0=1) (h29 : (Q 29).headD 0≠9) :
    PhaseNineteenHeadTrace Q U ∧
      PhaseTwentyThreeTwentySevenTrace Q (Q 23) ∧
      PhaseTwentySevenThirtyOneTrace Q (Q 27) ∧
      (Q 19).headD 0=13 ∧ exitCarry (Q 19).tail.reverse 0=0 ∧
      (Q 21).headD 0=7 ∧ (Q 23).headD 0=6 ∧
      PhaseTwentyThreeHeadState ((Q 23).headD 0)
        (exitCarry (Q 23).tail.reverse 1)
        ((Q 25).headD 0) (exitCarry (Q 25).tail.reverse 0)
        ((Q 27).headD 0) (exitCarry (Q 27).tail.reverse 1)
        ((Q 29).headD 0) := by
  have hcomplete := phase21_twenty_nine_complete_correlated_head_states
    Q (N152CarrySeparation.NeutralRunInverse.aligned (Q 19) 1 0)
    h19.2.1 h23 h27 h29
  have hs := hcomplete.2.2.2
  have hp6 : (Q 23).headD 0=6 := by
    have rows := hs
    simp only [PhaseTwentyThreeHeadState,List.mem_cons,List.not_mem_nil,
      or_false,Prod.mk.injEq] at rows
    rcases rows with ⟨hp,_,_,_,_,_,_⟩|⟨hp,_,_,_,_,_,_⟩|
      ⟨_,_,_,_,ha5,_,_⟩|⟨_,_,_,_,ha7,_,_⟩
    · exact hp
    · exact hp
    · exact False.elim ((by decide : (5 : Nat)≠1) (ha5.symm.trans h27head))
    · exact False.elim ((by decide : (7 : Nat)≠1) (ha7.symm.trans h27head))
  have horigin := phase19_phase23_six_origin Q U h19 hp6
  exact ⟨h19,h23,h27,horigin.2.1,horigin.2.2.1,horigin.2.2.2,hp6,hs⟩

theorem returning_low_phase27_origin
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (h27head : (Q 27).headD 0=1) (h29 : (Q 29).headD 0≠9) :
    PhaseNineteenHeadTrace Q (Q 18) ∧
      PhaseTwentyThreeTwentySevenTrace Q (Q 23) ∧
      PhaseTwentySevenThirtyOneTrace Q (Q 27) ∧
      (Q 19).headD 0=13 ∧ exitCarry (Q 19).tail.reverse 0=0 ∧
      (Q 21).headD 0=7 ∧ (Q 23).headD 0=6 ∧
      PhaseTwentyThreeHeadState ((Q 23).headD 0)
        (exitCarry (Q 23).tail.reverse 1)
        ((Q 25).headD 0) (exitCarry (Q 25).tail.reverse 0)
        ((Q 27).headD 0) (exitCarry (Q 27).tail.reverse 1)
        ((Q 29).headD 0) := by
  exact phase19_low_phase27_origin Q (Q 18)
    (returning_phase18_twenty_three_head Q h (Q 18) rfl)
    (returning_phase23_twenty_seven_prefix Q h (Q 23) rfl)
    (returning_phase27_thirty_one_prefix Q h (Q 27) rfl)
    h27head h29

#print axioms phase20_three_zero_impossible
#print axioms phase22_three_six_sources
#print axioms phase19_three_six_impossible
#print axioms phase19_phase23_six_origin
#print axioms phase19_low_phase27_origin
#print axioms returning_low_phase27_origin
end PhaseTwentyOneThreeSixExclusion
end UniformCapLeftTailDynamics
