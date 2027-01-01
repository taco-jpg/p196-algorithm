import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeFiveZeroRefinement
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyEightElevenNineExclusion
import Lean.PrivateName

/-! In the actual phase43 second5/following-zero arm, a phase49 head4
forces the SAME U=4::W to have W.head0 and following reverse1 outlet0.
The phase44 terminal16, phase46 inner word and phase48 terminal4 remain
in the preserved complete producer. No whole-head5 exclusion is asserted. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFortySixFiftyComplete
open PhaseFortyThreeFiveZeroRefinement PhaseFortyEightElevenNineExclusion
open PhaseTwelveTwoSecondNineContinuation
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

macro "ffba_k5_head4_zero_quotient_bounds" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeFiveZeroRefinement
    `UniformCapLeftTailDynamics.PhaseFortyThreeFiveZeroRefinement.zero_quotient_bounds))

macro "ffba_k5_head4_eight_reverse_zero" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeFiveZeroRefinement
    `UniformCapLeftTailDynamics.PhaseFortyThreeFiveZeroRefinement.eight_reverse_zero))

macro "ffba_k5_head4_fifteen_aligned_head" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeFiveZeroRefinement
    `UniformCapLeftTailDynamics.PhaseFortyThreeFiveZeroRefinement.fifteen_aligned_head))

macro "ffba_k5_head4_eleven_phase48_head" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeFiveZeroRefinement
    `UniformCapLeftTailDynamics.PhaseFortyThreeFiveZeroRefinement.eleven_phase48_head))

namespace PhaseFortyThreeFiveZeroHeadFour

def phase46EightResidual (G : List Nat) : List Nat :=
  List.zipWith (·+·) (digits G 0++[4+exitCarry G 0])
    ((8+exitCarry G.reverse 1)::(digits G.reverse 1).reverse)

private theorem phase46_eight_factor
    (G : List Nat) (hGr : exitCarry G.reverse 1≤1) :
    phase46Prefix (8::G)=15::phase46EightResidual G := by
  have hq := ffba_k5_head4_eight_reverse_zero (exitCarry G.reverse 1) hGr
  have hm : (8+exitCarry G.reverse 1)%10=8+exitCarry G.reverse 1 :=
    Nat.mod_eq_of_lt (by omega)
  have hhi := ffba_twelve_nine_nine_reverse_digits_cons 8 G 1
  unfold phase46Prefix phase46EightResidual
  rw [hhi]
  simp only [digits,List.reverse_cons,exit_append,exitCarry,hq,hm,
    List.cons_append,List.zipWith_cons_cons,
    Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]

/-- Target head4 fixes the actual following reverse1 outlet of A.
The target nil case is excluded by its stated head, while the complete
terminal4 equation supplies the nonempty target head calculation. -/
theorem phase48_head_four_source_reverse_zero
    (A D Z : List Nat) (hA : bounded A) (hD : bounded D)
    (hAhead : A.headD 0=15)
    (hDword : D=N152CarrySeparation.NeutralRunInverse.aligned A 1 1)
    (h48 : phase48Prefix D=Z++[4]) (hZ4 : Z.headD 0=4) :
    exitCarry A.tail.reverse 1=0 ∧ D.headD 0=11 := by
  cases A with
  | nil =>
    have hz : (0:Nat)=15 := hAhead
    exact False.elim ((by decide : (0:Nat)≠15) hz)
  | cons a S =>
    have ha : a=15 := hAhead
    subst a
    have hS : bounded S := by
      intro x hx
      exact hA x (List.mem_cons_of_mem 15 hx)
    let r := exitCarry S.reverse 1
    have hr : r≤1 := exit_bound S.reverse 1 (by decide)
      (fun x hx => hS x (List.mem_reverse.mp hx))
    let T := N152CarrySeparation.NeutralRunInverse.aligned S 1 1
    have hDshape : D=(11+r)::T := by
      have hh := hDword.trans (aligned_cons 15 S 1 1)
      change D=((15+1)%10+(15+r)%10)::T at hh
      rw [ffba_k5_head4_fifteen_aligned_head r hr] at hh
      exact hh
    have hT : bounded T := by
      intro x hx
      apply hD x
      rw [hDshape]
      exact List.mem_cons_of_mem (11+r) hx
    let v := exitCarry T.reverse 0
    have hv : v≤1 := exit_bound T.reverse 0 (by decide)
      (fun x hx => hT x (List.mem_reverse.mp hx))
    cases Z with
    | nil =>
      have hz : (0:Nat)=4 := hZ4
      exact False.elim ((by decide : (0:Nat)≠4) hz)
    | cons z R =>
      have hz4 : z=4 := hZ4
      have hh := congrArg (fun X : List Nat => X.headD 0) h48
      have he : (11+r+1)%10+(1+(11+r+v)/10)=z := by
        simpa only [hDshape,phase48Prefix,digits,List.cons_append,
          List.zipWith_cons_cons,List.headD_cons,List.reverse_cons,
          exit_append,exitCarry,v] using hh
      have hadd : 4+r=4+0 :=
        (ffba_k5_head4_eleven_phase48_head r v hr hv).symm.trans (he.trans hz4)
      have hr0 : r=0 := Nat.add_left_cancel hadd
      have hd11 : D.headD 0=11 := by
        simp only [hDshape,List.headD_cons,hr0,Nat.add_zero]
      exact ⟨hr0,hd11⟩

private theorem phase47_nine_aligned_prefix
    (T : List Nat) (hTr : exitCarry (9::T).reverse 1=0) :
    N152CarrySeparation.NeutralRunInverse.aligned (15::9::T) 1 1=
      11::9::N152CarrySeparation.NeutralRunInverse.aligned T 1 1 := by
  have hq : (9+exitCarry T.reverse 1)/10=0 := by
    simpa only [List.reverse_cons,exit_append,exitCarry] using hTr
  have ht0 : exitCarry T.reverse 1=0 := by omega
  simp only [aligned_cons,hTr,ht0,
    Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]

private theorem eight_or_nine
    (b g q : Nat) (hb : b≤9) (he : b=g%10+(8+q)) :
    b=8 ∨ b=9 := by omega

private theorem zero_source_scalar
    (w t g q v : Nat)
    (hg : g=2*w+t) (hq : q=(g+v)/10)
    (he : 8=g%10+(8+q)) :
    w=0 ∧ t=0 := by
  have hq0 : q=0 := by omega
  have hg10 : g<10 := by omega
  have hm : g%10=g := Nat.mod_eq_of_lt hg10
  have hg0 : g=0 := by omega
  omega

/-- The literal phase48 guard removes only the actual A second9 arm.
The remaining second8 gives the two zero coefficients on the SAME W.
No new suffix or independent reverse carry is selected. -/
theorem phase46_phase48_head_four_following_zero
    (W A D Z : List Nat) (hW : bounded W)
    (hV : bounded (N152CarrySeparation.NeutralRunInverse.aligned (4::W) 0 1))
    (hA : bounded A) (hD : bounded D)
    (hWr : exitCarry W.reverse 1=0)
    (hAword : A=phase46Prefix
      (N152CarrySeparation.NeutralRunInverse.aligned (4::W) 0 1))
    (hDword : D=N152CarrySeparation.NeutralRunInverse.aligned A 1 1)
    (h48 : phase48Prefix D=Z++[4]) (hZ4 : Z.headD 0=4)
    (hguard : D.headD 0=11 → D.tail.headD 0≠9) :
    W.headD 0=0 ∧ exitCarry W.tail.reverse 1=0 ∧
      A.tail.headD 0=8 ∧ exitCarry A.tail.reverse 1=0 ∧ D.headD 0=11 := by
  cases W with
  | nil =>
    have hz : (1:Nat)=0 := by
      simpa only [List.reverse_nil,exitCarry] using hWr
    exact False.elim ((by decide : (1:Nat)≠0) hz)
  | cons w R =>
    have hR : bounded R := by
      intro x hx
      exact hW x (List.mem_cons_of_mem w hx)
    let t := exitCarry R.reverse 1
    have ht : t≤1 := exit_bound R.reverse 1 (by decide)
      (fun x hx => hR x (List.mem_reverse.mp hx))
    have hqW : (w+t)/10=0 := by
      simpa only [t,List.reverse_cons,exit_append,exitCarry] using hWr
    have hsmall := ffba_k5_head4_zero_quotient_bounds w t hqW
    have hwmod : w%10=w := Nat.mod_eq_of_lt hsmall.1
    have hwtmod : (w+t)%10=w+t := Nat.mod_eq_of_lt hsmall.2
    have hwdiv : w/10=0 := Nat.div_eq_of_lt hsmall.1
    let g := 2*w+t
    let G := N152CarrySeparation.NeutralRunInverse.aligned (w::R) 0 1
    let H := N152CarrySeparation.NeutralRunInverse.aligned R 0 1
    have hg : w%10+(w+t)%10=g := by
      rw [hwmod,hwtmod]
      dsimp only [g]
      omega
    have hGshape : G=g::H := by
      have hh := aligned_cons w R 0 1
      change G=(w%10+(w+t)%10)::
        N152CarrySeparation.NeutralRunInverse.aligned R (w/10) 1 at hh
      rw [hg,hwdiv] at hh
      exact hh
    have hVshape :
        N152CarrySeparation.NeutralRunInverse.aligned (4::w::R) 0 1=8::G := by
      simpa only [G,hWr,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using
        aligned_cons 4 (w::R) 0 1
    have hG : bounded G := by
      intro x hx
      apply hV x
      rw [hVshape]
      exact List.mem_cons_of_mem 8 hx
    have hGr : exitCarry G.reverse 1≤1 := exit_bound G.reverse 1 (by decide)
      (fun x hx => hG x (List.mem_reverse.mp hx))
    have hAfull : A=15::phase46EightResidual G :=
      hAword.trans ((congrArg phase46Prefix hVshape).trans
        (phase46_eight_factor G hGr))
    have hheads := phase46_phase48_four_source_heads (w::R) A D Z
      hV hA hD hWr hAword hDword h48
    have hports := phase48_head_four_source_reverse_zero A D Z hA hD
      hheads.1 hDword h48 hZ4
    cases A with
    | nil =>
      have hz : (0:Nat)=15 := hheads.1
      exact False.elim ((by decide : (0:Nat)≠15) hz)
    | cons a S =>
      have ha : a=15 := hheads.1
      subst a
      have hSr : exitCarry S.reverse 1=0 := hports.1
      cases S with
      | nil =>
        have hz : (1:Nat)=0 := by
          simpa only [List.reverse_nil,exitCarry] using hSr
        exact False.elim ((by decide : (1:Nat)≠0) hz)
      | cons b T =>
        have hT : bounded T := by
          intro x hx
          exact hA x (List.mem_cons_of_mem 15 (List.mem_cons_of_mem b hx))
        have hqT : (b+exitCarry T.reverse 1)/10=0 := by
          simpa only [List.reverse_cons,exit_append,exitCarry] using hSr
        have hb9 : b≤9 :=
          Nat.le_of_lt_succ (ffba_k5_head4_zero_quotient_bounds b
            (exitCarry T.reverse 1) hqT).1
        have hSfull : b::T=phase46EightResidual G := (List.cons.inj hAfull).2
        have hsecond : (phase46EightResidual G).headD 0=
            g%10+(8+exitCarry G.reverse 1) := by
          rw [hGshape]
          simp only [phase46EightResidual,digits,List.cons_append,
            List.zipWith_cons_cons,List.headD_cons,Nat.add_zero]
        have hb : b=g%10+(8+exitCarry G.reverse 1) :=
          (congrArg (fun X : List Nat => X.headD 0) hSfull).trans hsecond
        have hbne9 : b≠9 := by
          intro hbeq
          have htail9 : exitCarry (9::T).reverse 1=0 := by
            simpa only [hbeq] using hSr
          have hinput9 : D=N152CarrySeparation.NeutralRunInverse.aligned
              (15::9::T) 1 1 := by
            simpa only [hbeq] using hDword
          have hD9 : D=11::9::
              N152CarrySeparation.NeutralRunInverse.aligned T 1 1 :=
            hinput9.trans (phase47_nine_aligned_prefix T htail9)
          have hsecond9 : D.tail.headD 0=9 := by
            simp only [hD9,List.tail_cons,List.headD_cons]
          exact hguard hports.2 hsecond9
        have hb8 : b=8 :=
          Or.resolve_right (eight_or_nine b g (exitCarry G.reverse 1) hb9 hb) hbne9
        have hGrword : exitCarry G.reverse 1=
            (g+exitCarry H.reverse 1)/10 := by
          simp only [hGshape,List.reverse_cons,exit_append,exitCarry]
        have he8 : 8=g%10+(8+exitCarry G.reverse 1) := by
          simpa only [hb8] using hb
        have hzero := zero_source_scalar w t g (exitCarry G.reverse 1)
          (exitCarry H.reverse 1) rfl hGrword he8
        exact ⟨hzero.1,hzero.2,hb8,hports.1,hports.2⟩

abbrev FiveZeroHeadFourTrace (Q : Nat → List Nat) : Prop :=
  FiveZeroRefinedTrace Q ∧
    ((Q 43).tail.headD 0=5 →
      exitCarry (Q 43).tail.tail.reverse 0=0 →
      (Q 49).headD 0=4 →
      FiveZeroRefinedWords Q ∧
        (Q 45).tail.tail.headD 0=0 ∧
        exitCarry (Q 45).tail.tail.tail.reverse 1=0 ∧
        (Q 47).tail.headD 0=8 ∧
        exitCarry (Q 47).tail.reverse 1=0 ∧ (Q 48).headD 0=11)

/-- All old complete words remain, and W is identified with the literal
Q45 double tail before the new zero-head and following-port conclusions. -/
theorem returning_phase39_five_six_phase49_four_following_zero
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6) :
    FiveZeroHeadFourTrace Q := by
  have hprior := returning_phase39_five_six_phase43_five_zero_refinement
    Q h hsix hp
  have h48guard := (returning_phase48_eleven_nine_exclusion Q h).2.2
  refine ⟨hprior,?_⟩
  intro hk5 hnext0 h494
  have hwords := hprior.2.2.2.2.2.2 hk5 hnext0
  have hwordsSaved := hwords
  obtain ⟨B,C,N,U,W,hCeq,hNword,hB,hC,hN,hCr,h40,h41,h42,h43,
    hm40,hm42,hrows,hL3,hL8,h45,hFive,hUword,hW,hWne,hWf,hWr,
    h44,h46,h47,h48,hmap48,hA15,hZrows,h49port⟩ := hwords
  obtain ⟨hEdges,Uold,h45old,hUold,hUoldne,hUoldr,h45r,h46old,
    hb46,hb47,hb48,hb49,hb50,hmap46,h47f,h47r,h48old,hmap48old,
    h49f,h49r,h50,hmap50⟩ := hprior.1.2.2.2.2.2.1
  have hV : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (4::W) 0 1) := by
    intro x hx
    apply hb46 x
    rw [h46,hUword]
    exact List.mem_append_left _ hx
  have hAword : Q 47=phase46Prefix
      (N152CarrySeparation.NeutralRunInverse.aligned (4::W) 0 1) :=
    h47.trans (congrArg
      (fun X : List Nat => phase46Prefix
        (N152CarrySeparation.NeutralRunInverse.aligned X 0 1)) hUword)
  have hnew := phase46_phase48_head_four_following_zero W (Q 47) (Q 48) (Q 49)
    hW hV hb47 hb48 hWr hAword h48 hmap48 h494 h48guard
  have hWactual : (Q 45).tail.tail=W := by
    simp only [h45,hUword,List.tail_cons]
  refine ⟨hwordsSaved,?_,?_,hnew.2.2.1,hnew.2.2.2.1,hnew.2.2.2.2⟩
  · simpa only [hWactual] using hnew.1
  · simpa only [hWactual] using hnew.2.1

/-- The original phase12 terminal2 and phase33 second9 premises remain
explicit; the complete second9 continuation is returned unchanged. -/
theorem returning_phase12_two_second9_five_zero_head_four
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9) :
    SecondNineContinuationTrace Q ∧ FiveZeroHeadFourTrace Q := by
  have ht := returning_phase12_two_second9_complete_continuation Q h P hrow12 h9
  exact ⟨ht,returning_phase39_five_six_phase49_four_following_zero Q h
    ht.1.2.1.2.2.1 ht.2.2.2.2.1⟩

#print axioms phase48_head_four_source_reverse_zero
#print axioms phase46_phase48_head_four_following_zero
#print axioms returning_phase39_five_six_phase49_four_following_zero
#print axioms returning_phase12_two_second9_five_zero_head_four
end PhaseFortyThreeFiveZeroHeadFour
end UniformCapLeftTailDynamics
