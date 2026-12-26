import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeFiveZeroHeadFour
import Lean.PrivateName

/-! Conditional actual-word continuation under phase49 head5.
No head-five theorem is assumed: that head remains an explicit premise.
In the literal phase47 second9 arm the SAME phase48 and phase49 words
have prefixes12,0 and5,3. The complete residual terminal4 is retained,
together with the earlier phase44 terminal16 and phase46 inner word. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFortySixFiftyComplete
open PhaseFortyThreeFiveZeroRefinement PhaseFortyThreeFiveZeroHeadFour
open PhaseTwelveTwoSecondNineContinuation
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

macro "ffba_k5_nine_phase46_eight_factor" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeFiveZeroHeadFour
    `UniformCapLeftTailDynamics.PhaseFortyThreeFiveZeroHeadFour.phase46_eight_factor))

namespace PhaseFortyThreeFiveZeroNineFollowing

def phase48TwelveZeroResidual (Y : List Nat) : List Nat :=
  List.zipWith (·+·) (digits Y 0++[2+exitCarry Y 0])
    (exitCarry Y.reverse 0::(digits Y.reverse 0).reverse)

private theorem nine_source_scalar
    (w t g q v : Nat) (ht : t≤1) (hv : v≤1)
    (hg : g=2*w+t) (hg18 : g≤18) (hq : q=(g+v)/10)
    (he : 9=g%10+(8+q)) :
    (w=0 ∧ t=1) ∨ (w=5 ∧ t=0) := by
  by_cases hsmall : g<10
  · have hm : g%10=g := Nat.mod_eq_of_lt hsmall
    have hsum : g+q=1 := by omega
    have hg1 : g≤1 := by omega
    have hq0 : q=0 := hq.trans (Nat.div_eq_of_lt (by omega))
    left
    constructor <;> omega
  · have hg10 : 10≤g := by omega
    have hquot : (g+v)/10=1 := by omega
    have hq1 : q=1 := hq.trans hquot
    have hm : g%10=g-10 := by omega
    have hgeq : g=10 := by omega
    right
    constructor <;> omega

private theorem phase48_twelve_zero_factor
    (Y : List Nat) (hY : bounded Y) :
    phase48Prefix (12::0::Y)=5::3::phase48TwelveZeroResidual Y := by
  have hq : exitCarry Y.reverse 0≤1 :=
    exit_bound Y.reverse 0 (by decide)
      (fun x hx => hY x (List.mem_reverse.mp hx))
  have hqdiv : exitCarry Y.reverse 0/10=0 :=
    Nat.div_eq_of_lt (by omega)
  have hqmod : exitCarry Y.reverse 0%10=exitCarry Y.reverse 0 :=
    Nat.mod_eq_of_lt (by omega)
  have hzero : exitCarry (0::Y).reverse 0=0 := by
    rw [List.reverse_cons,exit_append]
    change (0+exitCarry Y.reverse 0)/10=0
    simpa only [Nat.zero_add] using hqdiv
  have hrev : exitCarry (12::0::Y).reverse 0=1 := by
    rw [List.reverse_cons,exit_append]
    change (12+exitCarry (0::Y).reverse 0)/10=1
    simp only [hzero,Nat.reduceAdd,Nat.reduceDiv]
  have hhi12 : (digits (12::0::Y).reverse 0).reverse=
      2::(digits (0::Y).reverse 0).reverse := by
    have hh := ffba_twelve_nine_nine_reverse_digits_cons 12 (0::Y) 0
    simpa only [hzero,Nat.reduceAdd,Nat.reduceMod] using hh
  have hhi0 : (digits (0::Y).reverse 0).reverse=
      exitCarry Y.reverse 0::(digits Y.reverse 0).reverse := by
    have hh := ffba_twelve_nine_nine_reverse_digits_cons 0 Y 0
    simpa only [Nat.zero_add,hqmod] using hh
  simp only [phase48Prefix,phase48TwelveZeroResidual,hrev,hhi12,hhi0,
    digits,exitCarry,List.cons_append,List.zipWith_cons_cons,
    Nat.zero_add,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]

/-- The literal target head5 fixes the actual following reverse1 carry
of the source A. All head arithmetic uses the bounded actual D tail. -/
theorem phase48_head_five_source_reverse_one
    (A D Z : List Nat) (hA : bounded A) (hD : bounded D)
    (hAhead : A.headD 0=15)
    (hDword : D=N152CarrySeparation.NeutralRunInverse.aligned A 1 1)
    (h48 : phase48Prefix D=Z++[4]) (hZ5 : Z.headD 0=5) :
    exitCarry A.tail.reverse 1=1 ∧ D.headD 0=12 := by
  cases A with
  | nil =>
    have hz : (0:Nat)=15 := hAhead
    exact False.elim ((by decide : (0:Nat)≠15) hz)
  | cons a S =>
    have ha : a=15 := hAhead
    rcases ha with rfl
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
      have hz : (0:Nat)=5 := hZ5
      exact False.elim ((by decide : (0:Nat)≠5) hz)
    | cons z R =>
      have hz5 : z=5 := hZ5
      have hh := congrArg (fun X : List Nat => X.headD 0) h48
      have he : (11+r+1)%10+(1+(11+r+v)/10)=z := by
        simpa only [hDshape,phase48Prefix,digits,List.cons_append,
          List.zipWith_cons_cons,List.headD_cons,List.reverse_cons,
          exit_append,exitCarry,v] using hh
      have hadd : 4+r=4+1 :=
        (ffba_k5_head4_eleven_phase48_head r v hr hv).symm.trans (he.trans hz5)
      have hr1 : r=1 := Nat.add_left_cancel hadd
      have hd12 : D.headD 0=12 := by
        simp only [hDshape,List.headD_cons,hr1,Nat.reduceAdd]
      exact ⟨hr1,hd12⟩

/-- The complete phase48 equation distinguishes the empty and singleton
target cuts. T, Y and R are the literal remaining words; no fresh carry
witness replaces either actual source port. The residual is R++[4]. -/
theorem phase47_nine_head_five_words
    (A D Z : List Nat) (hA : bounded A) (hD : bounded D) (hZ : bounded Z)
    (hAhead : A.headD 0=15) (hA9 : A.tail.headD 0=9)
    (hAf : exitCarry A 1=1) (hZf : exitCarry Z 1=0)
    (hDword : D=N152CarrySeparation.NeutralRunInverse.aligned A 1 1)
    (h48 : phase48Prefix D=Z++[4]) (hZ5 : Z.headD 0=5) :
    ∃ T Y R,
      A=15::9::T ∧ bounded T ∧ exitCarry T 1=1 ∧
      exitCarry T.reverse 1=1 ∧
      Y=N152CarrySeparation.NeutralRunInverse.aligned T 1 1 ∧ bounded Y ∧
      D=12::0::Y ∧ Z=5::3::R ∧ bounded R ∧ exitCarry R 0=0 ∧
      phase48TwelveZeroResidual Y=R++[4] := by
  have hports := phase48_head_five_source_reverse_one A D Z hA hD
    hAhead hDword h48 hZ5
  cases A with
  | nil =>
    have hz : (0:Nat)=15 := hAhead
    exact False.elim ((by decide : (0:Nat)≠15) hz)
  | cons a S =>
    have ha : a=15 := hAhead
    rcases ha with rfl
    cases S with
    | nil =>
      have hz : (0:Nat)=9 := hA9
      exact False.elim ((by decide : (0:Nat)≠9) hz)
    | cons b T =>
      have hb : b=9 := hA9
      rcases hb with rfl
      have hT : bounded T := by
        intro x hx
        exact hA x (List.mem_cons_of_mem 15 (List.mem_cons_of_mem 9 hx))
      have ht : exitCarry T.reverse 1≤1 :=
        exit_bound T.reverse 1 (by decide)
          (fun x hx => hT x (List.mem_reverse.mp hx))
      have hq : (9+exitCarry T.reverse 1)/10=1 := by
        simpa only [List.tail_cons,List.reverse_cons,exit_append,exitCarry]
          using hports.1
      have hTr : exitCarry T.reverse 1=1 := by omega
      have hTf : exitCarry T 1=1 := by
        simpa only [exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hAf
      let Y := N152CarrySeparation.NeutralRunInverse.aligned T 1 1
      have hSr : exitCarry (9::T).reverse 1=1 := hports.1
      have hDshape : D=12::0::Y := by
        simpa only [aligned_cons,hSr,hTr,Y,
          Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using hDword
      have hY : bounded Y := by
        intro x hx
        apply hD x
        rw [hDshape]
        exact List.mem_cons_of_mem 12 (List.mem_cons_of_mem 0 hx)
      have hmap : phase48Prefix (12::0::Y)=Z++[4] :=
        (congrArg phase48Prefix hDshape).symm.trans h48
      have hfull : 5::3::phase48TwelveZeroResidual Y=Z++[4] :=
        (phase48_twelve_zero_factor Y hY).symm.trans hmap
      cases Z with
      | nil =>
        have hh := congrArg (fun X : List Nat => X.headD 0) hfull
        have hz : (5:Nat)=4 := by
          simpa only [List.nil_append,List.headD_cons] using hh
        exact False.elim ((by decide : (5:Nat)≠4) hz)
      | cons z V =>
        have hh := congrArg (fun X : List Nat => X.headD 0) hfull
        have hz : z=5 := by
          simpa only [List.cons_append,List.headD_cons] using hh.symm
        rcases hz with rfl
        cases V with
        | nil =>
          have hh := congrArg (fun X : List Nat => X.tail.headD 0) hfull
          have hz : (3:Nat)=4 := by
            simpa only [List.cons_append,List.nil_append,List.tail_cons,
              List.headD_cons] using hh
          exact False.elim ((by decide : (3:Nat)≠4) hz)
        | cons z R =>
          have hh := congrArg (fun X : List Nat => X.tail.headD 0) hfull
          have hz : z=3 := by
            simpa only [List.cons_append,List.tail_cons,List.headD_cons] using hh.symm
          rcases hz with rfl
          have hcat : 5::3::phase48TwelveZeroResidual Y=5::3::(R++[4]) := by
            simpa only [List.cons_append] using hfull
          have hfirst := List.cons.inj hcat
          have hsecond := List.cons.inj hfirst.2
          have hR : bounded R := by
            intro x hx
            exact hZ x (List.mem_cons_of_mem 5 (List.mem_cons_of_mem 3 hx))
          have hRf : exitCarry R 0=0 := by
            simpa only [exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hZf
          exact ⟨T,Y,R,rfl,hT,hTf,hTr,rfl,hY,hDshape,rfl,hR,hRf,hsecond.2⟩

/-- The actual phase47 second9 restricts the SAME W coefficients.
The quotient split is isolated from the complete-word context. -/
theorem phase46_second_nine_source_rows
    (W A : List Nat) (hW : bounded W)
    (hV : bounded (N152CarrySeparation.NeutralRunInverse.aligned (4::W) 0 1))
    (hWr : exitCarry W.reverse 1=0)
    (hAword : A=phase46Prefix
      (N152CarrySeparation.NeutralRunInverse.aligned (4::W) 0 1))
    (hA9 : A.tail.headD 0=9) :
    (W.headD 0=0 ∧ exitCarry W.tail.reverse 1=1) ∨
      (W.headD 0=5 ∧ exitCarry W.tail.reverse 1=0) := by
  cases W with
  | nil =>
    have hz : (1:Nat)=0 := by
      simpa only [List.reverse_nil,exitCarry] using hWr
    exact False.elim ((by decide : (1:Nat)≠0) hz)
  | cons w P =>
    have hP : bounded P := by
      intro x hx
      exact hW x (List.mem_cons_of_mem w hx)
    let t := exitCarry P.reverse 1
    have ht : t≤1 := exit_bound P.reverse 1 (by decide)
      (fun x hx => hP x (List.mem_reverse.mp hx))
    have hqW : (w+t)/10=0 := by
      simpa only [t,List.reverse_cons,exit_append,exitCarry] using hWr
    have hsmall := ffba_k5_head4_zero_quotient_bounds w t hqW
    have hwmod : w%10=w := Nat.mod_eq_of_lt hsmall.1
    have hwtmod : (w+t)%10=w+t := Nat.mod_eq_of_lt hsmall.2
    have hwdiv : w/10=0 := Nat.div_eq_of_lt hsmall.1
    let g := 2*w+t
    let G := N152CarrySeparation.NeutralRunInverse.aligned (w::P) 0 1
    let H := N152CarrySeparation.NeutralRunInverse.aligned P 0 1
    have hg : w%10+(w+t)%10=g := by
      rw [hwmod,hwtmod]
      dsimp only [g]
      omega
    have hGshape : G=g::H := by
      have hh := aligned_cons w P 0 1
      change G=(w%10+(w+t)%10)::
        N152CarrySeparation.NeutralRunInverse.aligned P (w/10) 1 at hh
      rw [hg,hwdiv] at hh
      exact hh
    have hVshape :
        N152CarrySeparation.NeutralRunInverse.aligned (4::w::P) 0 1=8::G := by
      simpa only [G,hWr,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using
        aligned_cons 4 (w::P) 0 1
    have hG : bounded G := by
      intro x hx
      apply hV x
      rw [hVshape]
      exact List.mem_cons_of_mem 8 hx
    have hg18 : g≤18 := by
      apply hG g
      rw [hGshape]
      exact List.mem_cons_self
    have hH : bounded H := by
      intro x hx
      apply hG x
      rw [hGshape]
      exact List.mem_cons_of_mem g hx
    have hv : exitCarry H.reverse 1≤1 := exit_bound H.reverse 1 (by decide)
      (fun x hx => hH x (List.mem_reverse.mp hx))
    have hGr : exitCarry G.reverse 1≤1 := exit_bound G.reverse 1 (by decide)
      (fun x hx => hG x (List.mem_reverse.mp hx))
    have hAfull : A=15::phase46EightResidual G :=
      hAword.trans ((congrArg phase46Prefix hVshape).trans
        (ffba_k5_nine_phase46_eight_factor G hGr))
    have hsecond : (phase46EightResidual G).headD 0=
        g%10+(8+exitCarry G.reverse 1) := by
      rw [hGshape]
      simp only [phase46EightResidual,digits,List.cons_append,
        List.zipWith_cons_cons,List.headD_cons,Nat.add_zero]
    have hAhead : A.tail.headD 0=(phase46EightResidual G).headD 0 := by
      simpa only [List.tail_cons] using
        congrArg (fun X : List Nat => X.tail.headD 0) hAfull
    have he9 : 9=g%10+(8+exitCarry G.reverse 1) :=
      hA9.symm.trans (hAhead.trans hsecond)
    have hGrword : exitCarry G.reverse 1=(g+exitCarry H.reverse 1)/10 := by
      simp only [hGshape,List.reverse_cons,exit_append,exitCarry]
    have hrows := nine_source_scalar w t g (exitCarry G.reverse 1)
      (exitCarry H.reverse 1) ht hv rfl hg18 hGrword he9
    simpa only [List.headD_cons,List.tail_cons,t] using hrows

abbrev FiveZeroNineFollowingWords (Q : Nat → List Nat) : Prop :=
  ∃ T Y R,
    FiveZeroRefinedWords Q ∧
    Q 47=15::9::T ∧ bounded T ∧ exitCarry T 1=1 ∧
    exitCarry T.reverse 1=1 ∧
    Y=N152CarrySeparation.NeutralRunInverse.aligned T 1 1 ∧ bounded Y ∧
    Q 48=12::0::Y ∧ Q 49=5::3::R ∧ bounded R ∧ exitCarry R 0=0 ∧
    phase48TwelveZeroResidual Y=R++[4] ∧
    (((Q 45).tail.tail.headD 0=0 ∧
        exitCarry (Q 45).tail.tail.tail.reverse 1=1) ∨
      ((Q 45).tail.tail.headD 0=5 ∧
        exitCarry (Q 45).tail.tail.tail.reverse 1=0))

abbrev FiveZeroNineFollowingTrace (Q : Nat → List Nat) : Prop :=
  FiveZeroHeadFourTrace Q ∧
    ((Q 43).tail.headD 0=5 →
      exitCarry (Q 43).tail.tail.reverse 0=0 →
      (Q 49).headD 0=5 →
      FiveZeroRefinedWords Q ∧ exitCarry (Q 47).tail.reverse 1=1 ∧
        (Q 48).headD 0=12 ∧
        ((Q 47).tail.headD 0=9 → FiveZeroNineFollowingWords Q))

/-- The original full producer is returned before the conditional
refinement. The phase47 forward inlet is1, and its literal suffix T
inherits that inlet; the phase49 suffix R has forward inlet0. -/
theorem returning_phase39_five_six_phase49_five_nine_following
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6) :
    FiveZeroNineFollowingTrace Q := by
  have hprior := returning_phase39_five_six_phase49_four_following_zero Q h hsix hp
  refine ⟨hprior,?_⟩
  intro hk5 hnext0 h495
  have hwords := hprior.1.2.2.2.2.2.2 hk5 hnext0
  have hwordsSaved := hwords
  obtain ⟨B,C,N,U,W,hCeq,hNword,hB,hC,hN,hCr,h40,h41,h42,h43,
    hm40,hm42,hrows,hL3,hL8,h45,hFive,hUword,hW,hWne,hWf,hWr,
    h44,h46,h47,h48,hmap48,hA15,hZrows,h49port⟩ := hwords
  obtain ⟨hEdges,Uold,h45old,hUold,hUoldne,hUoldr,h45r,h46old,
    hb46,hb47,hb48,hb49,hb50,hmap46,h47f,h47r,h48old,hmap48old,
    h49f,h49r,h50,hmap50⟩ := hprior.1.1.2.2.2.2.2.1
  have hports := phase48_head_five_source_reverse_one
    (Q 47) (Q 48) (Q 49) hb47 hb48 hA15 h48 hmap48 h495
  refine ⟨hwordsSaved,hports.1,hports.2,?_⟩
  intro h479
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
  have hsourceRows := phase46_second_nine_source_rows W (Q 47)
    hW hV hWr hAword h479
  obtain ⟨T,Y,R,hAshape,hT,hTf,hTr,hYword,hY,hDshape,hZshape,hR,hRf,hres⟩ :=
    phase47_nine_head_five_words (Q 47) (Q 48) (Q 49) hb47 hb48 hb49
      hA15 h479 h47f h49f h48 hmap48 h495
  have hWactual : (Q 45).tail.tail=W := by
    simp only [h45,hUword,List.tail_cons]
  have hactualRows :
      (((Q 45).tail.tail.headD 0=0 ∧
          exitCarry (Q 45).tail.tail.tail.reverse 1=1) ∨
        ((Q 45).tail.tail.headD 0=5 ∧
          exitCarry (Q 45).tail.tail.tail.reverse 1=0)) := by
    simpa only [hWactual] using hsourceRows
  exact ⟨T,Y,R,hwordsSaved,hAshape,hT,hTf,hTr,hYword,hY,hDshape,
    hZshape,hR,hRf,hres,hactualRows⟩

/-- The original phase12 terminal2 and phase33 second9 remain explicit.
The conditional phase49 head5 premise is not replaced by a pending
supplier, and the complete prior second9 continuation is retained. -/
theorem returning_phase12_two_second9_five_zero_nine_following
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9) :
    SecondNineContinuationTrace Q ∧ FiveZeroNineFollowingTrace Q := by
  have ht := returning_phase12_two_second9_complete_continuation Q h P hrow12 h9
  exact ⟨ht,returning_phase39_five_six_phase49_five_nine_following Q h
    ht.1.2.1.2.2.1 ht.2.2.2.2.1⟩

#print axioms phase48_head_five_source_reverse_one
#print axioms phase47_nine_head_five_words
#print axioms phase46_second_nine_source_rows
#print axioms returning_phase39_five_six_phase49_five_nine_following
#print axioms returning_phase12_two_second9_five_zero_nine_following
end PhaseFortyThreeFiveZeroNineFollowing
end UniformCapLeftTailDynamics
