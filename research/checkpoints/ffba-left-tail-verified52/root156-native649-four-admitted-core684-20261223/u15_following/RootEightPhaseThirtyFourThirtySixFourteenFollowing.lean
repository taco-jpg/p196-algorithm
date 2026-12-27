import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyFourFifthEighteenPreimages
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenThirteenFifteenFollowing

/-! Necessary preceding rows for the actual u15 branch. The same
phase34 terminal10 and phase36 terminal4 maps are retained, together
with the whole preceding and following physical producers. No finite
word-length bound or new exclusion is assumed. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseEighteenPrefix PhaseThirtyFiveOnePullback
open PhaseThirtySixPrefixBounds PhaseThirtySixCommonInverseSources
open PhaseThirtyThreeTwelveCoupledTrace
open PhaseThirtyFourThirtySixCommonSources PhaseThirtyFourThirtySixFifthEighteen
open PhaseThirtyFourFifthEighteenPreimages
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenThirteenFifteenFollowing
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseThirtyFourThirtySixFourteenFollowing

macro "fourteen_append_ten_ne_nil" : term =>
  `(_private.P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyFourThirtySixFifthEighteen.0.UniformCapLeftTailDynamics.PhaseThirtyFourThirtySixFifthEighteen.append_ten_ne_nil)
macro "fourteen_nine_zero_source" : term =>
  `(_private.P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyFourThirtySixFifthEighteen.0.UniformCapLeftTailDynamics.PhaseThirtyFourThirtySixFifthEighteen.nine_zero_target_source_scalar)
macro "fourteen_eighteen_eighteen_source" : term =>
  `(_private.P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyFourFifthEighteenPreimages.0.UniformCapLeftTailDynamics.PhaseThirtyFourFifthEighteenPreimages.phase34_eighteen_eighteen_scalar)
macro "fourteen_odd_source_choices" : term =>
  `(_private.P196.UniformCapLeftTailDynamics.RootEightPhaseThirtySixCommonInverseSources.0.UniformCapLeftTailDynamics.PhaseThirtySixCommonInverseSources.odd_source_state_choices)

private theorem phase34_eighteen_twelve_source
    (a r : Nat) (ha : a≤18) (hr : r≤1)
    (hcell : (a+1)%10+(18+(a+r)/10)%10=12) :
    (a=3 ∨ a=12) ∧ (a+1)/10=a/10 := by
  by_cases ha9 : a<9
  · have hq : (a+r)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : (a+1)%10=a+1 := Nat.mod_eq_of_lt (by omega)
    simp only [hq,hm,Nat.add_zero,Nat.reduceMod] at hcell
    have ha3 : a=3 := by omega
    subst a
    exact ⟨Or.inl rfl,by decide⟩
  · by_cases heq : a=9
    · subst a
      have hrs : r=0 ∨ r=1 := by omega
      rcases hrs with rfl | rfl <;>
        simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hcell
      all_goals omega
    · have ha10 : 10≤a := by omega
      have hq : (a+r)/10=1 := by omega
      have hm : (a+1)%10=a+1-10 := by omega
      simp only [hq,hm,Nat.reduceAdd,Nat.reduceMod] at hcell
      have ha12 : a=12 := by omega
      subst a
      exact ⟨Or.inr rfl,by decide⟩

private theorem phase34_nine_twelve_following_lower
    (C T : List Nat) (hC : bounded C)
    (hCr : exitCarry C.reverse 1=0) (hTne : T≠[])
    (hmap : phase34AfterCell 9 C=(12::T)++[10]) :
    3≤T.headD 0 := by
  cases C with
  | nil =>
    have hempty : ([] : List Nat)=T++[10] := by
      simpa only [phase34AfterCell,digits,exitCarry,List.reverse_nil,
        List.nil_append,List.cons_append,List.zipWith_cons_cons,
        List.zipWith_nil_left,List.tail_cons]
        using congrArg List.tail hmap
    exact False.elim (fourteen_append_ten_ne_nil T hempty.symm)
  | cons c G =>
    have hG : bounded G := fun x hx => hC x (List.mem_cons_of_mem c hx)
    have hq : (c+exitCarry G.reverse 1)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hCr
    have hcell : c%10+9=12 := by
      simpa only [phase34AfterCell,digits,hCr,Nat.reduceDiv,
        Nat.add_zero,Nat.reduceMod,List.cons_append,
        List.zipWith_cons_cons,List.headD_cons]
        using congrArg (fun L : List Nat => L.headD 0) hmap
    have hc3 : c=3 :=
      fourteen_nine_zero_source c (exitCarry G.reverse 1) 12 hq hcell
    subst c
    have hcut : phase34AfterCell 3 G=T++[10] := by
      have hh := hmap
      rw [fifth18_phase34_cell_cons 9 3 G (by decide)] at hh
      simpa only [List.cons_append] using (List.cons.inj hh).2
    exact phase34_remainder_pad_target_head_lower 3 G T hG
      (by decide) hTne hcut

private theorem phase34_eighteen_twelve_following_lower
    (C T : List Nat) (hC : bounded C) (hTne : T≠[])
    (hmap : phase34AfterCell 18 C=(12::T)++[10]) :
    2≤T.headD 0 := by
  cases C with
  | nil =>
    have hempty : ([] : List Nat)=T++[10] := by
      simpa only [phase34AfterCell,digits,exitCarry,List.reverse_nil,
        List.nil_append,List.cons_append,List.zipWith_cons_cons,
        List.zipWith_nil_left,List.tail_cons]
        using congrArg List.tail hmap
    exact False.elim (fourteen_append_ten_ne_nil T hempty.symm)
  | cons c G =>
    have hc : c≤18 := hC c List.mem_cons_self
    have hG : bounded G := fun x hx => hC x (List.mem_cons_of_mem c hx)
    have hrG : exitCarry G.reverse 1≤1 :=
      exit_bound G.reverse 1 (by decide)
        (fun x hx => hG x (List.mem_reverse.mp hx))
    have hcell : (c+1)%10+(18+(c+exitCarry G.reverse 1)/10)%10=12 := by
      simpa only [phase34AfterCell,digits,List.reverse_cons,exit_append,
        exitCarry,List.cons_append,List.zipWith_cons_cons,List.headD_cons,
        Nat.reduceDiv]
        using congrArg (fun L : List Nat => L.headD 0) hmap
    have hrows := phase34_eighteen_twelve_source c
      (exitCarry G.reverse 1) hc hrG hcell
    have hcut : phase34AfterCell c G=T++[10] := by
      have hh := hmap
      rw [fifth18_phase34_cell_cons 18 c G
        (by simpa only [Nat.reduceDiv] using hrows.2)] at hh
      simpa only [List.cons_append] using (List.cons.inj hh).2
    have hbnds : 2≤c%10 ∧ c%10≤8 := by
      rcases hrows.1 with h3 | h12
      · simpa only [h3,Nat.reduceMod] using
          (show (2:Nat)≤3 ∧ 3≤8 by decide)
      · simpa only [h12,Nat.reduceMod] using
          (show (2:Nat)≤2 ∧ 2≤8 by decide)
    exact Nat.le_trans hbnds.1
      (phase34_remainder_pad_target_head_lower c G T hG hbnds.2 hTne hcut)

/-- The terminal10 cut after outputs11,18,12 supplies the lower bound
on the same following target, including all empty-source borders. -/
theorem phase34_eleven_eighteen_twelve_following_lower
    (m : Nat) (M T : List Nat) (hm : m=2 ∨ m=11)
    (hM : bounded M) (hTne : T≠[])
    (hmap : phase34AfterCell m M=(11::18::12::T)++[10]) :
    2≤T.headD 0 := by
  cases M with
  | nil =>
    have hempty : ([] : List Nat)=(18::12::T)++[10] := by
      simpa only [phase34AfterCell,digits,exitCarry,List.reverse_nil,
        List.nil_append,List.cons_append,List.zipWith_cons_cons,
        List.zipWith_nil_left,List.tail_cons]
        using congrArg List.tail hmap
    exact False.elim (fourteen_append_ten_ne_nil (18::12::T) hempty.symm)
  | cons a H =>
    have ha : a≤18 := hM a List.mem_cons_self
    have hH : bounded H := fun x hx => hM x (List.mem_cons_of_mem a hx)
    have hrH : exitCarry H.reverse 1≤1 :=
      exit_bound H.reverse 1 (by decide)
        (fun x hx => hH x (List.mem_reverse.mp hx))
    have hcell :
        (a+m/10)%10+(m+(a+exitCarry H.reverse 1)/10)%10=11 := by
      simpa only [phase34AfterCell,digits,List.reverse_cons,exit_append,
        exitCarry,List.cons_append,List.zipWith_cons_cons,List.headD_cons]
        using congrArg (fun L : List Nat => L.headD 0) hmap
    have hrows := fifth18_first_eleven_source m a
      (exitCarry H.reverse 1) hm ha hrH hcell
    have hcut : phase34AfterCell a H=(18::12::T)++[10] := by
      have hh := hmap
      rw [fifth18_phase34_cell_cons m a H hrows.2] at hh
      simpa only [List.cons_append] using (List.cons.inj hh).2
    cases H with
    | nil =>
      have hempty : ([] : List Nat)=(12::T)++[10] := by
        simpa only [phase34AfterCell,digits,exitCarry,List.reverse_nil,
          List.nil_append,List.cons_append,List.zipWith_cons_cons,
          List.zipWith_nil_left,List.tail_cons]
          using congrArg List.tail hcut
      exact False.elim (fourteen_append_ten_ne_nil (12::T) hempty.symm)
    | cons b C =>
      have hb : b≤18 := hH b List.mem_cons_self
      have hC : bounded C := fun x hx => hH x (List.mem_cons_of_mem b hx)
      have hrC : exitCarry C.reverse 1≤1 :=
        exit_bound C.reverse 1 (by decide)
          (fun x hx => hC x (List.mem_reverse.mp hx))
      rcases hrows.1 with ⟨_,ha9,hHr⟩ | ha18
      · subst a
        have hq : (b+exitCarry C.reverse 1)/10=0 := by
          simpa only [List.reverse_cons,exit_append,exitCarry] using hHr
        have hhead : b%10+9=18 := by
          simpa only [phase34AfterCell,digits,hHr,Nat.reduceDiv,
            Nat.add_zero,Nat.reduceMod,List.cons_append,
            List.zipWith_cons_cons,List.headD_cons]
            using congrArg (fun L : List Nat => L.headD 0) hcut
        have hb9 : b=9 :=
          fourteen_nine_zero_source b (exitCarry C.reverse 1) 18 hq hhead
        subst b
        have hCr : exitCarry C.reverse 1=0 := by omega
        have htail : phase34AfterCell 9 C=(12::T)++[10] := by
          have hh := hcut
          rw [fifth18_phase34_cell_cons 9 9 C (by decide)] at hh
          simpa only [List.cons_append] using (List.cons.inj hh).2
        exact Nat.le_trans (by decide : (2:Nat)≤3)
          (phase34_nine_twelve_following_lower C T hC hCr hTne htail)
      · subst a
        have hhead :
            (b+1)%10+(18+(b+exitCarry C.reverse 1)/10)%10=18 := by
          simpa only [phase34AfterCell,digits,List.reverse_cons,exit_append,
            exitCarry,List.cons_append,List.zipWith_cons_cons,List.headD_cons,
            Nat.reduceDiv]
            using congrArg (fun L : List Nat => L.headD 0) hcut
        have hb18 := fourteen_eighteen_eighteen_source b
          (exitCarry C.reverse 1) hb hrC hhead
        subst b
        have htail : phase34AfterCell 18 C=(12::T)++[10] := by
          have hh := hcut
          rw [fifth18_phase34_cell_cons 18 18 C (by decide)] at hh
          simpa only [List.cons_append] using (List.cons.inj hh).2
        exact phase34_eighteen_twelve_following_lower C T hC hTne htail


private theorem aligned_five_fourteen_source
    (a r v : Nat) (ha : a≤18) (hr : r≤1)
    (hsource : (a+r)/10=1) (hv : v=5 ∨ v=14)
    (hhead : v=(a+1)%10+(a+r)%10) :
    (a=12 ∧ r=0 ∧ v=5) ∨ (a=16 ∧ r=1 ∧ v=14) := by
  have ha9 : 9≤a := by omega
  have hane : a≠9 := by
    intro heq
    have hr1 : r=1 := by omega
    have hv0 : v=0 := by
      simpa only [heq,hr1,Nat.reduceAdd,Nat.reduceMod] using hhead
    rcases hv with hv5 | hv14 <;> omega
  have ha10 : 10≤a := by omega
  have hm1 : (a+1)%10=a+1-10 := by omega
  have hmr : (a+r)%10=a+r-10 := by omega
  have hlin : v+19=2*a+r := by
    rw [hm1,hmr] at hhead
    omega
  rcases hv with hv5 | hv14
  · exact Or.inl ⟨by omega,by omega,hv5⟩
  · exact Or.inr ⟨by omega,by omega,hv14⟩

abbrev FourteenSixthSources (U E D : List Nat) : Prop :=
  ∃ (e v : Nat) (F R : List Nat),
    E=e::F ∧ bounded F ∧ F≠[] ∧ bounded R ∧ R≠[] ∧
    R=N152CarrySeparation.NeutralRunInverse.aligned F 1 1 ∧ exitCarry F 1=1 ∧
    ((e=12 ∧ exitCarry F.reverse 1=0 ∧ v=5) ∨
      (e=16 ∧ exitCarry F.reverse 1=1 ∧ v=14)) ∧
    U=14::10::5::3::18::v::R ∧
    D++[4]=phase36Scan R (v/10) ((v+exitCarry R.reverse 0)%10) ∧
    (v+exitCarry R.reverse 0)%10+v/10=5+exitCarry R.reverse 0 ∧
    (14::D)++[4]=phase36Scan (v::R) 1
      ((18+exitCarry (v::R).reverse 0)%10)

/-- The sixth source12/16 and reflected port0/1 are correlated on
the same original suffix, with both complete terminal4 residuals. -/
theorem phase36_fifth_eighteen_fourteen_sources
    (U E D : List Nat) (hU : bounded U) (hE : bounded E)
    (hEf : exitCarry E 1=1) (hEr : exitCarry E.reverse 1=1)
    (hUword : U=14::10::5::3::18::N152CarrySeparation.NeutralRunInverse.aligned E 1 1)
    (hmap : phase18Prefix U=(8::6::6::8::12::14::D)++[4]) :
    FourteenSixthSources U E D := by
  obtain ⟨a0,a1,a2,a3,b,v,R,hUfull,hR,hRne,ha0,ha1,ha2,ha3,
    hb,hv,hbi,hvi,hcut,hbefore,hfinal,hafter,hquot⟩ :=
    phase36_eight_six_six_eight_twelve_continuation_sources U D 14 hU
      (Or.inr (Or.inl rfl)) hmap
  have hb18 : b=18 := by
    simpa only [hUword,List.tail_cons,List.headD_cons] using
      (congrArg (fun L : List Nat => L.tail.tail.tail.tail.headD 0) hUfull).symm
  have hAligned : N152CarrySeparation.NeutralRunInverse.aligned E 1 1=v::R := by
    simpa only [hUword,List.tail_cons] using
      congrArg (fun L : List Nat => L.tail.tail.tail.tail.tail) hUfull
  have hvset : v=5 ∨ v=14 := by
    simpa only [Nat.reduceSub] using hv
  cases E with
  | nil =>
    have hbad : ([] : List Nat)=v::R := hAligned
    cases hbad
  | cons e F =>
    have he : e≤18 := hE e List.mem_cons_self
    have hF : bounded F := fun x hx => hE x (List.mem_cons_of_mem e hx)
    have hrF : exitCarry F.reverse 1≤1 :=
      exit_bound F.reverse 1 (by decide)
        (fun x hx => hF x (List.mem_reverse.mp hx))
    have hsource : (e+exitCarry F.reverse 1)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hEr
    have hhead : v=(e+1)%10+(e+exitCarry F.reverse 1)%10 := by
      simpa only [aligned_cons,List.headD_cons] using
        (congrArg (fun L : List Nat => L.headD 0) hAligned).symm
    have hrows := aligned_five_fourteen_source e (exitCarry F.reverse 1) v
      he hrF hsource hvset hhead
    have hi : (e+1)/10=1 := by
      rcases hrows with h12 | h16
      · simpa only [h12.1] using (show (12+1)/10=1 by decide)
      · simpa only [h16.1] using (show (16+1)/10=1 by decide)
    have hRword : R=N152CarrySeparation.NeutralRunInverse.aligned F 1 1 := by
      simpa only [aligned_cons,List.tail_cons,hi] using
        (congrArg List.tail hAligned).symm
    have hFne : F≠[] := by
      intro hn
      apply hRne
      rw [hRword,hn] <;> rfl
    have hFf : exitCarry F 1=1 := by
      simpa only [exitCarry,hi] using hEf
    refine ⟨e,v,F,R,rfl,hF,hFne,hR,hRne,hRword,hFf,hrows,?_,
      hfinal,?_,?_⟩
    · simpa only [hAligned] using hUword
    · simpa only [Nat.reduceSub] using hafter
    · simpa only [hb18,Nat.reduceDiv] using hcut

abbrev FourteenFollowingRows (e f q v w d : Nat) : Prop :=
  (e=12 ∧ f=4 ∧ q=1 ∧ v=5 ∧ w=10 ∧ d=6) ∨
  (e=12 ∧ f=5 ∧ q=1 ∧ v=5 ∧ w=12 ∧ d=8) ∨
  (e=16 ∧ f=10 ∧ q=0 ∧ v=14 ∧ w=1 ∧ d=6) ∨
  (e=16 ∧ f=14 ∧ q=1 ∧ v=14 ∧ w=10 ∧ d=6) ∨
  (e=16 ∧ f=11 ∧ q=0 ∧ v=14 ∧ w=3 ∧ d=8) ∨
  (e=16 ∧ f=15 ∧ q=1 ∧ v=14 ∧ w=12 ∧ d=8)

private theorem aligned_fourteen_following_rows
    (e f r q v w d : Nat) (hf : f≤18) (hq : q≤1)
    (hsource : (f+q)/10=r)
    (hSix : (e=12 ∧ r=0 ∧ v=5) ∨ (e=16 ∧ r=1 ∧ v=14))
    (hd : d=6 ∨ d=8) (hChoices : w=d-5 ∨ w=d+4)
    (hhead : w=(f+1)%10+(f+q)%10)
    (hlower : e=12 → 2≤f) :
    FourteenFollowingRows e f q v w d := by
  rcases hSix with h12 | h16
  · have hzero : (f+q)/10=0 := hsource.trans h12.2.1
    have hf9 : f≤9 := by omega
    have hfne : f≠9 := by
      intro heq
      have hq0 : q=0 := by omega
      have hw9 : w=9 := by
        simpa only [heq,hq0,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] using hhead
      rcases hd with rfl | rfl <;>
        rcases hChoices with hlow | hhigh <;> omega
    have hf8 : f≤8 := by omega
    have hm1 : (f+1)%10=f+1 := Nat.mod_eq_of_lt (by omega)
    have hmq : (f+q)%10=f+q := Nat.mod_eq_of_lt (by omega)
    have hlin : w=2*f+1+q := by
      rw [hm1,hmq] at hhead
      omega
    have hf2 : 2≤f := hlower h12.1
    rcases hd with hd6 | hd8
    · have hw : w=1 ∨ w=10 := by
        simpa only [hd6,Nat.reduceSub,Nat.reduceAdd] using hChoices
      rcases hw with hw1 | hw10
      · exact False.elim (by omega)
      · exact Or.inl ⟨h12.1,by omega,by omega,h12.2.2,hw10,hd6⟩
    · have hw : w=3 ∨ w=12 := by
        simpa only [hd8,Nat.reduceSub,Nat.reduceAdd] using hChoices
      rcases hw with hw3 | hw12
      · exact False.elim (by omega)
      · exact Or.inr (Or.inl ⟨h12.1,by omega,by omega,h12.2.2,hw12,hd8⟩)
  · have hone : (f+q)/10=1 := hsource.trans h16.2.1
    have hf9 : 9≤f := by omega
    have hfne : f≠9 := by
      intro heq
      have hq1 : q=1 := by omega
      have hw0 : w=0 := by
        simpa only [heq,hq1,Nat.reduceAdd,Nat.reduceMod] using hhead
      rcases hd with rfl | rfl <;>
        rcases hChoices with hlow | hhigh <;> omega
    have hf10 : 10≤f := by omega
    have hm1 : (f+1)%10=f+1-10 := by omega
    have hmq : (f+q)%10=f+q-10 := by omega
    have hlin : w+19=2*f+q := by
      rw [hm1,hmq] at hhead
      omega
    rcases hd with hd6 | hd8
    · have hw : w=1 ∨ w=10 := by
        simpa only [hd6,Nat.reduceSub,Nat.reduceAdd] using hChoices
      rcases hw with hw1 | hw10
      · exact Or.inr (Or.inr (Or.inl
          ⟨h16.1,by omega,by omega,h16.2.2,hw1,hd6⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl
          ⟨h16.1,by omega,by omega,h16.2.2,hw10,hd6⟩)))
    · have hw : w=3 ∨ w=12 := by
        simpa only [hd8,Nat.reduceSub,Nat.reduceAdd] using hChoices
      rcases hw with hw3 | hw12
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨h16.1,by omega,by omega,h16.2.2,hw3,hd8⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨h16.1,by omega,by omega,h16.2.2,hw12,hd8⟩))))

private theorem phase36_six_eight_terminal_tail_ne_nil
    (S D : List Nat) (i p d : Nat) (hd : d=6 ∨ d=8)
    (hstate : p+i=(d-5)+exitCarry S.reverse 0)
    (hmap : D++[4]=phase36Scan S i p) : S≠[] := by
  intro hn
  have hs : p+i=d-5 := by
    simpa only [hn,List.reverse_nil,exitCarry,Nat.add_zero] using hstate
  have hh : (4:Nat)=(2+i)+p := by
    simpa only [hn,phase36Scan,digits,exitCarry,List.reverse_append,
      List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,
      List.zipWith_cons_cons,List.zipWith_nil_left,List.headD_cons]
      using congrArg (fun L : List Nat => L.reverse.headD 0) hmap
  rcases hd with rfl | rfl <;> omega


abbrev FourteenFollowingSources
    (U E M D : List Nat) (m d : Nat) : Prop :=
  ∃ (e f v w : Nat) (G S : List Nat),
    E=e::f::G ∧ bounded G ∧ G≠[] ∧ bounded S ∧ S≠[] ∧
    FourteenFollowingRows e f (exitCarry G.reverse 1) v w d ∧
    exitCarry G ((f+1)/10)=1 ∧
    S=N152CarrySeparation.NeutralRunInverse.aligned G ((f+1)/10) 1 ∧
    U=14::10::5::3::18::v::w::S ∧
    phase34AfterCell m M=(11::18::e::f::G)++[10] ∧
    phase18Prefix U=(8::6::6::8::12::14::d::D)++[4] ∧
    (d::D)++[4]=phase36Scan (w::S) (v/10)
      ((v+exitCarry (w::S).reverse 0)%10) ∧
    D++[4]=phase36Scan S (w/10) ((w+exitCarry S.reverse 0)%10) ∧
    (w+exitCarry S.reverse 0)%10+w/10=(d-5)+exitCarry S.reverse 0 ∧
    ((e=12 ∧ exitCarry (f::G).reverse 1=0 ∧ v=5) ∨
      (e=16 ∧ exitCarry (f::G).reverse 1=1 ∧ v=14)) ∧
    (14::d::D)++[4]=phase36Scan (v::w::S) 1
      ((18+exitCarry (v::w::S).reverse 0)%10)

/-- Six correlated preceding rows. The two removed rows contradict
the full phase34 cut on the very same following source word. -/
theorem phase34_phase36_fourteen_following_sources
    (U E M D : List Nat) (m d : Nat)
    (hU : bounded U) (hE : bounded E) (hM : bounded M)
    (hEf : exitCarry E 1=1) (hEr : exitCarry E.reverse 1=1)
    (hUword : U=14::10::5::3::18::N152CarrySeparation.NeutralRunInverse.aligned E 1 1)
    (hm : m=2 ∨ m=11) (hd : d=6 ∨ d=8)
    (h34 : phase34AfterCell m M=(11::18::E)++[10])
    (h36 : phase18Prefix U=(8::6::6::8::12::14::d::D)++[4]) :
    FourteenFollowingSources U E M D m d := by
  obtain ⟨e,v,F,R,hEword,hF,hFne,hR,hRne,hRword,hFf,hSix,hUfull,
    hFinal,hBefore,hPrevious⟩ :=
    phase36_fifth_eighteen_fourteen_sources U E (d::D)
      hU hE hEf hEr hUword h36
  have hvi : v/10≤1 := by
    rcases hSix with h12 | h16
    · simpa only [h12.2.2] using (show (5:Nat)/10≤1 by decide)
    · simpa only [h16.2.2] using (show (14:Nat)/10≤1 by decide)
  cases F with
  | nil => exact False.elim (hFne rfl)
  | cons f G =>
    have hf : f≤18 := hF f List.mem_cons_self
    have hG : bounded G := fun x hx => hF x (List.mem_cons_of_mem f hx)
    have hq : exitCarry G.reverse 1≤1 :=
      exit_bound G.reverse 1 (by decide)
        (fun x hx => hG x (List.mem_reverse.mp hx))
    let w := (f+1)%10+(f+exitCarry G.reverse 1)%10
    let S := N152CarrySeparation.NeutralRunInverse.aligned G ((f+1)/10) 1
    have hRfull : R=w::S := by
      simpa only [aligned_cons,w,S] using hRword
    have hTailne : D++[4]≠[] := by
      intro hn
      have hbad : D.length+1=0 := by
        simpa only [List.length_append,List.length_cons,List.length_nil]
          using congrArg List.length hn
      exact Nat.succ_ne_zero D.length hbad
    have hdlo : 5≤d := by rcases hd with rfl | rfl <;> decide
    have hdhi : d≤5+9 := by rcases hd with rfl | rfl <;> decide
    have hRscan :
        phase36Scan R (v/10) ((v+exitCarry R.reverse 0)%10)=d::(D++[4]) := by
      simpa only [List.cons_append] using hFinal.symm
    obtain ⟨a,A,hRnormal,hA,hai,hTail,hState⟩ :=
      prefix36_normal_step R (D++[4]) (v/10)
        ((v+exitCarry R.reverse 0)%10) 5 d hR hvi hTailne
        hBefore hdlo hdhi hRscan
    have hWords : w::S=a::A := hRfull.symm.trans hRnormal
    have ha : a=w := (List.cons.inj hWords).1.symm
    have hAword : A=S := (List.cons.inj hWords).2.symm
    have hS : bounded S := by simpa only [hAword] using hA
    have hw : w≤18 := hR w (by rw [hRfull]; exact List.mem_cons_self)
    have hrS : exitCarry S.reverse 0≤1 :=
      exit_bound S.reverse 0 (by decide)
        (fun x hx => hS x (List.mem_reverse.mp hx))
    have hStateW :
        (w+exitCarry S.reverse 0)%10+(w+v/10)/10=
          (d-5)+exitCarry S.reverse 0 := by
      simpa only [ha,hAword] using hState
    have hBase : (d-5)=1 ∨ (d-5)=3 ∨ (d-5)=5 ∨
        (d-5)=7 ∨ (d-5)=9 := by
      rcases hd with rfl | rfl <;> decide
    have hChoices := fourteen_odd_source_choices w (v/10)
      (exitCarry S.reverse 0) (d-5) hw hvi hrS hBase hStateW
    have hwset : w=d-5 ∨ w=d+4 := by
      rcases hChoices.1 with hl | hh
      · exact Or.inl hl
      · exact Or.inr (by omega)
    have hCut :
        D++[4]=phase36Scan S (w/10) ((w+exitCarry S.reverse 0)%10) := by
      simpa only [ha,hAword,hChoices.2] using hTail
    have hAfter :
        (w+exitCarry S.reverse 0)%10+w/10=
          (d-5)+exitCarry S.reverse 0 := by
      simpa only [hChoices.2] using hStateW
    have hSne : S≠[] :=
      phase36_six_eight_terminal_tail_ne_nil S D (w/10)
        ((w+exitCarry S.reverse 0)%10) d hd hAfter hCut
    have hGne : G≠[] := by
      intro hn
      have hnil : S=[] := by
        simp only [S,hn,N152CarrySeparation.NeutralRunInverse.aligned,
          digits,List.reverse_nil,List.zipWith_nil_left]
      exact hSne hnil
    have hsource : (f+exitCarry G.reverse 1)/10=
        exitCarry (f::G).reverse 1 := by
      simp only [List.reverse_cons,exit_append,exitCarry]
    have hLower : e=12 → 2≤f := by
      intro he12
      have hCut34 : phase34AfterCell m M=(11::18::12::f::G)++[10] := by
        simpa only [hEword,he12] using h34
      have hlow := phase34_eleven_eighteen_twelve_following_lower m M (f::G)
        hm hM (by intro hn; cases hn) hCut34
      simpa only [List.headD_cons] using hlow
    have hRows := aligned_fourteen_following_rows e f
      (exitCarry (f::G).reverse 1) (exitCarry G.reverse 1) v w d
      hf hq hsource hSix hd hwset rfl hLower
    have hGf : exitCarry G ((f+1)/10)=1 := by
      simpa only [exitCarry] using hFf
    refine ⟨e,f,v,w,G,S,hEword,hG,hGne,hS,hSne,hRows,hGf,rfl,?_,?_,
      h36,?_,hCut,hAfter,hSix,?_⟩
    · simpa only [hRfull] using hUfull
    · simpa only [hEword] using h34
    · simpa only [hRfull] using hFinal
    · simpa only [hRfull] using hPrevious


def FourteenPrecedingActualSources (Q : Nat → List Nat) : Prop :=
  ThirteenFifteenActualSources Q ∧
  ∃ (d : Nat) (D B M E : List Nat),
    Q 37=8::6::6::8::12::14::d::D ∧
    Q 33=12::9::10::B ∧ Q 34=5::0::2::M ∧
    Q 35=7::5::2::11::18::E ∧ (d=6 ∨ d=8) ∧
    (((Head12CompleteTrace Q ∧ Phase37CommonOpeningTrace Q (14::d::D)) ∧
      Phase37FifthEighteenTrace Q (d::D) 14 ∧ Phase35FifthEighteenWord Q) ∧
      FifthEighteenPreimageTrace Q (d::D) 14) ∧
    FourteenFollowingSources (Q 36) E M D 2 d

/-- The actual u15 seventh cell6/8 is joined to the original Q35/Q36
words. Both complete previous producers remain in the result. -/
theorem returning_u15_fourteen_preceding_actual_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hActual : ThirteenFifteenActualSources Q) :
    FourteenPrecedingActualSources Q := by
  have hActualKeep := hActual
  obtain ⟨a,c,d,g,w,B,H,X,E,F,Z,R,h37,h38,h39,h40,h41,h42,h43,
    hB,hH,hX,hE,hF,hZ,hR,hBne,hXne,hRne,hHword,hEword,hZword,
    hAscan,hBscan,hRows,hEarlier,hac,hcc,hdc,hCr,hDr,hAf,hAr,hWr,
    h40a,h40b,h40c,h42cut⟩ := hActual
  have hd : d=6 ∨ d=8 := by
    rcases hEarlier with h3 | h7 | h8
    · exact Or.inl h3.2.2.1
    · exact Or.inr h7.2.2.1
    · exact Or.inr h8.2.2.1
  have hPrior := returning_phase37_selected_fifth_eighteen_preimages
    Q h (d::F) 14 (Or.inr (Or.inl rfl)) h37
  have hFifth := hPrior.1.2.1
  obtain ⟨K,L,J,a0,m0,Bshared,Mshared,Ashared,h33old,h34old,h35old,h37old,
    hCommon,hKword,hLword,hJword,hBshared,hMsharedWord,hOldRows,hOldFifth⟩ := hFifth
  have hU : bounded (Q 36) := hCommon.2.2.2.2.1
  have hPre := hPrior.2
  obtain ⟨B0,M0,E0,h33new,h34new,h35new,h36new,hB0,hM0,hE0,hE0ne,
    hB0f,hB0r,hMword,hMr,hE0f,hE0r,hCut34,hCut36⟩ := hPre
  have hRaw := phase34_phase36_fourteen_following_sources
    (Q 36) E0 M0 F 2 d hU hE0 hM0 hE0f hE0r h36new
    (Or.inl rfl) hd hCut34 hCut36
  exact ⟨hActualKeep,d,F,B0,M0,E0,h37,h33new,h34new,h35new,hd,hPrior,hRaw⟩

/-- The six rows refer literally to the actual cells and suffix outlet,
rather than separately chosen representatives. -/
theorem fourteen_preceding_actual_rows
    (Q : Nat → List Nat) (hTrace : FourteenPrecedingActualSources Q) :
    FourteenPrecedingActualSources Q ∧
      FourteenFollowingRows
        ((Q 35).tail.tail.tail.tail.tail.headD 0)
        ((Q 35).tail.tail.tail.tail.tail.tail.headD 0)
        (exitCarry (Q 35).tail.tail.tail.tail.tail.tail.tail.reverse 1)
        ((Q 36).tail.tail.tail.tail.tail.headD 0)
        ((Q 36).tail.tail.tail.tail.tail.tail.headD 0)
        ((Q 37).tail.tail.tail.tail.tail.tail.headD 0) := by
  have hKeep := hTrace
  obtain ⟨hActual,d,D,B,M,E,h37,h33,h34,h35,hd,hPrior,hRaw⟩ := hTrace
  obtain ⟨e,f,v,w,G,S,hEword,hG,hGne,hS,hSne,hRows,hGf,hSword,
    hUword,hCut34,hCut36,hBefore,hAfter,hState,hSix,hPrevious⟩ := hRaw
  refine ⟨hKeep,?_⟩
  simpa only [h35,hEword,hUword,h37,List.tail_cons,List.headD_cons] using hRows

abbrev MiddleThirteenFifteenPrecedingTrace (Q : Nat → List Nat) : Prop :=
  MiddleThirteenElevenThirteenFifteenTrace Q ∧
  ((Q 39).tail.tail.tail.tail.headD 0=15 →
    FourteenPrecedingActualSources Q ∧
      FourteenFollowingRows
        ((Q 35).tail.tail.tail.tail.tail.headD 0)
        ((Q 35).tail.tail.tail.tail.tail.tail.headD 0)
        (exitCarry (Q 35).tail.tail.tail.tail.tail.tail.tail.reverse 1)
        ((Q 36).tail.tail.tail.tail.tail.headD 0)
        ((Q 36).tail.tail.tail.tail.tail.tail.headD 0)
        ((Q 37).tail.tail.tail.tail.tail.tail.headD 0))

theorem middle_thirteen_fifteen_preceding_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hKeep : MiddleThirteenElevenThirteenFifteenTrace Q) :
    MiddleThirteenFifteenPrecedingTrace Q := by
  refine ⟨hKeep,?_⟩
  intro hFifteen
  exact fourteen_preceding_actual_rows Q
    (returning_u15_fourteen_preceding_actual_sources Q h (hKeep.2 hFifteen).1)

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFortyThreeSevenLaterSources PhaseFortyThreeSevenSevenEarlier
open PhaseFortyThreeSevenSevenOpeningRows PhaseFortyThreeSevenEvenOpening
open PhaseFortyThreeSevenEightOpeningSources PhaseFortyThreeSevenEightFollowingSources
open PhaseFortyThreeSevenSixReverseZero PhaseFortyThreeSevenSevenSameJ
open PhaseFortyThreeSevenSevenSixtySources PhaseFortyThreeSevenSevenSixtyRefined
open PhaseFortyThreeThreeLater PhaseFortyThreeThreeSameJ
open PhaseFortyThreeThreeFiveFollowing PhaseFortyThreeThreeSixtySources
open PhaseFortyThreeSevenPhaseFortyTwoLower PhaseTwelveTwoSecondNineContinuation
open PhaseFortyThreeTwoFiftyFive PhaseFortyThreeTwoSixty
open PhaseFortyThreeSevenEightLeadingSources PhaseFortyThreeSevenSixZeroLateHeads
open PhaseFortyThreeSevenEightTwelveBound PhaseFortyThreeSevenEightTenFollowing
open PhaseFortyThreeSevenSixZeroLateRepeated PhaseFortyThreeSevenEightSixRemainingRows
open PhaseFortyThreeSevenEightElevenZeroFollowing
open PhaseFortyThreeSevenEightElevenZeroLower PhaseFortyThreeSevenEightElevenZeroExclusion
open PhaseFortyThreeSevenEightElevenOneFollowing
open PhaseFortyThreeSevenSixZeroLateThirteen
open PhaseFortyThreeSevenEightElevenOneThirteen
open PhaseFortyThreeSevenEightElevenOneSixteen
open PhaseFortyThreeSevenEightElevenOneNinePhaseFortySix
open PhaseFortyThreeSevenEightElevenOneNineOpeningRows
open PhaseFortyThreeSevenEightElevenOneSixteenPreimages
open PhaseFortyThreeSevenEightElevenOneMiddlePreimages
open PhaseFortyThreeSevenEightElevenOneMiddleActual
open PhaseFortyThreeSevenEightElevenOneMiddleTenEleven
open PhaseFortyThreeSevenEightElevenOneMiddleTenExclusion
open PhaseFortyThreeSevenEightElevenOneMiddleRemaining
open PhaseFortyThreeSevenEightElevenOneSixteenPhaseFortyFour
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenFollowing
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenFourteenExclusion
open PhaseFortyThreeSevenPhaseFortySources PhaseFortyThreeSevenSevenNoEight
open PhaseFortyThreeSevenEightSixteenEarlierPreimages
open PhaseFortyThreeSevenEightSixteenTenSeventeen
open PhaseFortyThreeSevenEightSixteenElevenFollowing
open PhaseThirtyEightFortyPrefix PhaseFortyThreeSevenSevenPreimages
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenPredecessor
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenTenPredecessor
open PhaseThirtyNinePrefixFilters PhaseThirtyEightZeroScanReverseObstruction
open PhaseEightSixteenPrefix
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenOpening
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenOpeningThirteenExclusion
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenPhase44ZeroHeads
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenPhase42HeadResidues
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeHeads
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeForwardHeads
open ShiftedNinePadTwo
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeBoundaryHeads
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSevenExclusion
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixSources
open PhaseEighteenPrefix
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeExclusion
open PhaseThirtySixPrefixBounds
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenThirteenFifteenSources
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenThirteenTenSources

theorem returning_phase43_seven_eight_eleven_one_middle_thirteen_eleven_thirteen_fifteen_preceding
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
    (
    ((((((((((((((
(
(
(
(
(
(
  ((
    (
    (
    (
    (((((((((((SevenContinuationTrace Q ∧ SevenPhase42LowerTrace Q ∧
      (Q 49).headD 0≠2) ∧ (Q 49).headD 0=7) ∧
      SevenSevenEarlierTrace Q) ∧ SevenSevenSameJTrace Q) ∧
      FiftyFourFiftyFiveTrace Q ∧ FiftySixSixtyTrace Q ∧
      FiftySixSixtyHeadRows Q ∧ SevenSevenSixtyAlternative Q) ∧
      SevenSevenSixtyRefined Q) ∧
      SevenSevenOpeningFacts Q ∧ SevenEvenOpeningTrace Q ∧ SevenEightOpeningFacts Q) ∧ SevenEightFollowingHeadFacts Q) ∧
      SevenEightLeadingTrace Q ∧ SevenEightFollowingPortFacts Q) ∧
      (Q 49).tail.tail.headD 0≠13 ∧ (Q 49).tail.tail.headD 0≤12 ∧
      (Q 53).tail.tail.headD 0≠9 ∧ (Q 53).tail.tail.headD 0≠14 ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
        exitCarry (Q 51).tail.tail.tail.reverse 1=0)) ∧
      ((Q 49).tail.tail.headD 0=10 →
        SevenEightTenFollowingTrace Q ∧ (Q 53).tail.tail.tail.headD 0≤4 ∧
          exitCarry (Q 53).tail.tail.tail.reverse 1=0)) ∧ SevenEightSixRemainingRowsFacts Q
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=0 →
        SevenEightElevenZeroFollowingTrace Q ∧
        (Q 49).tail.tail.tail.headD 0≤7 ∧ (Q 49).tail.tail.tail.tail≠[])
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=0 →
        SevenEightElevenPhase48Trace Q ∧
        (Q 49).tail.tail.tail.headD 0=7 ∧ 9≤(Q 53).tail.tail.tail.headD 0)
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=0 →
        SevenEightElevenZeroJointTrace Q ∧ False)
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
        (
    SevenEightLeadingTrace Q ∧ SevenEightSixRemainingRowsFacts Q ∧
      SevenEightElevenOneFollowingTrace Q ∧
      9≤(Q 49).tail.tail.tail.headD 0 ∧ (Q 49).tail.tail.tail.headD 0≤17 ∧
      (Q 49).tail.tail.tail.headD 0≠13 ∧
      4≤(Q 53).tail.tail.tail.headD 0 ∧ (Q 53).tail.tail.tail.headD 0≤13
        ) ∧ (
    SevenEightElevenOneFollowingTrace Q ∧ SevenEvenOpeningTrace Q ∧
      SevenEightOpeningFacts Q ∧ SevenEightElevenPhase48Trace Q
        ))) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      ElevenOneThirteenJoinedTrace Q) ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → ElevenOneMiddleActualTrace Q)
) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=10 →
      ElevenOneMiddleActualTrace Q ∧ MiddleTenElevenTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0≠10)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → ElevenOneMiddleRemainingTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (ElevenOneMiddleRemainingTrace Q ∧ SevenSevenEarlierTrace Q) ∧
        MiddleThirteenFollowingTrace Q ∧ MiddleThirteenActualFollowingRows Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      ((ElevenOneMiddleRemainingTrace Q ∧ SevenSevenEarlierTrace Q) ∧
        MiddleThirteenFollowingTrace Q ∧ MiddleThirteenActualFollowingRows Q) ∧
        (Q 49).tail.tail.tail.headD 0=15)
  ) ∧ (
(((((PhaseFortyThreeSevenLaterSources.SevenContinuationTrace Q ∧
      SevenPhase42LowerTrace Q ∧ (Q 49).headD 0≠2) ∧ (Q 49).headD 0=7) ∧
      SevenSevenEarlierTrace Q) ∧ SevenSevenOpeningFacts Q) ∧
      SevenPhase40Trace Q ∧ SevenSevenPhase42PreimageTrace
        (Q 41).tail.tail (Q 42).tail.tail (Q 43).tail.tail) ∧
      SevenSevenNoEightFacts
        (Q 41).tail.tail (Q 42).tail.tail (Q 43).tail.tail
  ) ∧ (PhaseThirtyOneThirtyEightTrace Q ∧
      PhaseThirtySevenFortyTerminalTrace Q) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenJoinedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenOpeningTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenOpeningThirteenExcludedTrace Q)) ∧
    (((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenOpeningThirteenExcludedTrace Q ∧ MiddleThirteenElevenPhase44ZeroFacts Q))) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenPhase42ResidueTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenEighteenThreeTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenEighteenThreeForwardTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenEighteenThreeBoundaryTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenEighteenThreeSevenExcludedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenEighteenThreeSixTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenEighteenThreeSixExcludedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenEighteenThreeExcludedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenThirteenTenTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenThirteenFifteenTrace Q)
    ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenFifteenPrecedingTrace Q) := by
  have hPrior := returning_phase43_seven_eight_eleven_one_middle_thirteen_eleven_thirteen_fifteen_following Q h hsix hp hk7 h8
  refine ⟨hPrior,?_⟩
  intro hThird hTail hTargets hThirteen hEleven
  exact middle_thirteen_fifteen_preceding_sources Q h
    (hPrior.2 hThird hTail hTargets hThirteen hEleven)

theorem returning_phase12_two_second9_seven_eight_eleven_one_middle_thirteen_eleven_thirteen_fifteen_preceding
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
    (
    ((((((((((((((
(
(
(
(
(
(
  ((
    (
    (
    (
    (((((((((((SecondNineContinuationTrace Q ∧ SevenContinuationTrace Q ∧
      SevenPhase42LowerTrace Q ∧ (Q 49).headD 0≠2) ∧
      (Q 49).headD 0=7) ∧ SevenSevenEarlierTrace Q) ∧
      SevenSevenSameJTrace Q) ∧
      FiftyFourFiftyFiveTrace Q ∧ FiftySixSixtyTrace Q ∧
      FiftySixSixtyHeadRows Q ∧ SevenSevenSixtyAlternative Q) ∧
      SevenSevenSixtyRefined Q) ∧
      SevenSevenOpeningFacts Q ∧ SevenEvenOpeningTrace Q ∧ SevenEightOpeningFacts Q) ∧ SevenEightFollowingHeadFacts Q) ∧
      SevenEightLeadingTrace Q ∧ SevenEightFollowingPortFacts Q) ∧
      (Q 49).tail.tail.headD 0≠13 ∧ (Q 49).tail.tail.headD 0≤12 ∧
      (Q 53).tail.tail.headD 0≠9 ∧ (Q 53).tail.tail.headD 0≠14 ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
        exitCarry (Q 51).tail.tail.tail.reverse 1=0)) ∧
      ((Q 49).tail.tail.headD 0=10 →
        SevenEightTenFollowingTrace Q ∧ (Q 53).tail.tail.tail.headD 0≤4 ∧
          exitCarry (Q 53).tail.tail.tail.reverse 1=0)) ∧ SevenEightSixRemainingRowsFacts Q
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=0 →
        SevenEightElevenZeroFollowingTrace Q ∧
        (Q 49).tail.tail.tail.headD 0≤7 ∧ (Q 49).tail.tail.tail.tail≠[])
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=0 →
        SevenEightElevenPhase48Trace Q ∧
        (Q 49).tail.tail.tail.headD 0=7 ∧ 9≤(Q 53).tail.tail.tail.headD 0)
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=0 →
        SevenEightElevenZeroJointTrace Q ∧ False)
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
        (
    SevenEightLeadingTrace Q ∧ SevenEightSixRemainingRowsFacts Q ∧
      SevenEightElevenOneFollowingTrace Q ∧
      9≤(Q 49).tail.tail.tail.headD 0 ∧ (Q 49).tail.tail.tail.headD 0≤17 ∧
      (Q 49).tail.tail.tail.headD 0≠13 ∧
      4≤(Q 53).tail.tail.tail.headD 0 ∧ (Q 53).tail.tail.tail.headD 0≤13
        ) ∧ (
    SevenEightElevenOneFollowingTrace Q ∧ SevenEvenOpeningTrace Q ∧
      SevenEightOpeningFacts Q ∧ SevenEightElevenPhase48Trace Q
        ))) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      ElevenOneThirteenJoinedTrace Q) ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → ElevenOneMiddleActualTrace Q)
) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=10 →
      ElevenOneMiddleActualTrace Q ∧ MiddleTenElevenTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0≠10)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → ElevenOneMiddleRemainingTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (ElevenOneMiddleRemainingTrace Q ∧ SevenSevenEarlierTrace Q) ∧
        MiddleThirteenFollowingTrace Q ∧ MiddleThirteenActualFollowingRows Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      ((ElevenOneMiddleRemainingTrace Q ∧ SevenSevenEarlierTrace Q) ∧
        MiddleThirteenFollowingTrace Q ∧ MiddleThirteenActualFollowingRows Q) ∧
        (Q 49).tail.tail.tail.headD 0=15)
  ) ∧ (
(((((SecondNineContinuationTrace Q ∧
      PhaseFortyThreeSevenLaterSources.SevenContinuationTrace Q ∧
      SevenPhase42LowerTrace Q ∧ (Q 49).headD 0≠2) ∧ (Q 49).headD 0=7) ∧
      SevenSevenEarlierTrace Q) ∧ SevenSevenOpeningFacts Q) ∧
      SevenPhase40Trace Q ∧ SevenSevenPhase42PreimageTrace
        (Q 41).tail.tail (Q 42).tail.tail (Q 43).tail.tail) ∧
      SevenSevenNoEightFacts
        (Q 41).tail.tail (Q 42).tail.tail (Q 43).tail.tail
  ) ∧ (PhaseThirtyOneThirtyEightTrace Q ∧
      PhaseThirtySevenFortyTerminalTrace Q) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenJoinedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenOpeningTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenOpeningThirteenExcludedTrace Q)) ∧
    (((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenOpeningThirteenExcludedTrace Q ∧ MiddleThirteenElevenPhase44ZeroFacts Q))) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenPhase42ResidueTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenEighteenThreeTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenEighteenThreeForwardTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenEighteenThreeBoundaryTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenEighteenThreeSevenExcludedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenEighteenThreeSixTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenEighteenThreeSixExcludedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenEighteenThreeExcludedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenThirteenTenTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenThirteenFifteenTrace Q)
    ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenFifteenPrecedingTrace Q) := by
  have hPrior := returning_phase12_two_second9_seven_eight_eleven_one_middle_thirteen_eleven_thirteen_fifteen_following Q h P hrow12 h9 hk7 h8
  refine ⟨hPrior,?_⟩
  intro hThird hTail hTargets hThirteen hEleven
  exact middle_thirteen_fifteen_preceding_sources Q h
    (hPrior.2 hThird hTail hTargets hThirteen hEleven)


#print axioms phase34_eleven_eighteen_twelve_following_lower
#print axioms phase36_fifth_eighteen_fourteen_sources
#print axioms phase34_phase36_fourteen_following_sources
#print axioms returning_u15_fourteen_preceding_actual_sources
#print axioms fourteen_preceding_actual_rows
#print axioms middle_thirteen_fifteen_preceding_sources
#print axioms returning_phase43_seven_eight_eleven_one_middle_thirteen_eleven_thirteen_fifteen_preceding
#print axioms returning_phase12_two_second9_seven_eight_eleven_one_middle_thirteen_eleven_thirteen_fifteen_preceding

end PhaseThirtyFourThirtySixFourteenFollowing
end UniformCapLeftTailDynamics
