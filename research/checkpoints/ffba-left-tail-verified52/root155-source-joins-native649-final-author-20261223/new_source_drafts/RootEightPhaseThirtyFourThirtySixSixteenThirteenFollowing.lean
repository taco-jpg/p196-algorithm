import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyFourFifthEighteenPreimages

/-! Correlated actual phase35 suffixes for the phase37 sixth16/seventh13
row. Both terminal10/4 equations and the true reflected ports are retained. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseEighteenPrefix PhaseThirtyFiveOnePullback
open PhaseThirtySixPrefixBounds PhaseThirtySixCommonInverseSources
open PhaseThirtyFourThirtySixFifthEighteen PhaseThirtyFourFifthEighteenPreimages
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseThirtyFourThirtySixSixteenThirteenFollowing

macro "sixteen13_nine_source" : term =>
  `(_private.P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyFourThirtySixFifthEighteen.0.UniformCapLeftTailDynamics.PhaseThirtyFourThirtySixFifthEighteen.nine_zero_target_source_scalar)
macro "sixteen13_eighteen_source" : term =>
  `(_private.P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyFourFifthEighteenPreimages.0.UniformCapLeftTailDynamics.PhaseThirtyFourFifthEighteenPreimages.phase34_eighteen_eighteen_scalar)
macro "sixteen13_append_four_ne_nil" : term =>
  `(_private.P196.UniformCapLeftTailDynamics.RootEightPhaseThirtySixCommonInverseSources.0.UniformCapLeftTailDynamics.PhaseThirtySixCommonInverseSources.append_four_ne_nil)

private theorem phase34_thirteen_source
    (p a r : Nat) (hp : p=9 ∨ p=18) (ha : a≤18) (hr : r≤1)
    (hhead : (a+p/10)%10+(p+(a+r)/10)%10=13) :
    (a=4 ∨ a=13) ∧ (a+p/10)/10=a/10 := by
  have has : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨
      a=7 ∨ a=8 ∨ a=9 ∨ a=10 ∨ a=11 ∨ a=12 ∨ a=13 ∨
      a=14 ∨ a=15 ∨ a=16 ∨ a=17 ∨ a=18 := by omega
  have hrs : r=0 ∨ r=1 := by omega
  rcases hp with rfl | rfl <;> rcases hrs with rfl | rfl <;>
    rcases has with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hhead ⊢
  all_goals first | decide | omega

private theorem aligned_seven_sixteen_source
    (a r v : Nat) (ha : a≤18) (hr : r≤1)
    (hv : v=7 ∨ v=16) (hsource : (a+r)/10=1)
    (hhead : v=(a+1)%10+(a+r)%10) :
    (a=13 ∧ r=0 ∧ v=7) ∨ (a=17 ∧ r=1 ∧ v=16) := by
  have has : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨
      a=7 ∨ a=8 ∨ a=9 ∨ a=10 ∨ a=11 ∨ a=12 ∨ a=13 ∨
      a=14 ∨ a=15 ∨ a=16 ∨ a=17 ∨ a=18 := by omega
  have hrs : r=0 ∨ r=1 := by omega
  rcases hv with rfl | rfl <;> rcases hrs with rfl | rfl <;>
    rcases has with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hsource hhead ⊢
  all_goals first | decide | omega

private theorem six_state_sources (a i r : Nat)
    (ha : a≤18) (hi : i≤1) (hr : r≤1)
    (hstate : (a+r)%10+(a+i)/10=6+r) :
    (a=6 ∨ a=15) ∧ (a+i)/10=a/10 := by
  constructor <;> omega

private theorem aligned_following_rows
    (a q v b r w : Nat) (hb : b≤18) (hr : r≤1)
    (hfirst : (a=13 ∧ q=0 ∧ v=7) ∨ (a=17 ∧ q=1 ∧ v=16))
    (hq : (b+r)/10=q) (hw : w=6 ∨ w=15)
    (hhead : w=(b+1)%10+(b+r)%10) :
    (a=13 ∧ b=2 ∧ r=1 ∧ v=7 ∧ w=6) ∨
    (a=13 ∧ b=7 ∧ r=0 ∧ v=7 ∧ w=15) ∨
    (a=17 ∧ b=12 ∧ r=1 ∧ v=16 ∧ w=6) ∨
    (a=17 ∧ b=17 ∧ r=0 ∧ v=16 ∧ w=15) := by
  have hbs : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 ∨
      b=7 ∨ b=8 ∨ b=9 ∨ b=10 ∨ b=11 ∨ b=12 ∨ b=13 ∨
      b=14 ∨ b=15 ∨ b=16 ∨ b=17 ∨ b=18 := by omega
  have hrs : r=0 ∨ r=1 := by omega
  rcases hfirst with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
    rcases hw with rfl | rfl <;> rcases hrs with rfl | rfl <;>
    rcases hbs with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hq hhead ⊢
  all_goals first | decide | omega

/-- The full terminal10 map after output11,18,13 forces the SAME
following target head to be at least3, including every short-source border. -/
theorem phase34_eleven_eighteen_thirteen_following_lower
    (M S : List Nat) (hM : bounded M) (hSne : S≠[])
    (hmap : phase34AfterCell 2 M=(11::18::13::S)++[10]) :
    3≤S.headD 0 := by
  cases M with
  | nil =>
    have hbad : ([] : List Nat)=(18::13::S)++[10] := by
      simpa only [phase34AfterCell,digits,exitCarry,List.reverse_nil,
        List.nil_append,List.cons_append,List.zipWith_cons_cons,
        List.zipWith_nil_left,List.tail_cons] using congrArg List.tail hmap
    cases hbad
  | cons a H =>
    have ha : a≤18 := hM a List.mem_cons_self
    have hH : bounded H := fun x hx => hM x (List.mem_cons_of_mem a hx)
    have hrH : exitCarry H.reverse 1≤1 :=
      exit_bound H.reverse 1 (by decide)
        (fun x hx => hH x (List.mem_reverse.mp hx))
    have hfirst : (a+2/10)%10+(2+(a+exitCarry H.reverse 1)/10)%10=11 := by
      simpa only [phase34AfterCell,digits,List.reverse_cons,exit_append,
        exitCarry,List.cons_append,List.zipWith_cons_cons,List.headD_cons]
        using congrArg (fun L : List Nat => L.headD 0) hmap
    have hfirstRows := fifth18_first_eleven_source 2 a
      (exitCarry H.reverse 1) (Or.inl rfl) ha hrH hfirst
    have hcut : phase34AfterCell a H=(18::13::S)++[10] := by
      have hh := hmap
      rw [fifth18_phase34_cell_cons 2 a H hfirstRows.2] at hh
      simpa only [List.cons_append] using (List.cons.inj hh).2
    cases H with
    | nil =>
      have hbad : ([] : List Nat)=(13::S)++[10] := by
        simpa only [phase34AfterCell,digits,exitCarry,List.reverse_nil,
          List.nil_append,List.cons_append,List.zipWith_cons_cons,
          List.zipWith_nil_left,List.tail_cons] using congrArg List.tail hcut
      cases hbad
    | cons b C =>
      have hb : b≤18 := hH b List.mem_cons_self
      have hC : bounded C := fun x hx => hH x (List.mem_cons_of_mem b hx)
      have hrC : exitCarry C.reverse 1≤1 :=
        exit_bound C.reverse 1 (by decide)
          (fun x hx => hC x (List.mem_reverse.mp hx))
      have hsecond : (b=9 ∧ a=9) ∨ (b=18 ∧ a=18) := by
        rcases hfirstRows.1 with ⟨_,ha9,hH0⟩ | ha18
        · have hq0 : (b+exitCarry C.reverse 1)/10=0 := by
            simpa only [List.reverse_cons,exit_append,exitCarry] using hH0
          have hcell : b%10+9=18 := by
            simpa only [ha9,phase34AfterCell,digits,hH0,
              Nat.reduceDiv,Nat.add_zero,Nat.reduceMod,List.cons_append,
              List.zipWith_cons_cons,List.headD_cons]
              using congrArg (fun L : List Nat => L.headD 0) hcut
          have hb9 : b=9 := sixteen13_nine_source b
            (exitCarry C.reverse 1) 18 hq0 hcell
          exact Or.inl ⟨hb9,ha9⟩
        · have hcell : (b+1)%10+(18+(b+exitCarry C.reverse 1)/10)%10=18 := by
            simpa only [ha18,phase34AfterCell,digits,List.reverse_cons,
              exit_append,exitCarry,List.cons_append,List.zipWith_cons_cons,
              List.headD_cons,Nat.reduceDiv]
              using congrArg (fun L : List Nat => L.headD 0) hcut
          exact Or.inr ⟨sixteen13_eighteen_source b
            (exitCarry C.reverse 1) hb hrC hcell,ha18⟩
      have hbset : b=9 ∨ b=18 :=
        hsecond.elim (fun hh => Or.inl hh.1) (fun hh => Or.inr hh.1)
      have hquot : (b+a/10)/10=b/10 := by
        rcases hsecond with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
      have hcut2 : phase34AfterCell b C=(13::S)++[10] := by
        have hh := hcut
        rw [fifth18_phase34_cell_cons a b C hquot] at hh
        simpa only [List.cons_append] using (List.cons.inj hh).2
      cases C with
      | nil =>
        have hbad : ([] : List Nat)=S++[10] := by
          simpa only [phase34AfterCell,digits,exitCarry,List.reverse_nil,
            List.nil_append,List.cons_append,List.zipWith_cons_cons,
            List.zipWith_nil_left,List.tail_cons] using congrArg List.tail hcut2
        cases S with
        | nil => exact False.elim (hSne rfl)
        | cons s V => cases hbad
      | cons c G =>
        have hc : c≤18 := hC c List.mem_cons_self
        have hG : bounded G := fun x hx => hC x (List.mem_cons_of_mem c hx)
        have hrG : exitCarry G.reverse 1≤1 :=
          exit_bound G.reverse 1 (by decide)
            (fun x hx => hG x (List.mem_reverse.mp hx))
        have hcell : (c+b/10)%10+(b+(c+exitCarry G.reverse 1)/10)%10=13 := by
          simpa only [phase34AfterCell,digits,List.reverse_cons,exit_append,
            exitCarry,List.cons_append,List.zipWith_cons_cons,List.headD_cons]
            using congrArg (fun L : List Nat => L.headD 0) hcut2
        have hrows := phase34_thirteen_source b c (exitCarry G.reverse 1)
          hbset hc hrG hcell
        have htail : phase34AfterCell c G=S++[10] := by
          have hh := hcut2
          rw [fifth18_phase34_cell_cons b c G hrows.2] at hh
          simpa only [List.cons_append] using (List.cons.inj hh).2
        have hmod3 : 3≤c%10 := by
          rcases hrows.1 with rfl | rfl <;> decide
        have hmod8 : c%10≤8 := by
          rcases hrows.1 with rfl | rfl <;> decide
        exact Nat.le_trans hmod3
          (phase34_remainder_pad_target_head_lower c G S hG hmod8 hSne htail)

abbrev SixteenThirteenFollowingSources
    (U M T D : List Nat) : Prop :=
  ∃ (a b v w : Nat) (W X : List Nat),
    T=a::b::W ∧ bounded W ∧ W≠[] ∧ bounded X ∧ X≠[] ∧
    X=aligned W ((b+1)/10) 1 ∧
    ((a=13 ∧ b=7 ∧ v=7 ∧ w=15 ∧
        exitCarry W.reverse 1=0 ∧ exitCarry W 0=1) ∨
     (a=17 ∧ b=12 ∧ v=16 ∧ w=6 ∧
        exitCarry W.reverse 1=1 ∧ exitCarry W 1=1) ∨
     (a=17 ∧ b=17 ∧ v=16 ∧ w=15 ∧
        exitCarry W.reverse 1=0 ∧ exitCarry W 1=1)) ∧
    U=14::10::5::3::18::v::w::X ∧
    aligned T 1 1=v::w::X ∧
    phase34AfterCell 2 M=(11::18::a::b::W)++[10] ∧
    phase18Prefix U=(8::6::6::8::12::16::13::D)++[4] ∧
    D++[4]=phase36Scan X (w/10) ((w+exitCarry X.reverse 0)%10) ∧
    (w+exitCarry X.reverse 0)%10+w/10=6+exitCarry X.reverse 0 ∧
    v/10≤1 ∧ w/10≤1 ∧ (w+v/10)/10=w/10

/-- The same aligned source and complete terminal maps leave exactly
three correlated two-cell suffix rows; no finite existence claim is made. -/
theorem phase34_phase36_sixteen_thirteen_sources
    (U M T D : List Nat) (hU : bounded U) (hM : bounded M)
    (hT : bounded T) (hTf : exitCarry T 1=1)
    (hTr : exitCarry T.reverse 1=1)
    (hUword : U=14::10::5::3::18::aligned T 1 1)
    (h34 : phase34AfterCell 2 M=(11::18::T)++[10])
    (h36 : phase18Prefix U=(8::6::6::8::12::16::13::D)++[4]) :
    SixteenThirteenFollowingSources U M T D := by
  obtain ⟨a0,a1,a2,a3,p,v,R,hUfull,hR,hRne,ha0,ha1,ha2,ha3,
    hp,hv,hpi,hvi,hfull,hbefore,hfinal,hafter,hquot⟩ :=
      phase36_eight_six_six_eight_twelve_continuation_sources U (13::D) 16
        hU (Or.inr (Or.inr rfl)) h36
  have hp18 : p=18 := by
    simpa only [hUword,List.tail_cons,List.headD_cons] using
      (congrArg (fun L : List Nat => L.tail.tail.tail.tail.headD 0) hUfull).symm
  have hAligned : aligned T 1 1=v::R := by
    simpa only [hUword,List.tail_cons] using
      congrArg (fun L : List Nat => L.tail.tail.tail.tail.tail) hUfull
  have hvset : v=7 ∨ v=16 := hv
  have hstate7 :
      (v+exitCarry R.reverse 0)%10+v/10=7+exitCarry R.reverse 0 := hafter
  obtain ⟨w,X,hRword,hX,hwi,hcut,hstate⟩ :=
    prefix36_normal_step R (D++[4]) (v/10)
      ((v+exitCarry R.reverse 0)%10) 7 13 hR hvi
      (sixteen13_append_four_ne_nil D) hstate7 (by decide) (by decide)
      (by simpa only [List.cons_append] using hfinal.symm)
  have hw : w≤18 := hR w (by rw [hRword]; exact List.mem_cons_self)
  have hrX : exitCarry X.reverse 0≤1 :=
    exit_bound X.reverse 0 (by decide)
      (fun x hx => hX x (List.mem_reverse.mp hx))
  have hwChoices := six_state_sources w (v/10) (exitCarry X.reverse 0)
    hw hvi hrX hstate
  have hFinal : D++[4]=phase36Scan X (w/10) ((w+exitCarry X.reverse 0)%10) := by
    simpa only [hwChoices.2] using hcut
  have hFinalState :
      (w+exitCarry X.reverse 0)%10+w/10=6+exitCarry X.reverse 0 := by
    simpa only [hwChoices.2] using hstate
  have hXne : X≠[] :=
    phase36_terminal_four_state_ne_nil X D (w/10)
      ((w+exitCarry X.reverse 0)%10) 6 (by decide) hFinalState hFinal
  have hwI : w/10≤1 := by simpa only [hwChoices.2] using hwi
  cases T with
  | nil =>
    have hbad : ([] : List Nat)=v::R := hAligned
    cases hbad
  | cons a S =>
    have ha : a≤18 := hT a List.mem_cons_self
    have hS : bounded S := fun x hx => hT x (List.mem_cons_of_mem a hx)
    have hrS : exitCarry S.reverse 1≤1 :=
      exit_bound S.reverse 1 (by decide)
        (fun x hx => hS x (List.mem_reverse.mp hx))
    have hsource : (a+exitCarry S.reverse 1)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hTr
    have hhead : v=(a+1)%10+(a+exitCarry S.reverse 1)%10 := by
      simpa only [aligned_cons,List.headD_cons] using
        (congrArg (fun L : List Nat => L.headD 0) hAligned).symm
    have hFirst := aligned_seven_sixteen_source a (exitCarry S.reverse 1) v
      ha hrS hvset hsource hhead
    have hainlet : (a+1)/10=1 := by
      rcases hFirst with ⟨ha,_,_⟩ | ⟨ha,_,_⟩
      · simpa only [ha] using (show ((13:Nat)+1)/10=1 by decide)
      · simpa only [ha] using (show ((17:Nat)+1)/10=1 by decide)
    have hSalign : aligned S 1 1=R := by
      simpa only [aligned_cons,hainlet,List.tail_cons] using
        congrArg List.tail hAligned
    cases S with
    | nil => exact False.elim (hRne hSalign.symm)
    | cons b W =>
      have hb : b≤18 := hS b List.mem_cons_self
      have hW : bounded W := fun x hx => hS x (List.mem_cons_of_mem b hx)
      have hrW : exitCarry W.reverse 1≤1 :=
        exit_bound W.reverse 1 (by decide)
          (fun x hx => hW x (List.mem_reverse.mp hx))
      have hWhole : aligned (b::W) 1 1=w::X := hSalign.trans hRword
      have hheadW : w=(b+1)%10+(b+exitCarry W.reverse 1)%10 := by
        simpa only [aligned_cons,List.headD_cons] using
          (congrArg (fun L : List Nat => L.headD 0) hWhole).symm
      have hXword : X=aligned W ((b+1)/10) 1 := by
        simpa only [aligned_cons,List.tail_cons] using
          (congrArg List.tail hWhole).symm
      have hWne : W≠[] := by
        intro hn
        apply hXne
        simpa only [hn,N152CarrySeparation.NeutralRunInverse.aligned,digits,
          List.reverse_nil,List.zipWith_nil_left] using hXword
      have hq : (b+exitCarry W.reverse 1)/10=exitCarry (b::W).reverse 1 := by
        simp only [List.reverse_cons,exit_append,exitCarry]
      have hFour := aligned_following_rows a (exitCarry (b::W).reverse 1)
        v b (exitCarry W.reverse 1) w hb hrW hFirst hq hwChoices.1 hheadW
      have hThree :
          (a=13 ∧ b=7 ∧ v=7 ∧ w=15 ∧
            exitCarry W.reverse 1=0 ∧ exitCarry W 0=1) ∨
          (a=17 ∧ b=12 ∧ v=16 ∧ w=6 ∧
            exitCarry W.reverse 1=1 ∧ exitCarry W 1=1) ∨
          (a=17 ∧ b=17 ∧ v=16 ∧ w=15 ∧
            exitCarry W.reverse 1=0 ∧ exitCarry W 1=1) := by
        rcases hFour with hbad | h7 | h12 | h17
        · have hLow : 3≤(2::W).headD 0 :=
            phase34_eleven_eighteen_thirteen_following_lower M (2::W) hM
              (by intro hn; cases hn)
              (by simpa only [hbad.1,hbad.2.1] using h34)
          have hno : (3:Nat)≤2 := by simpa only [List.headD_cons] using hLow
          exact False.elim ((by decide : ¬(3:Nat)≤2) hno)
        · have hWf : exitCarry W 0=1 := by
            simpa only [h7.1,h7.2.1,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hTf
          exact Or.inl ⟨h7.1,h7.2.1,h7.2.2.2.1,h7.2.2.2.2,h7.2.2.1,hWf⟩
        · have hWf : exitCarry W 1=1 := by
            simpa only [h12.1,h12.2.1,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hTf
          exact Or.inr (Or.inl
            ⟨h12.1,h12.2.1,h12.2.2.2.1,h12.2.2.2.2,h12.2.2.1,hWf⟩)
        · have hWf : exitCarry W 1=1 := by
            simpa only [h17.1,h17.2.1,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hTf
          exact Or.inr (Or.inr
            ⟨h17.1,h17.2.1,h17.2.2.2.1,h17.2.2.2.2,h17.2.2.1,hWf⟩)
      have hAfull : aligned (a::b::W) 1 1=v::w::X := by
        simpa only [hRword] using hAligned
      refine ⟨a,b,v,w,W,X,rfl,hW,hWne,hX,hXne,hXword,hThree,?_,
        hAfull,h34,h36,hFinal,hFinalState,hvi,hwI,hwChoices.2⟩
      simpa only [hAfull] using hUword

#print axioms phase34_eleven_eighteen_thirteen_following_lower
#print axioms phase34_phase36_sixteen_thirteen_sources

end PhaseThirtyFourThirtySixSixteenThirteenFollowing
end UniformCapLeftTailDynamics
