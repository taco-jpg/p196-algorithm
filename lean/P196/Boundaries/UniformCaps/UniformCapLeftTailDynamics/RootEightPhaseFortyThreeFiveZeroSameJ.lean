import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeFiveZeroHeadFive
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyNineFiftyTwoHeadRows
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeThreeLater

/-! The K5/following-zero head5 arm has the actual heads 5/11/3/6.
The literal J in Q51=3::J receives the complete phase50 terminal16
residual and produces the complete phase52 terminal10 residual.
All following parameters below are outlets of these actual suffixes. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseThirtyThreeTwelveCoupledTrace PhaseFortySixFiftyComplete
open PhaseFiftyHeadExclusion PhaseFiftyOneFiftyThreeComplete
open PhaseFortyNineFiftyTwoHeadRows PhaseFortyThreeThreeLater
open PhaseFortyThreeFiveZeroHeadFive PhaseTwelveTwoSecondNineContinuation
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFortyThreeFiveZeroSameJ

def phase52SixResidual (Y : List Nat) : List Nat :=
  List.zipWith (·+·) (digits Y 0++[4+exitCarry Y 0])
    ((6+exitCarry Y.reverse 1)::(digits Y.reverse 1).reverse)

def SixNineSourceRows (j c y s : Nat) : Prop :=
  (j=0 ∧ c=0 ∧ y=0 ∧ s=6) ∨
  (j=0 ∧ c=1 ∧ y=1 ∧ s=7) ∨
  (j=1 ∧ c=0 ∧ y=2 ∧ s=8) ∨
  (j=1 ∧ c=1 ∧ y=3 ∧ s=9) ∨
  (j=5 ∧ c=0 ∧ y=10 ∧ s=7) ∨
  (j=5 ∧ c=1 ∧ y=11 ∧ s=8) ∨
  (j=6 ∧ c=0 ∧ y=12 ∧ s=9)

def ThreeTailSourceRows (z d x j c r : Nat) : Prop :=
  (z=1 ∧ d=1 ∧ x=3 ∧ j=5) ∨
  (z=2 ∧ d=0 ∧ x=4 ∧ j=6 ∧ c=0) ∨
  (z=4 ∧ d=1 ∧ x=9 ∧ j=1 ∧ r=0) ∨
  (z=6 ∧ d=0 ∧ x=12 ∧ j=5) ∨
  (z=6 ∧ d=1 ∧ x=13 ∧ j=6 ∧ c=0)

private theorem phase50_eleven_factor (X : List Nat) (hX : bounded X) :
    phase50Prefix (11::X)=3::phase50SevenResidual X 11 := by
  have hr : exitCarry X.reverse 0≤1 := exit_bound X.reverse 0 (by decide)
    (fun a ha => hX a (List.mem_reverse.mp ha))
  have hdiv : (11+exitCarry X.reverse 0)/10=1 := by omega
  have hrev : exitCarry (11::X).reverse 0=1 := by
    rw [List.reverse_cons,exit_append]
    change (11+exitCarry X.reverse 0)/10=1
    exact hdiv
  have hhi := ffba_twelve_nine_nine_reverse_digits_cons 11 X 0
  unfold phase50Prefix
  rw [hrev,hhi]
  simp only [phase50SevenResidual,digits,exitCarry,List.cons_append,
    List.zipWith_cons_cons,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]

private theorem phase52_six_factor (Y : List Nat) (hY : bounded Y) :
    phase52Prefix (6::Y)=9::phase52SixResidual Y := by
  have hr : exitCarry Y.reverse 1≤1 := exit_bound Y.reverse 1 (by decide)
    (fun a ha => hY a (List.mem_reverse.mp ha))
  have hdiv : (6+exitCarry Y.reverse 1)/10=0 := by omega
  have hmod : (6+exitCarry Y.reverse 1)%10=6+exitCarry Y.reverse 1 := by omega
  have hrev : exitCarry (6::Y).reverse 1=0 := by
    rw [List.reverse_cons,exit_append]
    change (6+exitCarry Y.reverse 1)/10=0
    exact hdiv
  have hhi := ffba_twelve_nine_nine_reverse_digits_cons 6 Y 1
  unfold phase52Prefix
  rw [hrev,hhi]
  simp only [phase52SixResidual,hmod,digits,exitCarry,List.cons_append,
    List.zipWith_cons_cons,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]

private theorem phase52_six_source_scalar
    (j c y s e : Nat) (hc : c≤1) (he : e≤1)
    (hjr : (j+c)/10=0) (hy : y=2*j+c)
    (hs : s=y%10+6+(y+e)/10) (hs9 : s≤9) :
    SixNineSourceRows j c y s := by
  have hjcases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨
      j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 := by omega
  rcases hjcases with rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  all_goals have hccases : c=0 ∨ c=1 := by omega
  all_goals rcases hccases with rfl | rfl
  all_goals have hecases : e=0 ∨ e=1 := by omega
  all_goals rcases hecases with rfl | rfl
  all_goals simp only [Nat.reduceMul,Nat.reduceAdd] at hy
  all_goals rcases hy with rfl
  all_goals simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hs
  all_goals rcases hs with rfl
  all_goals unfold SixNineSourceRows
  all_goals first | decide | omega

private theorem six_nine_row_head (j c y s : Nat)
    (hrows : SixNineSourceRows j c y s) :
    (j=0 ∨ j=1 ∨ j=5 ∨ j=6) ∧ (j=6 → c=0) := by
  rcases hrows with ⟨hj,hc,hy,hs⟩ | ⟨hj,hc,hy,hs⟩ |
    ⟨hj,hc,hy,hs⟩ | ⟨hj,hc,hy,hs⟩ | ⟨hj,hc,hy,hs⟩ |
    ⟨hj,hc,hy,hs⟩ | ⟨hj,hc,hy,hs⟩
  all_goals constructor
  all_goals omega

/-- The complete terminal10 equation acts on the actual J.  Empty J and
S are excluded only by their actual reverse-inlet1 outlet0.  The remaining
tails are allowed to be empty; their carries are the literal outlets. -/
theorem phase52_six_nine_sources
    (J Y S : List Nat) (hJ : bounded J) (hY : bounded Y) (hS : bounded S)
    (hJr : exitCarry J.reverse 1=0)
    (hYword : Y=N152CarrySeparation.NeutralRunInverse.aligned J 0 1)
    (h52 : phase52Prefix (6::Y)=(9::S)++[10])
    (hSr : exitCarry S.reverse 1=0) :
    J≠[] ∧ Y≠[] ∧ S≠[] ∧
      phase52SixResidual Y=S++[10] ∧
      SixNineSourceRows (J.headD 0) (exitCarry J.tail.reverse 1)
        (Y.headD 0) (S.headD 0) ∧
      (S.headD 0=9 → exitCarry S.tail.reverse 1=0) := by
  have hfull : 9::phase52SixResidual Y=9::(S++[10]) := by
    have hh := (phase52_six_factor Y hY).symm.trans h52
    simpa only [List.cons_append] using hh
  have hres : phase52SixResidual Y=S++[10] := (List.cons.inj hfull).2
  cases S with
  | nil =>
    have hbad : (1:Nat)=0 := by
      simpa only [List.reverse_nil,exitCarry] using hSr
    exact False.elim ((by decide : (1:Nat)≠0) hbad)
  | cons s T =>
    have hT : bounded T := by
      intro a ha
      exact hS a (List.mem_cons_of_mem s ha)
    have hsquot : (s+exitCarry T.reverse 1)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hSr
    have hs9 : s≤9 := by omega
    have hsport : s=9 → exitCarry T.reverse 1=0 := by
      intro hs
      omega
    cases J with
    | nil =>
      have hbad : (1:Nat)=0 := by
        simpa only [List.reverse_nil,exitCarry] using hJr
      exact False.elim ((by decide : (1:Nat)≠0) hbad)
    | cons j P =>
      have hP : bounded P := by
        intro a ha
        exact hJ a (List.mem_cons_of_mem j ha)
      let c := exitCarry P.reverse 1
      have hc : c≤1 := exit_bound P.reverse 1 (by decide)
        (fun a ha => hP a (List.mem_reverse.mp ha))
      have hjr : (j+c)/10=0 := by
        simpa only [c,List.reverse_cons,exit_append,exitCarry] using hJr
      have hjlt : j<10 := by omega
      have hjclt : j+c<10 := by omega
      have hjm : j%10=j := Nat.mod_eq_of_lt hjlt
      have hjcm : (j+c)%10=j+c := Nat.mod_eq_of_lt hjclt
      have hjq : j/10=0 := Nat.div_eq_of_lt hjlt
      let y := 2*j+c
      let R := N152CarrySeparation.NeutralRunInverse.aligned P 0 1
      have hsum : j+(j+c)=y := by
        dsimp only [y]
        omega
      have hYshape : Y=y::R := by
        have hh := hYword.trans (aligned_cons j P 0 1)
        change Y=(j%10+(j+c)%10)::
          N152CarrySeparation.NeutralRunInverse.aligned P (j/10) 1 at hh
        rw [hjm,hjcm,hjq,hsum] at hh
        exact hh
      have hR : bounded R := by
        intro a ha
        apply hY a
        rw [hYshape]
        exact List.mem_cons_of_mem y ha
      let e := exitCarry R.reverse 1
      have he : e≤1 := exit_bound R.reverse 1 (by decide)
        (fun a ha => hR a (List.mem_reverse.mp ha))
      have hh := congrArg (fun A : List Nat => A.headD 0) hres
      have hshead : s=y%10+6+(y+e)/10 := by
        have heq : y%10+(6+(y+e)/10)=s := by
          simpa only [hYshape,phase52SixResidual,digits,e,Nat.add_zero,
            List.cons_append,List.zipWith_cons_cons,List.headD_cons,
            List.reverse_cons,exit_append,exitCarry] using hh
        omega
      have hrows := phase52_six_source_scalar j c y s e hc he hjr rfl hshead hs9
      refine ⟨List.cons_ne_nil _ _,?_,List.cons_ne_nil _ _,hres,?_,?_⟩
      · rw [hYshape]
        exact List.cons_ne_nil _ _
      · simpa only [hYshape,List.headD_cons,List.tail_cons,c] using hrows
      · simpa only [List.headD_cons,List.tail_cons] using hsport

private theorem phase50_three_head_scalar
    (z d x r j : Nat) (hd : d≤1) (hr : r≤1)
    (hzr : (z+d)/10=0) (hx : x=2*z+d)
    (hj : j=(x+1)%10+1+(x+r)/10)
    (hset : j=0 ∨ j=1 ∨ j=5 ∨ j=6) :
    (z=1 ∧ d=1 ∧ x=3 ∧ j=5) ∨
    (z=2 ∧ d=0 ∧ x=4 ∧ j=6) ∨
    (z=4 ∧ d=1 ∧ x=9 ∧ j=1 ∧ r=0) ∨
    (z=6 ∧ d=0 ∧ x=12 ∧ j=5) ∨
    (z=6 ∧ d=1 ∧ x=13 ∧ j=6) := by
  have hzcases : z=0 ∨ z=1 ∨ z=2 ∨ z=3 ∨ z=4 ∨
      z=5 ∨ z=6 ∨ z=7 ∨ z=8 ∨ z=9 := by omega
  rcases hzcases with rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  all_goals have hdcases : d=0 ∨ d=1 := by omega
  all_goals rcases hdcases with rfl | rfl
  all_goals have hrcases : r=0 ∨ r=1 := by omega
  all_goals rcases hrcases with rfl | rfl
  all_goals simp only [Nat.reduceMul,Nat.reduceAdd] at hx
  all_goals rcases hx with rfl
  all_goals simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hj
  all_goals rcases hj with rfl
  all_goals first | decide | omega

private theorem three_tail_first_set (z d x j c r : Nat)
    (hrows : ThreeTailSourceRows z d x j c r) :
    z=1 ∨ z=2 ∨ z=4 ∨ z=6 := by
  rcases hrows with ⟨hz,hd,hx,hj⟩ | ⟨hz,hd,hx,hj,hc⟩ |
    ⟨hz,hd,hx,hj,hr⟩ | ⟨hz,hd,hx,hj⟩ | ⟨hz,hd,hx,hj,hc⟩
  all_goals omega

/-- The phase50 equation uses precisely the J constrained above.
The complete terminal16 excludes an empty V; no arbitrary following
carry or nonempty residual tail is introduced.  The r=0 in the third row
is the reverse0 outlet of the actual X tail. -/
theorem phase50_three_suffix_rows
    (V X J Y S : List Nat) (hV : bounded V) (hX : bounded X)
    (hJne : J≠[]) (hVr : exitCarry V.reverse 0=0)
    (hXword : X=N152CarrySeparation.NeutralRunInverse.aligned V 0 0)
    (h50 : phase50SevenResidual X 11=J++[16])
    (h52rows : SixNineSourceRows (J.headD 0)
      (exitCarry J.tail.reverse 1) (Y.headD 0) (S.headD 0)) :
    V≠[] ∧ X≠[] ∧
      ThreeTailSourceRows (V.headD 0) (exitCarry V.tail.reverse 0)
        (X.headD 0) (J.headD 0) (exitCarry J.tail.reverse 1)
        (exitCarry X.tail.reverse 0) := by
  cases J with
  | nil => exact False.elim (hJne rfl)
  | cons j P =>
    cases V with
    | nil =>
      have hXnil : X=[] := by
        simpa only [N152CarrySeparation.NeutralRunInverse.aligned,digits,
          List.reverse_nil,List.zipWith_nil_left] using hXword
      have hlen := congrArg List.length h50
      have hbad : 1=P.length+2 := by
        simpa only [hXnil,phase50SevenResidual,digits,exitCarry,
          List.reverse_nil,List.nil_append,List.zipWith_cons_cons,
          List.zipWith_nil_left,List.length_cons,List.length_nil,
          List.length_append,Nat.reduceAdd,Nat.add_assoc] using hlen
      exact False.elim (by omega)
    | cons z R =>
      have hR : bounded R := by
        intro a ha
        exact hV a (List.mem_cons_of_mem z ha)
      let d := exitCarry R.reverse 0
      have hd : d≤1 := exit_bound R.reverse 0 (by decide)
        (fun a ha => hR a (List.mem_reverse.mp ha))
      have hquot : (z+d)/10=0 := by
        simpa only [d,List.reverse_cons,exit_append,exitCarry] using hVr
      have hzlt : z<10 := by omega
      have hzdlt : z+d<10 := by omega
      have hzm : z%10=z := Nat.mod_eq_of_lt hzlt
      have hzdm : (z+d)%10=z+d := Nat.mod_eq_of_lt hzdlt
      have hzq : z/10=0 := Nat.div_eq_of_lt hzlt
      let x := 2*z+d
      let T := N152CarrySeparation.NeutralRunInverse.aligned R 0 0
      have hsum : z+(z+d)=x := by
        dsimp only [x]
        omega
      have hXshape : X=x::T := by
        have hh := hXword.trans (aligned_cons z R 0 0)
        change X=(z%10+(z+d)%10)::
          N152CarrySeparation.NeutralRunInverse.aligned R (z/10) 0 at hh
        rw [hzm,hzdm,hzq,hsum] at hh
        exact hh
      have hT : bounded T := by
        intro a ha
        apply hX a
        rw [hXshape]
        exact List.mem_cons_of_mem x ha
      let r := exitCarry T.reverse 0
      have hr : r≤1 := exit_bound T.reverse 0 (by decide)
        (fun a ha => hT a (List.mem_reverse.mp ha))
      have hXr : exitCarry X.reverse 0≤1 := exit_bound X.reverse 0 (by decide)
        (fun a ha => hX a (List.mem_reverse.mp ha))
      have hmod : (11+exitCarry X.reverse 0)%10=1+exitCarry X.reverse 0 := by omega
      have hh := congrArg (fun A : List Nat => A.headD 0) h50
      simp only [phase50SevenResidual,hmod] at hh
      have hj : j=(x+1)%10+1+(x+r)/10 := by
        have heq : (x+1)%10+(1+(x+r)/10)=j := by
          simpa only [hXshape,digits,r,List.cons_append,List.zipWith_cons_cons,
            List.headD_cons,List.reverse_cons,exit_append,exitCarry] using hh
        omega
      have hchoices := six_nine_row_head j (exitCarry P.reverse 1)
        (Y.headD 0) (S.headD 0)
        (by simpa only [List.headD_cons,List.tail_cons] using h52rows)
      have hbase := phase50_three_head_scalar z d x r j hd hr hquot rfl hj hchoices.1
      have hout : ThreeTailSourceRows z d x j (exitCarry P.reverse 1) r := by
        rcases hbase with ⟨hz,hd,hx,hj⟩ | ⟨hz,hd,hx,hj⟩ |
          ⟨hz,hd,hx,hj,hr⟩ | ⟨hz,hd,hx,hj⟩ | ⟨hz,hd,hx,hj⟩
        · exact Or.inl ⟨hz,hd,hx,hj⟩
        · exact Or.inr (Or.inl ⟨hz,hd,hx,hj,hchoices.2 hj⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨hz,hd,hx,hj,hr⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hz,hd,hx,hj⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr
            ⟨hz,hd,hx,hj,hchoices.2 hj⟩)))
      refine ⟨List.cons_ne_nil _ _,?_,?_⟩
      · rw [hXshape]
        exact List.cons_ne_nil _ _
      · simpa only [hXshape,List.headD_cons,List.tail_cons,d,r] using hout

private theorem actual_five_head_pins (a q b c k e : Nat)
    (ha : a=5) (hrows : FortyNineFiftyTwoRows a q b c k e) :
    q=0 ∧ b=11 ∧ c=3 ∧ k=0 ∧ e=6 := by
  rcases hrows with ⟨ha0,hq,hb,hc,hk,he⟩ |
    ⟨ha2,hq,hb,hc,hk,he⟩ | ⟨ha5,hq,hb,hc,hk,he⟩ |
    ⟨ha7,hq,hb,hc,hk,he⟩
  · exact False.elim ((by decide : (5:Nat)≠0) (ha.symm.trans ha0))
  · exact False.elim ((by decide : (5:Nat)≠2) (ha.symm.trans ha2))
  · exact ⟨hq,hb,hc,hk,he⟩
  · exact False.elim ((by decide : (5:Nat)≠7) (ha.symm.trans ha7))

abbrev FiveZeroSameJWords (Q : Nat → List Nat) : Prop :=
  ∃ V X J Y S : List Nat,
    Q 49=5::V ∧ Q 50=11::X ∧ Q 51=3::J ∧
    Q 52=6::Y ∧ Q 53=9::S ∧
    bounded V ∧ V≠[] ∧ bounded X ∧ X≠[] ∧
    bounded J ∧ J≠[] ∧ bounded Y ∧ Y≠[] ∧
    bounded S ∧ S≠[] ∧
    exitCarry V 0=0 ∧ exitCarry V.reverse 0=0 ∧
    exitCarry J 0=1 ∧ exitCarry J.reverse 1=0 ∧
    exitCarry S.reverse 1=0 ∧
    X=N152CarrySeparation.NeutralRunInverse.aligned V 0 0 ∧
    Y=N152CarrySeparation.NeutralRunInverse.aligned J 0 1 ∧
    phase50SevenResidual X 11=J++[16] ∧
    phase52SixResidual Y=S++[10] ∧
    SixNineSourceRows (J.headD 0) (exitCarry J.tail.reverse 1)
      (Y.headD 0) (S.headD 0) ∧
    ThreeTailSourceRows (V.headD 0) (exitCarry V.tail.reverse 0)
      (X.headD 0) (J.headD 0) (exitCarry J.tail.reverse 1)
      (exitCarry X.tail.reverse 0) ∧
    (S.headD 0=9 → exitCarry S.tail.reverse 1=0) ∧
    (V.headD 0=1 ∨ V.headD 0=2 ∨ V.headD 0=4 ∨ V.headD 0=6)

abbrev FiveZeroSameJTrace (Q : Nat → List Nat) : Prop :=
  FiveZeroHeadFiveTrace Q ∧ Head12CompleteTrace Q ∧ FiftyHeadTrace Q ∧
    FiftyOneFiftyThreeTrace Q ∧ FortyNineFiftyTwoTrace Q ∧
    ((Q 43).tail.headD 0=5 →
      exitCarry (Q 43).tail.tail.reverse 0=0 → FiveZeroSameJWords Q)

/-- Retain the complete K5 head5 producer and all four generic trace
predicates. The five actual tails are identified before either residual
is used. The J in terminal16 is literally the J in terminal10. -/
theorem returning_phase39_five_six_five_zero_same_j
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6) :
    FiveZeroSameJTrace Q := by
  have hprior := returning_phase39_five_six_phase49_five Q h hsix hp
  have hgeneric := returning_phase49_fiftytwo_head_rows Q h
  refine ⟨hprior,hgeneric.1,hgeneric.2.1,hgeneric.2.2.1,hgeneric.2.2.2,?_⟩
  intro hk5 hnext0
  have h49five : (Q 49).headD 0=5 := (hprior.2 hk5 hnext0).2
  have hgen := hgeneric.2.2.2
  have hpins := actual_five_head_pins
    ((Q 49).headD 0) (exitCarry (Q 49).tail.reverse 0)
    ((Q 50).headD 0) ((Q 51).headD 0)
    (exitCarry (Q 51).tail.reverse 1) ((Q 52).headD 0)
    h49five hgen.2
  obtain ⟨hVactualr,h50head,h51head,hJactualr,h52head⟩ := hpins
  obtain ⟨h49,h50,h51,h49f,h49r,h50word,h50map,
    a,V,b,X,c,J,h49word,h50shape,h51shape,hV,hX,hJ,hXrest,
    hquot,hb,hc,hq,hu⟩ := hgen.1
  have ha5 : a=5 := by
    simpa only [h49word,List.headD_cons] using h49five
  rcases ha5 with rfl
  have hb11 : b=11 := by
    simpa only [h50shape,List.headD_cons] using h50head
  rcases hb11 with rfl
  have hc3 : c=3 := by
    simpa only [h51shape,List.headD_cons] using h51head
  rcases hc3 with rfl
  have hXword : X=N152CarrySeparation.NeutralRunInverse.aligned V 0 0 := by
    simpa only [Nat.reduceAdd,Nat.reduceDiv] using hXrest
  have hVr : exitCarry V.reverse 0=0 := by
    simpa only [h49word,List.tail_cons] using hVactualr
  have hVf : exitCarry V 0=0 := by
    simpa only [h49word,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using h49f
  have hJr : exitCarry J.reverse 1=0 := by
    simpa only [h51shape,List.tail_cons] using hJactualr
  have hfull := hgeneric.2.2.1
  obtain ⟨hEdges,h51full,h52,h53,h51f,h51r,h52word,h52map,h53map,h53r,
    h51rows,S,h53word,hS,hSne,hSr,h54word⟩ := hfull
  have hJf : exitCarry J 0=1 := by
    simpa only [h51shape,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using h51f
  let Y := N152CarrySeparation.NeutralRunInverse.aligned J 0 1
  have h52shape : Q 52=6::Y := by
    have hh := h52word.trans
      (congrArg (fun A : List Nat =>
        N152CarrySeparation.NeutralRunInverse.aligned A 0 1) h51shape)
    simpa only [aligned_cons,hJr,Y,Nat.reduceAdd,Nat.reduceMod,
      Nat.reduceDiv] using hh
  have hY : bounded Y := by
    intro a ha
    apply h52 a
    rw [h52shape]
    exact List.mem_cons_of_mem 6 ha
  have hmap52 : phase52Prefix (6::Y)=(9::S)++[10] :=
    (congrArg phase52Prefix h52shape).symm.trans
      (h52map.trans (congrArg (fun A : List Nat => A++[10]) h53word))
  have hmap50 : phase50SevenResidual X 11=J++[16] := by
    have heq : phase50Prefix (11::X)=(3::J)++[16] :=
      (congrArg phase50Prefix h50shape).symm.trans
        (h50map.trans (congrArg (fun A : List Nat => A++[16]) h51shape))
    have hcat : 3::phase50SevenResidual X 11=3::(J++[16]) := by
      simpa only [List.cons_append] using (phase50_eleven_factor X hX).symm.trans heq
    exact (List.cons.inj hcat).2
  have hnew52 := phase52_six_nine_sources J Y S hJ hY hS hJr rfl hmap52 hSr
  obtain ⟨hJne,hYne,hSne2,hres52,hrows52,hS9⟩ := hnew52
  have hnew50 := phase50_three_suffix_rows V X J Y S
    hV hX hJne hVr hXword hmap50 hrows52
  obtain ⟨hVne,hXne,hrows50⟩ := hnew50
  have hVset := three_tail_first_set (V.headD 0) (exitCarry V.tail.reverse 0)
    (X.headD 0) (J.headD 0) (exitCarry J.tail.reverse 1)
    (exitCarry X.tail.reverse 0) hrows50
  exact ⟨V,X,J,Y,S,h49word,h50shape,h51shape,h52shape,h53word,
    hV,hVne,hX,hXne,hJ,hJne,hY,hYne,hS,hSne,hVf,hVr,hJf,hJr,hSr,
    hXword,rfl,hmap50,hres52,hrows52,hrows50,hS9,hVset⟩

/-- The original phase12 terminal2 and phase33 second9 hypotheses remain
explicit. The full earlier continuation and every producer above survive
unchanged; only the conditional actual K5/following-zero arm is refined. -/
theorem returning_phase12_two_second9_five_zero_same_j
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9) :
    SecondNineContinuationTrace Q ∧ FiveZeroSameJTrace Q := by
  have ht := returning_phase12_two_second9_complete_continuation Q h P hrow12 h9
  exact ⟨ht,returning_phase39_five_six_five_zero_same_j Q h
    ht.1.2.1.2.2.1 ht.2.2.2.2.1⟩

#print axioms phase52_six_nine_sources
#print axioms phase50_three_suffix_rows
#print axioms returning_phase39_five_six_five_zero_same_j
#print axioms returning_phase12_two_second9_five_zero_same_j
end PhaseFortyThreeFiveZeroSameJ
end UniformCapLeftTailDynamics
