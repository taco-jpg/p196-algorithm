import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeThreeHeadSeven

/-! The literal J in Q51=7::J is shared by both complete residuals.
The phase50 terminal16 and phase52 terminal10 remain in the result.
All rows below are necessary actual-source conditions. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseThirtyThreeTwelveCoupledTrace PhaseFortySixFiftyComplete
open PhaseFiftyHeadExclusion PhaseFortySevenFollowingPorts
open PhaseFortyThreeSixSources PhaseFortyThreeThreeSources
open PhaseFortyThreeThreeRefinement PhaseThirtyNineFiveSixSources
open PhaseFortyThreeThreeLater PhaseFortyThreeThreeLaterRows
open PhaseFiftyOneFiftyThreeComplete PhaseFortyThreeThreeHeadSeven
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFortyThreeThreeSameJ

def phase52FifteenResidual (Y : List Nat) : List Nat :=
  List.zipWith (·+·) (digits Y 1++[4+exitCarry Y 1])
    ((5+exitCarry Y.reverse 1)::(digits Y.reverse 1).reverse)

def FifteenNineSourceRows (j c y s e : Nat) : Prop :=
  (j=9 ∧ c=1 ∧ y=9 ∧ s=5+e) ∨
  (j=10 ∧ c=0 ∧ y=0 ∧ s=6) ∨
  (j=10 ∧ c=1 ∧ y=1 ∧ s=7) ∨
  (j=11 ∧ c=0 ∧ y=2 ∧ s=8) ∨
  (j=11 ∧ c=1 ∧ y=3 ∧ s=9) ∨
  (j=14 ∧ c=1 ∧ y=9 ∧ s=5+e) ∨
  (j=15 ∧ c=0 ∧ y=10 ∧ s=7) ∨
  (j=15 ∧ c=1 ∧ y=11 ∧ s=8) ∨
  (j=16 ∧ c=0 ∧ y=12 ∧ s=9)

def SevenTailSourceRows (z d x j c : Nat) : Prop :=
  (z=4 ∧ d=0 ∧ x=8 ∧ j=14 ∧ c=1) ∨
  (z=6 ∧ d=0 ∧ x=12 ∧ j=9 ∧ c=1) ∨
  (z=6 ∧ d=1 ∧ x=13 ∧ j=10) ∨
  (z=7 ∧ d=0 ∧ x=14 ∧ j=11) ∨
  (z=8 ∧ d=1 ∧ x=17 ∧ j=14 ∧ c=1) ∨
  (z=9 ∧ d=0 ∧ x=18 ∧ j=15)

/-- Keep the fixed padding arithmetic outside actual-word proof contexts. -/
private theorem fifteen_carry_arithmetic
    (r : Nat) (hr : r≤1) :
    (15+r)/10=1 ∧ (15+r)%10=5+r := by
  constructor <;> omega

private theorem zero_quotient_head_port
    (s t : Nat) (ht : t≤1) (hquot : (s+t)/10=0) :
    s≤9 ∧ (s=9 → t=0) := by
  constructor
  · omega
  · intro hs
    omega

private theorem one_ne_add_two (n : Nat) : (1:Nat)≠n+2 := by
  omega

private theorem zero_quotient_source_bounds
    (z d : Nat) (hquot : (z+d)/10=0) :
    z<10 ∧ z+d<10 := by
  constructor <;> omega

private theorem double_source_sum (z d : Nat) :
    z+(z+d)=2*z+d := by
  omega

/-- Read only the scalar row predicate; no full residual or aligned word
is present while selecting the possible head values. -/
private theorem fifteen_nine_head_choices
    (j c y s e : Nat) (hrows : FifteenNineSourceRows j c y s e) :
    j=9 ∨ j=10 ∨ j=11 ∨ j=14 ∨ j=15 ∨ j=16 := by
  rcases hrows with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9
  · exact Or.inl h1.1
  · exact Or.inr (Or.inl h2.1)
  · exact Or.inr (Or.inl h3.1)
  · exact Or.inr (Or.inr (Or.inl h4.1))
  · exact Or.inr (Or.inr (Or.inl h5.1))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h6.1)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h7.1))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h8.1))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h9.1))))

private theorem fifteen_nine_high_head_port
    (j c y s e : Nat) (hrows : FifteenNineSourceRows j c y s e)
    (hselected : j=9 ∨ j=14) : c=1 := by
  rcases hrows with ⟨hHead,hCarry,hAligned,hTarget⟩ |
    ⟨hHead,hCarry,hAligned,hTarget⟩ | ⟨hHead,hCarry,hAligned,hTarget⟩ |
    ⟨hHead,hCarry,hAligned,hTarget⟩ | ⟨hHead,hCarry,hAligned,hTarget⟩ |
    ⟨hHead,hCarry,hAligned,hTarget⟩ | ⟨hHead,hCarry,hAligned,hTarget⟩ |
    ⟨hHead,hCarry,hAligned,hTarget⟩ | ⟨hHead,hCarry,hAligned,hTarget⟩
  all_goals omega

private theorem phase52_fifteen_factor
    (Y : List Nat) (hY : bounded Y) :
    phase52Prefix (15::Y)=9::phase52FifteenResidual Y := by
  have hr : exitCarry Y.reverse 1≤1 := exit_bound Y.reverse 1 (by decide)
    (fun x hx => hY x (List.mem_reverse.mp hx))
  have hfixed := fifteen_carry_arithmetic (exitCarry Y.reverse 1) hr
  have hdiv : (15+exitCarry Y.reverse 1)/10=1 := hfixed.1
  have hmod : (15+exitCarry Y.reverse 1)%10=5+exitCarry Y.reverse 1 := hfixed.2
  have hrev : exitCarry (15::Y).reverse 1=1 := by
    rw [List.reverse_cons,exit_append]
    change (15+exitCarry Y.reverse 1)/10=1
    exact hdiv
  have hhi := ffba_twelve_nine_nine_reverse_digits_cons 15 Y 1
  simp only [phase52Prefix,phase52FifteenResidual,hrev,hhi,hmod,
    digits,exitCarry,List.cons_append,List.zipWith_cons_cons,
    Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]

private theorem phase52_fifteen_source_scalar
    (j c y s e : Nat) (hj : j≤18) (hc : c≤1) (he : e≤1)
    (hjr : (j+c)/10=1)
    (hy : y=j%10+(j+c)%10)
    (hs : s=(y+1)%10+5+(y+e)/10) (hs9 : s≤9) :
    FifteenNineSourceRows j c y s e := by
  have hj9 : 9≤j := by omega
  have hjcases :
      j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 ∨
      j=14 ∨ j=15 ∨ j=16 ∨ j=17 ∨ j=18 := by omega
  rcases hjcases with rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  all_goals have hccases : c=0 ∨ c=1 := by omega
  all_goals rcases hccases with rfl | rfl
  all_goals simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hy
  all_goals rcases hy with rfl
  all_goals (simp [FifteenNineSourceRows] <;> omega)

/-- The full phase52 terminal10 equation constrains the actual J.
Neither J nor S is assumed nonempty. Their boundary cases are discharged
from the original reverse port and the complete residual length. -/
theorem phase52_fifteen_nine_sources
    (J Y S : List Nat) (hJ : bounded J) (hY : bounded Y) (hS : bounded S)
    (hJr : exitCarry J.reverse 1=1)
    (hYword : Y=N152CarrySeparation.NeutralRunInverse.aligned J 0 1)
    (h52 : phase52Prefix (15::Y)=(9::S)++[10])
    (hSr : exitCarry S.reverse 1=0) :
    J≠[] ∧ Y≠[] ∧ S≠[] ∧
      phase52FifteenResidual Y=S++[10] ∧
      FifteenNineSourceRows (J.headD 0) (exitCarry J.tail.reverse 1)
        (Y.headD 0) (S.headD 0) (exitCarry Y.tail.reverse 1) ∧
      (S.headD 0=9 → exitCarry S.tail.reverse 1=0) := by
  have hfull : 9::phase52FifteenResidual Y=9::(S++[10]) := by
    have hh := (phase52_fifteen_factor Y hY).symm.trans h52
    simpa only [List.cons_append] using hh
  have hres : phase52FifteenResidual Y=S++[10] := (List.cons.inj hfull).2
  cases S with
  | nil =>
    have hbad : (1:Nat)=0 := by
      simpa only [List.reverse_nil,exitCarry] using hSr
    exact False.elim ((by decide : (1:Nat)≠0) hbad)
  | cons s T =>
    have hT : bounded T := by
      intro a ha
      exact hS a (List.mem_cons_of_mem s ha)
    have ht : exitCarry T.reverse 1≤1 := exit_bound T.reverse 1 (by decide)
      (fun a ha => hT a (List.mem_reverse.mp ha))
    have hsquot : (s+exitCarry T.reverse 1)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hSr
    have hheadPort := zero_quotient_head_port s (exitCarry T.reverse 1) ht hsquot
    have hs9 : s≤9 := hheadPort.1
    have hsport : s=9 → exitCarry T.reverse 1=0 := hheadPort.2
    cases J with
    | nil =>
      have hYnil : Y=[] := by
        simpa only [N152CarrySeparation.NeutralRunInverse.aligned,digits,
          List.reverse_nil,List.zipWith_nil_left] using hYword
      have hlen := congrArg List.length hres
      have hbad : 1=T.length+2 := by
        simpa only [hYnil,phase52FifteenResidual,digits,exitCarry,
          List.reverse_nil,List.nil_append,List.zipWith_cons_cons,
          List.zipWith_nil_left,List.length_cons,List.length_nil,
          List.length_append,Nat.reduceAdd,Nat.add_assoc] using hlen
      exact False.elim ((one_ne_add_two T.length) hbad)
    | cons j P =>
      have hP : bounded P := by
        intro a ha
        exact hJ a (List.mem_cons_of_mem j ha)
      have hj : j≤18 := hJ j List.mem_cons_self
      let c := exitCarry P.reverse 1
      have hc : c≤1 := exit_bound P.reverse 1 (by decide)
        (fun a ha => hP a (List.mem_reverse.mp ha))
      have hjr : (j+c)/10=1 := by
        simpa only [c,List.reverse_cons,exit_append,exitCarry] using hJr
      let y := j%10+(j+c)%10
      let R := N152CarrySeparation.NeutralRunInverse.aligned P (j/10) 1
      have hYshape : Y=y::R := by
        have hh := hYword.trans (aligned_cons j P 0 1)
        change Y=(j%10+(j+c)%10)::
          N152CarrySeparation.NeutralRunInverse.aligned P (j/10) 1 at hh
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
      have hshead : s=(y+1)%10+5+(y+e)/10 := by
        have heq : (y+1)%10+(5+(y+e)/10)=s := by
          simpa only [hYshape,phase52FifteenResidual,digits,e,
            List.cons_append,List.zipWith_cons_cons,List.headD_cons,
            List.reverse_cons,exit_append,exitCarry] using hh
        exact heq.symm.trans (Nat.add_assoc _ _ _).symm
      have hrows := phase52_fifteen_source_scalar j c y s e hj hc he hjr rfl hshead hs9
      refine ⟨List.cons_ne_nil _ _,?_,List.cons_ne_nil _ _,hres,?_,?_⟩
      · rw [hYshape]
        exact List.cons_ne_nil _ _
      · simpa only [hYshape,List.headD_cons,List.tail_cons,c,e] using hrows
      · simpa only [List.headD_cons,List.tail_cons] using hsport

private theorem phase50_seven_head_scalar
    (z d x r j : Nat) (hz4 : 4≤z) (hd : d≤1) (hr : r≤1)
    (hzr : (z+d)/10=0) (hx : x=2*z+d)
    (hj : j=(x+1)%10+5+(x+r)/10)
    (hset : j=9 ∨ j=10 ∨ j=11 ∨ j=14 ∨ j=15 ∨ j=16) :
    (z=4 ∧ d=0 ∧ x=8 ∧ j=14) ∨
    (z=6 ∧ d=0 ∧ x=12 ∧ j=9) ∨
    (z=6 ∧ d=1 ∧ x=13 ∧ j=10) ∨
    (z=7 ∧ d=0 ∧ x=14 ∧ j=11) ∨
    (z=8 ∧ d=1 ∧ x=17 ∧ j=14) ∨
    (z=9 ∧ d=0 ∧ x=18 ∧ j=15) := by
  have hzcases : z=4 ∨ z=5 ∨ z=6 ∨ z=7 ∨ z=8 ∨ z=9 := by omega
  rcases hzcases with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals have hdcases : d=0 ∨ d=1 := by omega
  all_goals rcases hdcases with rfl | rfl
  all_goals simp only [Nat.reduceMul,Nat.reduceAdd] at hx
  all_goals rcases hx with rfl
  all_goals (simp <;> omega)

/-- The same J also receives the full phase50 terminal16 residual.
The actual reverse0 source port bounds z+d below10; the phase52 rows
then remove precisely the incompatible second-source alternatives. -/
theorem phase50_seven_suffix_rows
    (z : Nat) (R X J Y S : List Nat)
    (hR : bounded R) (hX : bounded X) (hJne : J≠[])
    (hz4 : 4≤z) (hzr : exitCarry (z::R).reverse 0=0)
    (hXword : X=N152CarrySeparation.NeutralRunInverse.aligned (z::R) 0 0)
    (h50 : phase50SevenResidual X 15=J++[16])
    (h52rows : FifteenNineSourceRows (J.headD 0)
      (exitCarry J.tail.reverse 1) (Y.headD 0)
      (S.headD 0) (exitCarry Y.tail.reverse 1)) :
    SevenTailSourceRows z (exitCarry R.reverse 0) (X.headD 0)
      (J.headD 0) (exitCarry J.tail.reverse 1) := by
  let d := exitCarry R.reverse 0
  have hd : d≤1 := exit_bound R.reverse 0 (by decide)
    (fun a ha => hR a (List.mem_reverse.mp ha))
  have hquot : (z+d)/10=0 := by
    simpa only [d,List.reverse_cons,exit_append,exitCarry] using hzr
  have hsmall := zero_quotient_source_bounds z d hquot
  have hzlt : z<10 := hsmall.1
  have hzdlt : z+d<10 := hsmall.2
  have hzm : z%10=z := Nat.mod_eq_of_lt hzlt
  have hzdm : (z+d)%10=z+d := Nat.mod_eq_of_lt hzdlt
  have hzq : z/10=0 := Nat.div_eq_of_lt hzlt
  let x := 2*z+d
  let T := N152CarrySeparation.NeutralRunInverse.aligned R 0 0
  have hsum : z+(z+d)=x := double_source_sum z d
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
  have hmod : (15+exitCarry X.reverse 0)%10=5+exitCarry X.reverse 0 :=
    (fifteen_carry_arithmetic (exitCarry X.reverse 0) hXr).2
  cases J with
  | nil => exact False.elim (hJne rfl)
  | cons j P =>
    have hh := congrArg (fun A : List Nat => A.headD 0) h50
    simp only [phase50SevenResidual,hmod] at hh
    have hj : j=(x+1)%10+5+(x+r)/10 := by
      have heq : (x+1)%10+(5+(x+r)/10)=j := by
        simpa only [hXshape,digits,r,List.cons_append,List.zipWith_cons_cons,
          List.headD_cons,List.reverse_cons,exit_append,exitCarry] using hh
      exact heq.symm.trans (Nat.add_assoc _ _ _).symm
    have hscalarRows : FifteenNineSourceRows j (exitCarry P.reverse 1)
        (Y.headD 0) (S.headD 0) (exitCarry Y.tail.reverse 1) := by
      simpa only [List.headD_cons,List.tail_cons] using h52rows
    have hset : j=9 ∨ j=10 ∨ j=11 ∨ j=14 ∨ j=15 ∨ j=16 :=
      fifteen_nine_head_choices j (exitCarry P.reverse 1)
        (Y.headD 0) (S.headD 0) (exitCarry Y.tail.reverse 1) hscalarRows
    have hport : j=9 ∨ j=14 → exitCarry P.reverse 1=1 :=
      fifteen_nine_high_head_port j (exitCarry P.reverse 1)
        (Y.headD 0) (S.headD 0) (exitCarry Y.tail.reverse 1) hscalarRows
    have hbase := phase50_seven_head_scalar z d x r j hz4 hd hr hquot rfl hj hset
    have hout : SevenTailSourceRows z d x j (exitCarry P.reverse 1) := by
      rcases hbase with ⟨hz,hd,hx,hj⟩ | ⟨hz,hd,hx,hj⟩ |
        ⟨hz,hd,hx,hj⟩ | ⟨hz,hd,hx,hj⟩ | ⟨hz,hd,hx,hj⟩ |
        ⟨hz,hd,hx,hj⟩
      · exact Or.inl ⟨hz,hd,hx,hj,hport (Or.inr hj)⟩
      · exact Or.inr (Or.inl ⟨hz,hd,hx,hj,hport (Or.inl hj)⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨hz,hd,hx,hj⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hz,hd,hx,hj⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨hz,hd,hx,hj,hport (Or.inr hj)⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr ⟨hz,hd,hx,hj⟩))))
    simpa only [hXshape,List.headD_cons,List.tail_cons,d] using hout

abbrev ThreeSameJTrace (Q : Nat → List Nat) : Prop :=
  ∃ (z : Nat) (R X J Y S : List Nat),
    Q 49=7::z::R ∧ Q 50=15::X ∧ Q 51=7::J ∧
    Q 52=15::Y ∧ Q 53=9::S ∧
    bounded R ∧ R≠[] ∧ bounded X ∧ bounded J ∧ J≠[] ∧
    bounded Y ∧ Y≠[] ∧ bounded S ∧ S≠[] ∧
    exitCarry J 0=1 ∧ exitCarry J.reverse 1=1 ∧
    exitCarry S.reverse 1=0 ∧ exitCarry (z::R).reverse 0=0 ∧
    X=N152CarrySeparation.NeutralRunInverse.aligned (z::R) 0 0 ∧
    Y=N152CarrySeparation.NeutralRunInverse.aligned J 0 1 ∧
    phase50SevenResidual X 15=J++[16] ∧
    phase52FifteenResidual Y=S++[10] ∧
    FifteenNineSourceRows (J.headD 0) (exitCarry J.tail.reverse 1)
      (Y.headD 0) (S.headD 0) (exitCarry Y.tail.reverse 1) ∧
    SevenTailSourceRows z (exitCarry R.reverse 0) (X.headD 0)
      (J.headD 0) (exitCarry J.tail.reverse 1) ∧
    (S.headD 0=9 → exitCarry S.tail.reverse 1=0)

/-- Retain all ten prior predicates and attach both complete residuals
on the original literal J. No second existential source is selected. -/
theorem returning_phase43_three_same_j
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk3 : (Q 43).tail.headD 0=3) :
    Head12CompleteTrace Q ∧ FiftyHeadTrace Q ∧ FortySevenPortTrace Q ∧
      FortyThreeSixSourceTrace Q ∧ FortyThreeThreeTrace Q ∧
      FiveSixSecondRows ((Q 39).tail.headD 0)
        (exitCarry (Q 39).tail.tail.reverse 1)
        ((Q 41).tail.headD 0) (exitCarry (Q 41).tail.tail.reverse 1)
        ((Q 43).tail.headD 0) ∧ ThreeActualTrace Q ∧ ThreeLaterTrace Q ∧ ThreeLaterHeadTrace Q ∧ ThreeHeadSevenTrace Q ∧ ThreeSameJTrace Q := by
  have hprior := returning_phase43_three_head_seven Q h hsix hp hk3
  have hkeep := hprior
  obtain ⟨hHead12,h50,h47ports,hSix,hThree,hSixRows,hActual,
    hLater,hHeadRows,hSeven⟩ := hprior
  have hfull := hSeven.1
  have hrel := hSeven.2
  obtain ⟨hEdges,h51,h52,h53,h51f,h51r,h52word,h52map,h53map,h53r,
    h51rows,S,h53word,hS,hSne,hSr,h54⟩ := hfull
  obtain ⟨hH7,hG15,hK15,hHself,hJactual,hJactualne,hJactualf,
    hJactualr,hKactual,hZactualr,hRowsSeven,hWset⟩ := hrel
  obtain ⟨U,W,h45,hUword,hThreeSource,hwords⟩ := hLater
  obtain ⟨w,n,v,z,s,P,E,F,Y0,R,X,J,hWword,hw,hP,hPne,hPf,hsource,
    hn,hnlo,hnhi,hEword,hE,hEne,hNword,hVform,hAform,hFword,
    hF,hFne,hFlen,hFf,hv,hvlo,hvhi,hY0word,hY0,hDform,hz,
    hzlo,hzhi,hz9,hzhigh,hZform,hR,hRne,hRlen,hres48,hRf,
    hsdef,hs,hXword,hX,hGform,hHform,hres50⟩ := hwords
  have hsHead : 7+s=7 := by
    simpa only [hHform,List.headD_cons] using hH7
  have hs0 : s=0 := Nat.add_left_cancel hsHead
  have hHseven : Q 51=7::J := by
    simpa only [hs0,Nat.add_zero] using hHform
  have hGfifteen : Q 50=15::X := by
    simpa only [hs0,Nat.add_zero] using hGform
  have hJ : bounded J := by
    simpa only [hHseven,List.tail_cons] using hJactual
  have hJf : exitCarry J 0=1 := by
    simpa only [hHseven,List.tail_cons] using hJactualf
  have hJr : exitCarry J.reverse 1=1 := by
    simpa only [hHseven,List.tail_cons] using hJactualr
  let Y := N152CarrySeparation.NeutralRunInverse.aligned J 0 1
  have hKfifteen : Q 52=15::Y := by
    simpa only [hHseven,List.tail_cons,Y] using hKactual
  have hY : bounded Y := by
    intro a ha
    apply h52 a
    rw [hKfifteen]
    exact List.mem_cons_of_mem 15 ha
  have hmap52 : phase52Prefix (15::Y)=(9::S)++[10] := by
    simpa only [hKfifteen,h53word] using h52map
  have hmap50 : phase50SevenResidual X 15=J++[16] := by
    simpa only [hs0,Nat.add_zero] using hres50
  have hzr : exitCarry (z::R).reverse 0=0 := hsdef.symm.trans hs0
  have hnew52 := phase52_fifteen_nine_sources J Y S hJ hY hS hJr rfl hmap52 hSr
  obtain ⟨hJne,hYne,hSne2,hres52,hrows52,hS9⟩ := hnew52
  have hrows50 := phase50_seven_suffix_rows z R X J Y S
    hR hX hJne hzlo hzr hXword hmap50 hrows52
  have htrace : ThreeSameJTrace Q := by
    exact ⟨z,R,X,J,Y,S,hZform,hGfifteen,hHseven,hKfifteen,h53word,
      hR,hRne,hX,hJ,hJne,hY,hYne,hS,hSne,hJf,hJr,hSr,hzr,
      hXword,rfl,hmap50,hres52,hrows52,hrows50,hS9⟩
  exact ⟨hkeep.1,hkeep.2.1,hkeep.2.2.1,hkeep.2.2.2.1,
    hkeep.2.2.2.2.1,hkeep.2.2.2.2.2.1,hkeep.2.2.2.2.2.2.1,
    hkeep.2.2.2.2.2.2.2.1,hkeep.2.2.2.2.2.2.2.2.1,
    hkeep.2.2.2.2.2.2.2.2.2,htrace⟩

#print axioms phase52_fifteen_nine_sources
#print axioms phase50_seven_suffix_rows
#print axioms returning_phase43_three_same_j
end PhaseFortyThreeThreeSameJ
end UniformCapLeftTailDynamics
