import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeTwoLateZero
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeThreeSameJ
import Lean.PrivateName

/-! The actual K2 word Q49=7::9::R has one shared later suffix chain.
The complete phase50 terminal16 and phase52 terminal10 maps are retained.
The generic raw source rows are reused without a physical K3 premise. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFortySixFiftyComplete PhaseFiftyHeadExclusion
open PhaseFiftyOneFiftyThreeComplete PhaseFortyNineFiftyTwoHeadRows
open PhaseFortyThreeThreeLater PhaseFortyThreeThreeSameJ
open PhaseFortyThreeTwoUniformFiltered PhaseFortyThreeTwoZeroFollowing
open PhaseFortyThreeTwoLateZero PhaseTwelveTwoSecondNineContinuation
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

macro "ffba_two_same_j_fifteen_factor" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeThreeLater
    `UniformCapLeftTailDynamics.PhaseFortyThreeThreeLater.phase50_fifteen_sixteen_factor))

namespace PhaseFortyThreeTwoSameJ

def twoFiftyResidual (X : List Nat) : List Nat :=
  List.zipWith (·+·) (digits X 1++[8+exitCarry X 1])
    ((8+exitCarry X.reverse 0)::(digits X.reverse 0).reverse)

def twoFiftyTwoResidual (Y : List Nat) (p : Nat) : List Nat :=
  List.zipWith (·+·) (digits Y 1++[4+exitCarry Y 1])
    ((p+exitCarry Y.reverse 1)::(digits Y.reverse 1).reverse)

private theorem phase50_eighteen_factor
    (X : List Nat) (hX : bounded X) :
    phase50SevenResidual (18::X) 15=15::twoFiftyResidual X := by
  have hr : exitCarry X.reverse 0≤1 := exit_bound X.reverse 0 (by decide)
    (fun a ha => hX a (List.mem_reverse.mp ha))
  have hdiv : (18+exitCarry X.reverse 0)/10=1 := by omega
  have hmod : (18+exitCarry X.reverse 0)%10=8+exitCarry X.reverse 0 := by omega
  have hrev : exitCarry (18::X).reverse 0=1 := by
    rw [List.reverse_cons,exit_append]
    change (18+exitCarry X.reverse 0)/10=1
    exact hdiv
  have hhi := ffba_twelve_nine_nine_reverse_digits_cons 18 X 0
  unfold phase50SevenResidual twoFiftyResidual
  rw [hrev,hhi]
  simp only [hmod,digits,exitCarry,List.cons_append,List.zipWith_cons_cons,
    Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]

private theorem phase52_ten_eleven_factor
    (p : Nat) (Y : List Nat) (hp : p≤1) (hY : bounded Y) :
    phase52FifteenResidual ((10+p)::Y)=
      (7+p)::twoFiftyTwoResidual Y p := by
  have hr : exitCarry Y.reverse 1≤1 := exit_bound Y.reverse 1 (by decide)
    (fun a ha => hY a (List.mem_reverse.mp ha))
  have hdiv : (10+p+exitCarry Y.reverse 1)/10=1 := by omega
  have hmod : (10+p+exitCarry Y.reverse 1)%10=p+exitCarry Y.reverse 1 := by omega
  have hlowdiv : (10+p+1)/10=1 := by omega
  have hlowmod : (10+p+1)%10=1+p := by omega
  have hcell : (1+p)+6=7+p := by omega
  have hrev : exitCarry ((10+p)::Y).reverse 1=1 := by
    rw [List.reverse_cons,exit_append]
    change (10+p+exitCarry Y.reverse 1)/10=1
    exact hdiv
  have hhi := ffba_twelve_nine_nine_reverse_digits_cons (10+p) Y 1
  unfold phase52FifteenResidual twoFiftyTwoResidual
  rw [hrev,hhi]
  simp only [hmod,digits,exitCarry,List.cons_append,List.zipWith_cons_cons,
    hlowdiv,hlowmod,Nat.reduceAdd,hcell]

private theorem nine_source_fifteen
    (d x j c : Nat) (h : SevenTailSourceRows 9 d x j c) :
    d=0 ∧ x=18 ∧ j=15 := by
  simpa [SevenTailSourceRows] using h

private theorem fifteen_source_next
    (p y s e : Nat) (h : FifteenNineSourceRows 15 p y s e) :
    y=10+p ∧ s=7+p := by
  rcases h with ⟨ha,hb,hc,hd⟩ | ⟨ha,hb,hc,hd⟩ |
    ⟨ha,hb,hc,hd⟩ | ⟨ha,hb,hc,hd⟩ | ⟨ha,hb,hc,hd⟩ |
    ⟨ha,hb,hc,hd⟩ | ⟨ha,hb,hc,hd⟩ | ⟨ha,hb,hc,hd⟩ |
    ⟨ha,hb,hc,hd⟩
  all_goals omega

abbrev TwoSameJWords (Q : Nat → List Nat) : Prop :=
  ∃ (p : Nat) (R X J Y S : List Nat),
    Q 49=7::9::R ∧ Q 50=15::18::X ∧ Q 51=7::15::J ∧
    Q 52=15::(10+p)::Y ∧ Q 53=9::(7+p)::S ∧
    bounded R ∧ R≠[] ∧ bounded X ∧ X≠[] ∧
    bounded J ∧ J≠[] ∧ bounded Y ∧ Y≠[] ∧ bounded S ∧ S≠[] ∧
    exitCarry R 0=0 ∧ exitCarry R.reverse 0=0 ∧
    exitCarry J 1=1 ∧ p=exitCarry J.reverse 1 ∧ p≤1 ∧
    exitCarry ((7+p)::S).reverse 1=0 ∧
    X=N152CarrySeparation.NeutralRunInverse.aligned R 0 0 ∧
    Y=N152CarrySeparation.NeutralRunInverse.aligned J 1 1 ∧
    X.length=R.length ∧ J.length=R.length ∧
    Y.length=R.length ∧ S.length=R.length ∧
    phase50SevenResidual (18::X) 15=(15::J)++[16] ∧
    twoFiftyResidual X=J++[16] ∧
    phase52FifteenResidual ((10+p)::Y)=((7+p)::S)++[10] ∧
    twoFiftyTwoResidual Y p=S++[10] ∧
    SevenTailSourceRows 9 0 18 15 p ∧
    FifteenNineSourceRows 15 p (10+p) (7+p) (exitCarry Y.reverse 1)

/-- Generic raw phase50/52 source lemmas are applied to the same actual
Q49 second9 word. The complete maps are used before any terminal is peeled. -/
theorem phase49_nine_same_j_complete
    (Q : Nat → List Nat)
    (hgen : FortyNineFiftyTwoWords (Q 49) (Q 50) (Q 51))
    (hfull : FiftyOneFiftyThreeTrace Q)
    (h49head : (Q 49).headD 0=7)
    (h50head : (Q 50).headD 0=15)
    (h51head : (Q 51).headD 0=7)
    (h51next : exitCarry (Q 51).tail.reverse 1=1)
    (h49second : (Q 49).tail.headD 0=9)
    (h49following : exitCarry (Q 49).tail.tail.reverse 0=0) :
    TwoSameJWords Q := by
  obtain ⟨h49,h50,h51,h49f,h49r,h50word,h50map,
    a,T,b,X0,c,J0,h49form,h50form,h51form,
    hT,hX0,hJ0,hX0word,hquot,hb,hc,hq,hu⟩ := hgen
  obtain ⟨hEdges,_h51,h52,h53,h51f,h51r,h52word,h52map,h53map,h53r,
    h51rows,S0,h53word,hS0,hS0ne,hS0r,h54word⟩ := hfull
  have ha : a=7 := by
    simpa only [h49form,List.headD_cons] using h49head
  have hb15 : b=15 := by
    simpa only [h50form,List.headD_cons] using h50head
  have hc7 : c=7 := by
    simpa only [h51form,List.headD_cons] using h51head
  have hT9 : T.headD 0=9 := by
    simpa only [h49form,List.tail_cons] using h49second
  obtain ⟨R,hTword⟩ : ∃ R : List Nat,T=9::R := by
    cases T with
    | nil =>
      have hbad : (0:Nat)=9 := hT9
      exact False.elim (by omega)
    | cons t R =>
      have ht : t=9 := hT9
      exact ⟨R,by simpa only [ht]⟩
  have hR : bounded R := by
    intro x hx
    apply hT x
    rw [hTword]
    exact List.mem_cons_of_mem 9 hx
  have h49shape : Q 49=7::9::R := by
    simpa only [ha,hTword] using h49form
  have h50shape : Q 50=15::X0 := by
    simpa only [hb15] using h50form
  have h51shape : Q 51=7::J0 := by
    simpa only [hc7] using h51form
  have hRf : exitCarry R 0=0 := by
    simpa only [h49shape,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using h49f
  have hRr : exitCarry R.reverse 0=0 := by
    simpa only [h49shape,List.tail_cons] using h49following
  have h9Rr : exitCarry (9::R).reverse 0=0 := by
    simp only [List.reverse_cons,exit_append,exitCarry,hRr,
      Nat.reduceAdd,Nat.reduceDiv]
  have hXbase : X0=N152CarrySeparation.NeutralRunInverse.aligned (9::R) 0 0 := by
    simpa only [ha,hTword,Nat.reduceAdd,Nat.reduceDiv] using hX0word
  have hJ0f : exitCarry J0 0=1 := by
    simpa only [h51shape,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using h51f
  have hJ0r : exitCarry J0.reverse 1=1 := by
    simpa only [h51shape,List.tail_cons] using h51next
  have hfactor : phase50Prefix (15::X0)=7::phase50SevenResidual X0 15 := by
    simpa only [Nat.add_zero] using
      (ffba_two_same_j_fifteen_factor 0 X0 (by decide) hX0)
  have hmap50 : phase50SevenResidual X0 15=J0++[16] := by
    have hm : phase50Prefix (15::X0)=(7::J0)++[16] := by
      simpa only [h50shape,h51shape] using h50map
    have hh : 7::phase50SevenResidual X0 15=7::(J0++[16]) := by
      simpa only [List.cons_append] using hfactor.symm.trans hm
    exact (List.cons.inj hh).2
  let Y0 := N152CarrySeparation.NeutralRunInverse.aligned J0 0 1
  have h52shape : Q 52=15::Y0 := by
    have hm : Q 52=N152CarrySeparation.NeutralRunInverse.aligned (7::J0) 0 1 := by
      simpa only [h51shape] using h52word
    have hh := hm.trans (aligned_cons 7 J0 0 1)
    simpa only [Y0,hJ0r,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,
      Nat.reduceDiv] using hh
  have hY0 : bounded Y0 := by
    intro x hx
    apply h52 x
    rw [h52shape]
    exact List.mem_cons_of_mem 15 hx
  have hmap52 : phase52Prefix (15::Y0)=(9::S0)++[10] := by
    simpa only [h52shape,h53word] using h52map
  have hraw52 := phase52_fifteen_nine_sources J0 Y0 S0
    hJ0 hY0 hS0 hJ0r rfl hmap52 hS0r
  obtain ⟨hJ0ne,hY0ne,_hS0ne,hres52,hrows52,hS9⟩ := hraw52
  have hrows50 := phase50_seven_suffix_rows 9 R X0 J0 Y0 S0
    hR hX0 hJ0ne (by decide) h9Rr hXbase hmap50 hrows52
  have hJ15 : J0.headD 0=15 :=
    (nine_source_fifteen _ _ _ _ hrows50).2.2
  obtain ⟨J,hJword⟩ : ∃ J : List Nat,J0=15::J := by
    cases J0 with
    | nil => exact False.elim (hJ0ne rfl)
    | cons j J =>
      have hj : j=15 := hJ15
      exact ⟨J,by simpa only [hj]⟩
  have hJ : bounded J := by
    intro x hx
    apply hJ0 x
    rw [hJword]
    exact List.mem_cons_of_mem 15 hx
  let p := exitCarry J.reverse 1
  have hp : p≤1 := exit_bound J.reverse 1 (by decide)
    (fun x hx => hJ x (List.mem_reverse.mp hx))
  have hrows52j : FifteenNineSourceRows 15 p
      (Y0.headD 0) (S0.headD 0) (exitCarry Y0.tail.reverse 1) := by
    simpa only [hJword,List.headD_cons,List.tail_cons,p] using hrows52
  have hShead : S0.headD 0=7+p :=
    (fifteen_source_next _ _ _ _ hrows52j).2
  obtain ⟨S,hSword⟩ : ∃ S : List Nat,S0=(7+p)::S := by
    cases S0 with
    | nil => exact False.elim (hS0ne rfl)
    | cons s S =>
      have hs : s=7+p := hShead
      exact ⟨S,by simpa only [hs]⟩
  have hS : bounded S := by
    intro x hx
    apply hS0 x
    rw [hSword]
    exact List.mem_cons_of_mem (7+p) hx
  let X := N152CarrySeparation.NeutralRunInverse.aligned R 0 0
  have hXshape : X0=18::X := by
    have hh := hXbase.trans (aligned_cons 9 R 0 0)
    simpa only [X,hRr,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,
      Nat.reduceDiv] using hh
  have hX : bounded X := by
    intro x hx
    apply hX0 x
    rw [hXshape]
    exact List.mem_cons_of_mem 18 hx
  let Y := N152CarrySeparation.NeutralRunInverse.aligned J 1 1
  have hYshape : Y0=(10+p)::Y := by
    have hm : Y0=N152CarrySeparation.NeutralRunInverse.aligned (15::J) 0 1 := by
      simp only [Y0,hJword]
    have hh := hm.trans (aligned_cons 15 J 0 1)
    change Y0=(15%10+(15+p)%10)::
      N152CarrySeparation.NeutralRunInverse.aligned J (15/10) 1 at hh
    have hmod : (15+p)%10=5+p := by omega
    have hadd : 5+(5+p)=10+p := by omega
    simpa only [Y,Nat.reduceMod,Nat.reduceDiv,hmod,hadd] using hh
  have hY : bounded Y := by
    intro x hx
    apply hY0 x
    rw [hYshape]
    exact List.mem_cons_of_mem (10+p) hx
  have hfull50 : phase50SevenResidual (18::X) 15=(15::J)++[16] := by
    simpa only [hXshape,hJword] using hmap50
  have hdeep50 : twoFiftyResidual X=J++[16] := by
    have hh : 15::twoFiftyResidual X=15::(J++[16]) := by
      simpa only [List.cons_append] using
        (phase50_eighteen_factor X hX).symm.trans hfull50
    exact (List.cons.inj hh).2
  have hfull52 :
      phase52FifteenResidual ((10+p)::Y)=((7+p)::S)++[10] := by
    simpa only [hYshape,hSword] using hres52
  have hdeep52 : twoFiftyTwoResidual Y p=S++[10] := by
    have hh : (7+p)::twoFiftyTwoResidual Y p=(7+p)::(S++[10]) := by
      simpa only [List.cons_append] using
        (phase52_ten_eleven_factor p Y hp hY).symm.trans hfull52
    exact (List.cons.inj hh).2
  have hXlen : X.length=R.length := by
    simp [X,N152CarrySeparation.NeutralRunInverse.aligned,digits_length]
  have hYJlen : Y.length=J.length := by
    simp [Y,N152CarrySeparation.NeutralRunInverse.aligned,digits_length]
  have hXJlen : X.length=J.length := by
    have hh : X.length+1=J.length+1 := by
      simpa [twoFiftyResidual,digits_length] using congrArg List.length hdeep50
    exact Nat.add_right_cancel hh
  have hYSlen : Y.length=S.length := by
    have hh : Y.length+1=S.length+1 := by
      simpa [twoFiftyTwoResidual,digits_length] using congrArg List.length hdeep52
    exact Nat.add_right_cancel hh
  have hJlen : J.length=R.length := hXJlen.symm.trans hXlen
  have hYlen : Y.length=R.length := hYJlen.trans hJlen
  have hSlen : S.length=R.length := hYSlen.symm.trans hYlen
  have hRne : R≠[] := by
    intro hnil
    have hXnil : X=[] := by
      simp only [X,hnil,N152CarrySeparation.NeutralRunInverse.aligned,
        digits,List.reverse_nil,List.zipWith_nil_left]
    have hJnil : J=[] := List.length_eq_zero_iff.mp
      (hJlen.trans (by simp only [hnil,List.length_nil]))
    have hh := congrArg (fun A : List Nat => A.headD 0) hdeep50
    have hbad : (17:Nat)=16 := by
      simpa only [hXnil,hJnil,twoFiftyResidual,digits,exitCarry,
        List.reverse_nil,List.nil_append,List.zipWith_cons_cons,
        List.zipWith_nil_left,List.headD_cons,Nat.reduceAdd] using hh
    exact False.elim (by omega)
  have hXne : X≠[] := by
    intro hnil
    exact hRne (List.length_eq_zero_iff.mp
      (hXlen.symm.trans (by simp only [hnil,List.length_nil])))
  have hJne : J≠[] := by
    intro hnil
    exact hRne (List.length_eq_zero_iff.mp
      (hJlen.symm.trans (by simp only [hnil,List.length_nil])))
  have hYne : Y≠[] := by
    intro hnil
    exact hRne (List.length_eq_zero_iff.mp
      (hYlen.symm.trans (by simp only [hnil,List.length_nil])))
  have hSne : S≠[] := by
    intro hnil
    exact hRne (List.length_eq_zero_iff.mp
      (hSlen.symm.trans (by simp only [hnil,List.length_nil])))
  have hJf : exitCarry J 1=1 := by
    simpa only [hJword,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hJ0f
  have hSr : exitCarry ((7+p)::S).reverse 1=0 := by
    simpa only [hSword] using hS0r
  have hrow50 : SevenTailSourceRows 9 0 18 15 p := by
    simpa only [hRr,hXshape,hJword,List.headD_cons,List.tail_cons,p] using hrows50
  have hrow52 : FifteenNineSourceRows 15 p (10+p) (7+p)
      (exitCarry Y.reverse 1) := by
    simpa only [hYshape,hSword,List.headD_cons,List.tail_cons] using hrows52j
  refine ⟨p,R,X,J,Y,S,h49shape,?_,?_,?_,?_,
    hR,hRne,hX,hXne,hJ,hJne,hY,hYne,hS,hSne,
    hRf,hRr,hJf,rfl,hp,hSr,rfl,rfl,
    hXlen,hJlen,hYlen,hSlen,hfull50,hdeep50,hfull52,hdeep52,hrow50,hrow52⟩
  · simpa only [hXshape] using h50shape
  · simpa only [hJword] using h51shape
  · simpa only [hYshape] using h52shape
  · simpa only [hSword] using h53word

abbrev TwoSameJTrace (Q : Nat → List Nat) : Prop :=
  TwoLateZeroTrace Q ∧ TwoSameJWords Q

/-- The complete K2 producer is retained. Only generic raw phase50/52
lemmas are called; no physical theorem with a K3 premise is used. -/
theorem returning_phase43_two_same_j
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk2 : (Q 43).tail.headD 0=2) :
    TwoSameJTrace Q := by
  have hprior := returning_phase43_two_late_zero Q h hsix hp hk2
  have hkeep := hprior
  obtain ⟨hFiltered,_hZero,hLate⟩ := hprior
  obtain ⟨_hOpening,hGeneric,hPorts⟩ := hFiltered
  obtain ⟨_hHead12,_hFifty,hUniform,hFortyNine⟩ := hGeneric
  obtain ⟨_h47r,_h47,_h48,h49,h49r,h50,h51,h51r,_h52⟩ := hPorts
  obtain ⟨_hL,_hLr,_hW,_hWr,_hA,_hAr,_hD,_hDr,h49second,h49following,
    _hC,_hCr,_hN,_hNr⟩ := hLate
  exact ⟨hkeep,phase49_nine_same_j_complete Q hFortyNine.1 hUniform
    h49 h50 h51 h51r h49second h49following⟩

/-- The original complete terminal2/second9 continuation is kept before
the K2 conditional trace, with the same physical Q and original P. -/
theorem returning_phase12_two_second9_two_same_j
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk2 : (Q 43).tail.headD 0=2) :
    SecondNineContinuationTrace Q ∧ TwoSameJTrace Q := by
  have ht := returning_phase12_two_second9_complete_continuation Q h P hrow12 h9
  exact ⟨ht,returning_phase43_two_same_j Q h ht.1.2.1.2.2.1
    ht.2.2.2.2.1 hk2⟩

#print axioms phase49_nine_same_j_complete
#print axioms returning_phase43_two_same_j
#print axioms returning_phase12_two_second9_two_same_j
end PhaseFortyThreeTwoSameJ
end UniformCapLeftTailDynamics
