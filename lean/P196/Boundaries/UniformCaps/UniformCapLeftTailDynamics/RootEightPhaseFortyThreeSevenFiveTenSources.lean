import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenFiveSameCJoin
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyEightNineExclusionRaw
import Lean.PrivateName

/-! The phase40 a10 arm retains its actual zero-inlet residual. Joining
that whole terminal10 equation to the same phase42 terminal4 map forces
the actual reverse1 outlet to zero and three correlated following rows. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFortyThreeSevenPhaseFortySources
open PhaseFortyThreeSevenPhaseFortyTwoPreimages
open PhaseFortyThreeSevenFivePhaseFortyTwoPreimages
open PhaseFortyThreeSevenFiveSameCJoin PhaseFortyThreeSevenFiveEarlierRows
open PhaseTwelveTwoSecondNineContinuation
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFortyThreeSevenFiveTenSources

macro "ffba_seven_five_ten_aligned_high_bound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyEightNineExclusionRaw
    `UniformCapLeftTailDynamics.PhaseFortyEightNineExclusionRaw.phase48_aligned_high_head_bound))

def TenPhase42Rows (d z m k w : Nat) : Prop :=
  (d=4 ∧ z=0 ∧ m=8 ∧ k=9 ∧ w=1) ∨
  (d=8 ∧ z=1 ∧ m=17 ∧ k=9 ∧ w=1) ∨
  (d=9 ∧ z=0 ∧ m=18 ∧ k=10)

/-- The aligned-high bound is reused from accepted609. All other
calculations concern this small scalar context and the actual two exits. -/
private theorem phase42_small_head_scalar
    (d z m v t k w : Nat)
    (hd : d≤10) (hz : z≤1) (hv : v≤1) (ht : t≤1) (hw : w≤1)
    (htdef : t=(d+z)/10) (hm : m=d%10+(d+z)%10)
    (hk : k=(m+1)%10+t+(m+v)/10)
    (hkr : (k+w)/10=1) :
    t=0 ∧ TenPhase42Rows d z m k w := by
  have htzero : t=0 := by
    by_cases hn : t=0
    · exact hn
    · have htone : t=1 := by omega
      have hcarry : (d+z)/10=1 := htdef.symm.trans htone
      have hm17 : m≤17 := by
        rw [hm]
        exact ffba_seven_five_ten_aligned_high_bound d z (by omega) hz hcarry
      have hrbit : (m+v)/10≤1 := by omega
      have hdcases : d=9 ∨ d=10 := by omega
      rcases hdcases with hd9 | hd10
      · have hz1 : z=1 := by omega
        have hm9 : m=9 := by
          simpa only [hd9,hz1,Nat.reduceAdd,Nat.reduceMod] using hm
        have hk2 : k≤2 := by
          rw [hm9,htone] at hk
          simp only [Nat.reduceAdd,Nat.reduceMod,Nat.zero_add] at hk
          omega
        omega
      · have hzcase : z=0 ∨ z=1 := by omega
        rcases hzcase with hz0 | hz1
        · have hm0 : m=0 := by
            simpa only [hd10,hz0,Nat.reduceAdd,Nat.reduceMod] using hm
          have hk2 : k=2 := by
            simpa only [hm0,htone,Nat.reduceAdd,Nat.reduceMod,
              Nat.zero_add,Nat.div_eq_of_lt (by omega : v<10)] using hk
          omega
        · have hm1 : m=1 := by
            simpa only [hd10,hz1,Nat.reduceAdd,Nat.reduceMod] using hm
          have hq : (1+v)/10=0 := Nat.div_eq_of_lt (by omega)
          have hk3 : k=3 := by
            simpa only [hm1,htone,hq,Nat.reduceAdd,Nat.reduceMod] using hk
          omega
  have hsum : d+z<10 := by omega
  have hdm : d%10=d := Nat.mod_eq_of_lt (by omega)
  have hdzm : (d+z)%10=d+z := Nat.mod_eq_of_lt hsum
  have hlinear : m=d+d+z := by
    simpa only [hdm,hdzm,Nat.add_assoc] using hm
  have hm18 : m≤18 := by omega
  refine ⟨htzero,?_⟩
  unfold TenPhase42Rows
  by_cases hlow : m<10
  · by_cases hm9 : m=9
    · have hq : (m+v)/10≤1 := by omega
      have hk1 : k≤1 := by
        rw [hm9,htzero] at hk
        simp only [Nat.reduceAdd,Nat.reduceMod,Nat.zero_add] at hk
        omega
      omega
    · have hm8 : m≤8 := by omega
      have hq : (m+v)/10=0 := Nat.div_eq_of_lt (by omega)
      have hrem : (m+1)%10=m+1 := Nat.mod_eq_of_lt (by omega)
      have hklin : k=m+1 := by
        simpa only [htzero,hq,hrem,Nat.add_zero] using hk
      have hmval : m=8 := by omega
      exact Or.inl ⟨by omega,by omega,hmval,by omega,by omega⟩
  · have hq : (m+v)/10=1 := by omega
    have hrem : (m+1)%10=m-9 := by omega
    have hklin : k=m-8 := by
      rw [htzero,hq,hrem] at hk
      omega
    have hmcases : m=17 ∨ m=18 := by omega
    rcases hmcases with hm17 | hm18eq
    · exact Or.inr (Or.inl ⟨by omega,by omega,hm17,by omega,by omega⟩)
    · exact Or.inr (Or.inr ⟨by omega,by omega,hm18eq,by omega⟩)

/-- Both nil cases are ruled out by the complete terminal10 equation;
the actual reverse1 pad remains present in the head bound. -/
theorem phase40_zero_tail_head_bound
    (E D : List Nat) (hE : bounded E)
    (hmap : phase40FourteenTail 0 E=D++[10]) :
    E≠[] ∧ D≠[] ∧ E.length=D.length ∧ D.headD 0≤10 := by
  have hlen : E.length=D.length := by
    have hh := congrArg List.length hmap
    simp only [phase40FourteenTail,List.length_zipWith,List.length_append,
      List.length_cons,List.length_nil,digits_length,List.length_reverse,
      Nat.add_assoc,Nat.reduceAdd,Nat.min_self] at hh
    omega
  have hEne : E≠[] := by
    intro he
    have hd : D=[] := List.length_eq_zero_iff.mp (by
      simpa only [he,List.length_nil] using hlen.symm)
    have hh := congrArg (fun X : List Nat => X.headD 0) hmap
    have hbad : (5:Nat)=10 := by
      simpa only [he,hd,phase40FourteenTail,digits,exitCarry,
        List.reverse_nil,List.nil_append,List.zipWith_cons_cons,
        List.zipWith_nil_left,List.headD_cons,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hh
    exact (by decide : (5:Nat)≠10) hbad
  have hDne : D≠[] := by
    intro hd
    apply hEne
    exact List.length_eq_zero_iff.mp (by
      simpa only [hd,List.length_nil] using hlen)
  have hr : exitCarry E.reverse 1≤1 := exit_bound E.reverse 1 (by decide)
    (fun x hx => hE x (List.mem_reverse.mp hx))
  have hrmod : exitCarry E.reverse 1%10=exitCarry E.reverse 1 :=
    Nat.mod_eq_of_lt (by omega)
  obtain ⟨e,V,hEword⟩ := List.exists_cons_of_ne_nil hEne
  obtain ⟨d,T,hDword⟩ := List.exists_cons_of_ne_nil hDne
  have hcell : d=e%10+exitCarry E.reverse 1 := by
    have hh := congrArg (fun X : List Nat => X.headD 0) hmap
    have hmod : (0+exitCarry E.reverse 1)%10=exitCarry E.reverse 1 := by
      simpa only [Nat.zero_add] using hrmod
    rw [phase40FourteenTail,hmod] at hh
    simpa only [hEword,hDword,digits,List.cons_append,
      List.zipWith_cons_cons,List.headD_cons,Nat.reduceAdd,
      Nat.reduceDiv,Nat.add_zero] using hh.symm
  have hemod : e%10≤9 := Nat.le_of_lt_succ (Nat.mod_lt e (by decide))
  have hd10 : d≤10 := by omega
  exact ⟨hEne,hDne,hlen,by simpa only [hDword,List.headD_cons] using hd10⟩

abbrev TenPhase42Following (D M R : List Nat) : Prop :=
  ∃ d T m V k K,
    D=d::T ∧ M=m::V ∧ R=k::K ∧
    bounded T ∧ bounded V ∧ bounded K ∧
    V=N152CarrySeparation.NeutralRunInverse.aligned T (d/10) 1 ∧
    phase42AfterHead m V=K++[4] ∧
    TenPhase42Rows d (exitCarry T.reverse 1) m k (exitCarry K.reverse 0)

/-- The SAME target reverse0 outlet rules out t1. The following complete
terminal4 residual is kept, with its genuine (m+1)/10 inlet. -/
theorem phase42_five_small_head_rows
    (D M R : List Nat) (t : Nat)
    (hD : bounded D) (hM : bounded M) (hR : bounded R)
    (hDne : D≠[]) (hd10 : D.headD 0≤10)
    (ht : t=exitCarry D.reverse 1)
    (hMword : M=N152CarrySeparation.NeutralRunInverse.aligned D 0 1)
    (hRr : exitCarry R.reverse 0=1)
    (hmap : phase42FiveResidual M t=R++[4]) :
    t=0 ∧ TenPhase42Following D M R := by
  obtain ⟨d,T,hDword⟩ := List.exists_cons_of_ne_nil hDne
  have hT : bounded T := by
    intro x hx
    apply hD x
    rw [hDword]
    exact List.mem_cons_of_mem d hx
  have hz : exitCarry T.reverse 1≤1 := exit_bound T.reverse 1 (by decide)
    (fun x hx => hT x (List.mem_reverse.mp hx))
  have htbit : t≤1 := by
    rw [ht]
    exact exit_bound D.reverse 1 (by decide)
      (fun x hx => hD x (List.mem_reverse.mp hx))
  let m := d%10+(d+exitCarry T.reverse 1)%10
  let V := N152CarrySeparation.NeutralRunInverse.aligned T (d/10) 1
  have hMshape : M=m::V := by
    have hh := hMword
    rw [hDword,aligned_cons] at hh
    simpa only [m,V,Nat.add_zero] using hh
  have hV : bounded V := by
    intro x hx
    apply hM x
    rw [hMshape]
    exact List.mem_cons_of_mem m hx
  have hv : exitCarry V.reverse 0≤1 := exit_bound V.reverse 0 (by decide)
    (fun x hx => hV x (List.mem_reverse.mp hx))
  have hRne : R≠[] := by
    intro hr
    have hbad : (0:Nat)=1 := by
      simpa only [hr,List.reverse_nil,exitCarry] using hRr
    exact (by decide : (0:Nat)≠1) hbad
  obtain ⟨k,K,hRword⟩ := List.exists_cons_of_ne_nil hRne
  have hK : bounded K := by
    intro x hx
    apply hR x
    rw [hRword]
    exact List.mem_cons_of_mem k hx
  have hw : exitCarry K.reverse 0≤1 := exit_bound K.reverse 0 (by decide)
    (fun x hx => hK x (List.mem_reverse.mp hx))
  have htd : t=(d+exitCarry T.reverse 1)/10 := by
    simpa only [hDword,List.reverse_cons,exit_append,exitCarry] using ht
  have hkr : (k+exitCarry K.reverse 0)/10=1 := by
    simpa only [hRword,List.reverse_cons,exit_append,exitCarry] using hRr
  have hfactor :
      phase42FiveResidual (m::V) t=
        ((m+1)%10+t+(m+exitCarry V.reverse 0)/10)::
          phase42AfterHead m V := by
    unfold phase42FiveResidual phase42AfterHead
    rw [ffba_twelve_nine_nine_reverse_digits_cons m V 0]
    simp only [digits,exitCarry,List.reverse_cons,exit_append,
      List.cons_append,List.zipWith_cons_cons,Nat.add_assoc]
  have hfull :
      ((m+1)%10+t+(m+exitCarry V.reverse 0)/10)::
        phase42AfterHead m V=k::(K++[4]) :=
    hfactor.symm.trans
      (by simpa only [hMshape,hRword,List.cons_append] using hmap)
  have hk : k=(m+1)%10+t+(m+exitCarry V.reverse 0)/10 :=
    (List.cons.inj hfull).1.symm
  have hcut : phase42AfterHead m V=K++[4] := (List.cons.inj hfull).2
  have hd : d≤10 := by simpa only [hDword,List.headD_cons] using hd10
  have hrows := phase42_small_head_scalar d (exitCarry T.reverse 1)
    m (exitCarry V.reverse 0) t k (exitCarry K.reverse 0)
    hd hz hv htbit hw htd rfl hk hkr
  exact ⟨hrows.1,d,T,m,V,k,K,hDword,hMshape,hRword,hT,hV,hK,
    rfl,hcut,hrows.2⟩

abbrev Phase40TenRefinement (A B D M R : List Nat) (t : Nat) : Prop :=
  ∃ P E,
    A=10::P ∧ B=0::E ∧ bounded P ∧ bounded E ∧
    bounded D ∧ bounded M ∧ bounded R ∧ P≠[] ∧ E≠[] ∧ D≠[] ∧
    E=N152CarrySeparation.NeutralRunInverse.aligned P 1 1 ∧ exitCarry P.reverse 1=0 ∧
    M=N152CarrySeparation.NeutralRunInverse.aligned D 0 1 ∧ exitCarry D 0=1 ∧
    t=0 ∧ exitCarry D.reverse 1=0 ∧ exitCarry R.reverse 0=1 ∧
    D.headD 0≤10 ∧
    phase40AfterFourteen B=(5::D)++[10] ∧
    phase40FourteenTail 0 E=D++[10] ∧
    phase42FiveResidual M t=R++[4] ∧ TenPhase42Following D M R

/-- The a10 row is selected without changing any suffix witness or
introducing a new nonemptiness premise. Both full terminal maps remain. -/
theorem phase40_ten_preimage_rows
    (A B D M R : List Nat) (t : Nat)
    (hpre : Phase40FivePreimage A B D) (ha10 : A.headD 0=10)
    (hD : bounded D) (hM : bounded M) (hR : bounded R)
    (hDf : exitCarry D 0=1) (ht : t=exitCarry D.reverse 1)
    (hMword : M=N152CarrySeparation.NeutralRunInverse.aligned D 0 1)
    (hRr : exitCarry R.reverse 0=1)
    (hmap42 : phase42FiveResidual M t=R++[4]) :
    Phase40TenRefinement A B D M R t := by
  obtain ⟨a,P,b,E,r,hAword,hP,hBword,hE,hEdef,hrdef,hr,
    haout,hbdef,hmap40,hmapTail,hrows⟩ := hpre
  have ha : a=10 := by
    simpa only [hAword,List.headD_cons] using ha10
  have hzero : exitCarry P.reverse 1=0 ∧ b=0 := by
    rcases hrows with h10 | h9 | h14
    · exact ⟨h10.2.1,h10.2.2⟩
    · exact False.elim ((by decide : (10:Nat)≠9) (ha.symm.trans h9.1))
    · exact False.elim ((by decide : (10:Nat)≠14) (ha.symm.trans h14.1))
  have hEword : E=N152CarrySeparation.NeutralRunInverse.aligned P 1 1 := by
    simpa only [ha,Nat.reduceDiv] using hEdef
  have htail : phase40FourteenTail 0 E=D++[10] := by
    simpa only [hzero.2] using hmapTail
  have hsmall := phase40_zero_tail_head_bound E D hE htail
  have hPne : P≠[] := by
    intro hp
    apply hsmall.1
    simpa only [hp,N152CarrySeparation.NeutralRunInverse.aligned,
      digits,List.reverse_nil,List.zipWith_nil_left] using hEword
  have hnew := phase42_five_small_head_rows D M R t hD hM hR
    hsmall.2.1 hsmall.2.2.2 ht hMword hRr hmap42
  have hAr : A=10::P := by simpa only [ha] using hAword
  have hBr : B=0::E := by simpa only [hzero.2] using hBword
  exact ⟨P,E,hAr,hBr,hP,hE,hD,hM,hR,hPne,hsmall.1,hsmall.2.1,
    hEword,hzero.1,hMword,hDf,hnew.1,ht.symm.trans hnew.1,hRr,
    hsmall.2.2.2,hmap40,htail,hmap42,hnew.2⟩

abbrev SevenFiveTenTrace (Q : Nat → List Nat) : Prop :=
  (Q 39).tail.tail.headD 0=10 →
    ∃ A B D M R t,
      Q 39=11::6::A ∧ Q 40=2::14::B ∧
      Q 41=10::7::5::D ∧ Q 42=1::15::10::M ∧ Q 43=6::7::7::R ∧
      A=(Q 39).tail.tail ∧ B=(Q 40).tail.tail ∧
      D=(Q 41).tail.tail.tail ∧ Phase40TenRefinement A B D M R t

/-- This consequence is conditional only on the actual phase39 third
coefficient; the supplied entire same-C trace remains the caller's input. -/
theorem seven_five_ten_same_words
    (Q : Nat → List Nat) (hjoin : SevenFiveSameCJoinedTrace Q) :
    SevenFiveTenTrace Q := by
  intro h10
  obtain ⟨A,B,D,M,R,t,hQ39,hAactual,hQ40,hBactual,hQ41,hDactual,
    hQ42,hQ43,hA,hB,hD,hM,hR,hAne,hBne,hDne,hMne,hRne,
    hBdef,hAr,ht,htbit,hDf,hMdef,hMD,hRM,hNr,hRr,hRes40,hPre,hRes42⟩ :=
      hjoin
  have hA10 : A.headD 0=10 := by simpa only [hAactual] using h10
  have hnew := phase40_ten_preimage_rows A B D M R t hPre hA10
    hD hM hR hDf ht hMdef hRr hRes42
  have htzero : t=0 := by
    obtain ⟨P,E,hAword,hBword,hP,hE,hD0,hM0,hR0,hPne,hEne,hDne0,
      hEword,hPr,hMword,hDf0,ht0,hDr,hRr0,hd,h40,h40tail,h42,hFollow⟩ := hnew
    exact ht0
  have h42 : Q 42=1::15::10::M := by
    simpa only [htzero,Nat.add_zero] using hQ42
  have h43 : Q 43=6::7::7::R := by
    simpa only [htzero,Nat.add_zero] using hQ43
  exact ⟨A,B,D,M,R,t,hQ39,hQ40,hQ41,h42,h43,hAactual,hBactual,hDactual,hnew⟩

/-- All four complete prior predicates remain before the a10 consequence. -/
theorem returning_phase43_seven_five_ten_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7) (h5 : (Q 49).headD 0=5) :
    SevenFiveEarlierCompleteTrace Q ∧ SevenPhase40Trace Q ∧
      SevenFivePhase42PreimageTrace Q ∧ SevenFiveSameCJoinedTrace Q ∧
      SevenFiveTenTrace Q := by
  have hprior := returning_phase43_seven_five_same_c Q h hsix hp hk7 h5
  exact ⟨hprior.1,hprior.2.1,hprior.2.2.1,hprior.2.2.2,
    seven_five_ten_same_words Q hprior.2.2.2⟩

/-- The original terminal2 cut and full second9 continuation remain. -/
theorem returning_phase12_two_second9_seven_five_ten_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7) (h5 : (Q 49).headD 0=5) :
    SecondNineContinuationTrace Q ∧ SevenFiveEarlierCompleteTrace Q ∧
      SevenPhase40Trace Q ∧ SevenFivePhase42PreimageTrace Q ∧
      SevenFiveSameCJoinedTrace Q ∧ SevenFiveTenTrace Q := by
  have hprior := returning_phase12_two_second9_seven_five_same_c
    Q h P hrow12 h9 hk7 h5
  exact ⟨hprior.1,hprior.2.1,hprior.2.2.1,hprior.2.2.2.1,hprior.2.2.2.2,
    seven_five_ten_same_words Q hprior.2.2.2.2⟩

#print axioms phase40_zero_tail_head_bound
#print axioms phase42_five_small_head_rows
#print axioms phase40_ten_preimage_rows
#print axioms seven_five_ten_same_words
#print axioms returning_phase43_seven_five_ten_sources
#print axioms returning_phase12_two_second9_seven_five_ten_sources
end PhaseFortyThreeSevenFiveTenSources
end UniformCapLeftTailDynamics
