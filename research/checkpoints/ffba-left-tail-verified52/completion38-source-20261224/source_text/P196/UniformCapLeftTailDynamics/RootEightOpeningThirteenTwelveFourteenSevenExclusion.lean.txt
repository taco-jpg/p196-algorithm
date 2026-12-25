import P196.UniformCapLeftTailDynamics.RootEightOpeningThirteenTwelveFourteenPeel
import P196.UniformCapLeftTailDynamics.RootEightThirteenTwelveFourteenLateReverse

/-! Exclude only the t7/F7-head14 opening row. The early phase2/phase4
suffixes and the late phase8 suffixes are kept separate. Their common F7
is identified from the complete physical Q7 word. All residual terminals
4, 10 and 16 remain in the hypotheses. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseSixSevenComplete PhaseFourFiveComplete PhaseTwoThreeComplete
open OpeningThirteenTwelvePhaseFourPeel OpeningThirteenTwelveFourteenPeel
open PhaseTenNineElevenSource PhaseTwelvePrefix PhaseEightSixteenPrefix
open PhaseNineTwoCellSource PhaseSevenTwelveOneSource
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace OpeningThirteenTwelveFourteenSevenExclusion

private theorem reverse_zero_head_upper (A : List Nat)
    (hr : exitCarry A.reverse 0=0) : A.headD 0≤9 := by
  cases A with
  | nil => simp
  | cons a T =>
    have hdiv : (a+exitCarry T.reverse 0)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hr
    change a≤9
    omega

private theorem reverse_one_head_lower (A : List Nat)
    (hA : bounded A) (hne : A≠[]) (hr : exitCarry A.reverse 1=1) :
    9≤A.headD 0 := by
  cases A with
  | nil => exact False.elim (hne rfl)
  | cons a T =>
    have hT : bounded T := by
      intro x hx
      exact hA x (List.mem_cons_of_mem a hx)
    have hc : exitCarry T.reverse 1≤1 :=
      exit_bound T.reverse 1 (by decide)
        (fun x hx => hT x (List.mem_reverse.mp hx))
    have hdiv : (a+exitCarry T.reverse 1)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hr
    change 9≤a
    omega

private theorem phase2_two_eleven_head_upper
    (E : List Nat) (e : Nat) (hE : bounded E) (he : e=2 ∨ e=11) :
    (phase2Residual E e).headD 0≤12 := by
  cases E with
  | nil =>
    rcases he with rfl|rfl <;>
      simp [phase2Residual,digits,exitCarry]
  | cons x T =>
    have hc : exitCarry (x::T).reverse 0≤1 :=
      exit_bound (x::T).reverse 0 (by decide)
        (fun a ha => hE a (List.mem_reverse.mp ha))
    have hdigit : (x+e/10)%10≤9 := by omega
    have hpad : (e+exitCarry (x::T).reverse 0)%10≤3 := by
      rcases he with rfl|rfl <;> omega
    change (x+e/10)%10+(e+exitCarry (x::T).reverse 0)%10≤12
    omega

private theorem aligned_short_reverse_one_peel
    (D C : List Nat) (hD : bounded D) (hC : bounded C) (hDne : D≠[])
    (hDhead : D.headD 0≤12)
    (hDr : exitCarry D.reverse 1=1) (hDf : exitCarry D 0=1)
    (hCr : exitCarry C.reverse 1=1)
    (hmap : C=N152CarrySeparation.NeutralRunInverse.aligned D 0 1) :
    ∃ D4 C4, bounded D4 ∧ bounded C4 ∧ D4≠[] ∧ C4≠[] ∧
      D=9::D4 ∧ C=9::C4 ∧
      C4=N152CarrySeparation.NeutralRunInverse.aligned D4 0 1 ∧
      exitCarry D4.reverse 1=1 ∧ exitCarry D4 0=1 ∧
      exitCarry C4.reverse 1=1 := by
  cases D with
  | nil => exact False.elim (hDne rfl)
  | cons d D4 =>
    have hd : d≤18 := hD d List.mem_cons_self
    have hd12 : d≤12 := by
      simpa only [List.headD_cons] using hDhead
    have hD4 : bounded D4 := by
      intro x hx
      exact hD x (List.mem_cons_of_mem d hx)
    have hcD : exitCarry D4.reverse 1≤1 :=
      exit_bound D4.reverse 1 (by decide)
        (fun x hx => hD4 x (List.mem_reverse.mp hx))
    let C4 := N152CarrySeparation.NeutralRunInverse.aligned D4 (d/10) 1
    have hCword :
        C=(d%10+(d+exitCarry D4.reverse 1)%10)::C4 := by
      simpa only [aligned_cons,Nat.add_zero,C4] using hmap
    have hC4 : bounded C4 := by
      intro x hx
      apply hC x
      rw [hCword]
      exact List.mem_cons_of_mem _ hx
    have hcC : exitCarry C4.reverse 1≤1 :=
      exit_bound C4.reverse 1 (by decide)
        (fun x hx => hC4 x (List.mem_reverse.mp hx))
    have hdivD : (d+exitCarry D4.reverse 1)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hDr
    have hdivC :
        (d%10+(d+exitCarry D4.reverse 1)%10+
          exitCarry C4.reverse 1)/10=1 := by
      simpa only [hCword,List.reverse_cons,exit_append,exitCarry] using hCr
    have hd9 : d=9 := by omega
    subst d
    have hD4r : exitCarry D4.reverse 1=1 := by omega
    have hCnine : C=9::C4 := by
      simpa only [hD4r,Nat.reduceAdd,Nat.reduceMod] using hCword
    have hC4r : exitCarry C4.reverse 1=1 := by
      have hh : (9+exitCarry C4.reverse 1)/10=1 := by
        simpa only [hCnine,List.reverse_cons,exit_append,exitCarry] using hCr
      omega
    have hD4f : exitCarry D4 0=1 := by
      simpa only [exitCarry,Nat.add_zero,Nat.reduceDiv] using hDf
    have hD4ne : D4≠[] := by
      intro hnil
      simp only [hnil,exitCarry] at hD4f
    have hC4map :
        C4=N152CarrySeparation.NeutralRunInverse.aligned D4 0 1 := rfl
    have hC4ne : C4≠[] := by
      intro hnil
      cases D4 with
      | nil => exact hD4ne rfl
      | cons x T =>
        have hlen := congrArg List.length hC4map
        simp only [hnil,aligned_cons,List.length_nil,List.length_cons] at hlen
        omega
    exact ⟨D4,C4,hD4,hC4,hD4ne,hC4ne,rfl,hCnine,hC4map,hD4r,hD4f,hC4r⟩

private theorem aligned_reverse_one_head_upper
    (D C : List Nat) (hD : bounded D) (hDne : D≠[])
    (hDr : exitCarry D.reverse 1=1)
    (hmap : C=N152CarrySeparation.NeutralRunInverse.aligned D 0 1) :
    C.headD 0≤17 := by
  cases D with
  | nil => exact False.elim (hDne rfl)
  | cons d T =>
    have hd : d≤18 := hD d List.mem_cons_self
    have hT : bounded T := by
      intro x hx
      exact hD x (List.mem_cons_of_mem d hx)
    have hc : exitCarry T.reverse 1≤1 :=
      exit_bound T.reverse 1 (by decide)
        (fun x hx => hT x (List.mem_reverse.mp hx))
    have hdiv : (d+exitCarry T.reverse 1)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hDr
    have hhead : C.headD 0=d%10+(d+exitCarry T.reverse 1)%10 := by
      have hh := congrArg (fun W : List Nat => W.headD 0) hmap
      simpa only [aligned_cons,List.headD_cons,Nat.add_zero] using hh
    omega

private theorem phase4_neutral_head_upper
    (C J : List Nat) (hC : bounded C) (hCne : C≠[]) (hJne : J≠[])
    (hChead : C.headD 0≤17) (hCr : exitCarry C.reverse 1=1)
    (hmap : phase4Tail C 9 1=J++[10]) : J.headD 0≤8 := by
  have hClow : 9≤C.headD 0 := reverse_one_head_lower C hC hCne hCr
  cases C with
  | nil => exact False.elim (hCne rfl)
  | cons c T =>
    cases J with
    | nil => exact False.elim (hJne rfl)
    | cons j P =>
      have hcell : (c+1)%10=j := by
        have hh := congrArg (fun W : List Nat => W.headD 0) hmap
        simpa only [phase4Tail,digits,List.cons_append,List.zipWith_cons_cons,
          List.headD_cons,hCr,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] using hh
      have hc17 : c≤17 := by simpa only [List.headD_cons] using hChead
      have hc9 : 9≤c := by simpa only [List.headD_cons] using hClow
      change j≤8
      omega

/-- The complete early t7/F-head14 peel is incompatible with the same
late aligned tail's two actual reverse-zero ports. -/
theorem fourteen_seven_tail_impossible
    (C D E J K F W : List Nat) (k : Nat)
    (hpeel : FourteenPhaseFourTail C D E J K F k)
    (hF : bounded F) (hW : bounded W) (hF14 : F.headD 0=14)
    (hFr : exitCarry F.tail.reverse 0=0)
    (hWmap : W=N152CarrySeparation.NeutralRunInverse.aligned F 1 0++[8])
    (hWr : exitCarry W.tail.reverse 0=0) : False := by
  obtain ⟨J1,L,C3,D3,e,E3,hJ1,hJ1ne,hL,hLne,hC3,hC3ne,
    hD3,hD3ne,hE3,hE3ne,hJword,hKword,hCword,hDword,hEword,
    hk,he,hJ1r,hJ1f,hLmap,hC3map,hC3r,hD3r,hD3f,h4,h2,h6,hFtailne⟩ :=
    hpeel
  have hD3head : D3.headD 0≤12 := by
    have hb := phase2_two_eleven_head_upper E3 e hE3 he
    rw [h2] at hb
    cases D3 with
    | nil => simp
    | cons d T =>
      simpa only [List.cons_append,List.headD_cons] using hb
  obtain ⟨D4,C4,hD4,hC4,hD4ne,hC4ne,hD3nine,hC3nine,
    hC4map,hD4r,hD4f,hC4r⟩ :=
    aligned_short_reverse_one_peel D3 C3 hD3 hC3 hD3ne
      hD3head hD3r hD3f hC3r hC3map
  have h4zero : 0::phase4Tail C4 9 1=J1++[10] := by
    have hleft : phase4Tail C3 9 1=0::phase4Tail C4 9 1 := by
      rw [hC3nine,ffba_fourteen_phase4_tail_cons C4 9 9 1]
      simp only [hC4r,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
    exact hleft.symm.trans h4
  cases J1 with
  | nil => exact hJ1ne rfl
  | cons j J2 =>
    have hj : j=0 := by
      have hh := congrArg (fun W : List Nat => W.headD 0) h4zero
      simpa only [List.cons_append,List.headD_cons] using hh.symm
    subst j
    have h4rest : phase4Tail C4 9 1=J2++[10] := by
      have ht := congrArg List.tail h4zero
      simpa only [List.cons_append,List.tail_cons] using ht
    have hJ2 : bounded J2 := by
      intro x hx
      exact hJ1 x (List.mem_cons_of_mem 0 hx)
    have hJ2f : exitCarry J2 0=1 := by
      simpa only [exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hJ1f
    have hJ2ne : J2≠[] := by
      intro hnil
      simp only [hnil,exitCarry] at hJ2f
    have hc : exitCarry J2.reverse 1≤1 :=
      exit_bound J2.reverse 1 (by decide)
        (fun x hx => hJ2 x (List.mem_reverse.mp hx))
    have hcmod : exitCarry J2.reverse 1%10=exitCarry J2.reverse 1 :=
      Nat.mod_eq_of_lt (by omega)
    have hLword :
        L=exitCarry J2.reverse 1::
          N152CarrySeparation.NeutralRunInverse.aligned J2 0 1 := by
      simpa only [aligned_cons,Nat.zero_add,Nat.reduceMod,Nat.reduceDiv,
        Nat.zero_add,hcmod] using hLmap
    let c := exitCarry J2.reverse 1
    let Z := N152CarrySeparation.NeutralRunInverse.aligned J2 0 1
    change L=c::Z at hLword
    change c≤1 at hc
    have hZ : bounded Z := by
      intro x hx
      apply hL x
      rw [hLword]
      exact List.mem_cons_of_mem c hx
    have hZr : exitCarry Z.reverse 0≤1 :=
      exit_bound Z.reverse 0 (by decide)
        (fun x hx => hZ x (List.mem_reverse.mp hx))
    have hLr : exitCarry L.reverse 0=0 := by
      have hdiv : (c+exitCarry Z.reverse 0)/10=0 := by omega
      simpa only [hLword,List.reverse_cons,exit_append,exitCarry] using hdiv
    cases F with
    | nil => simp at hF14
    | cons f H =>
      have hf : f=14 := by simpa only [List.headD_cons] using hF14
      subst f
      have hH : bounded H := by
        intro x hx
        exact hF x (List.mem_cons_of_mem 14 hx)
      have hHne : H≠[] := by simpa only [List.tail_cons] using hFtailne
      have hHr : exitCarry H.reverse 0=0 := by
        simpa only [List.tail_cons] using hFr
      have h6H : phase6Residual L 17=H++[4] := by
        simpa only [List.tail_cons] using h6
      have hformula : (phase6Residual L 17).headD 0=(c+1)%10+7 := by
        have hcons : exitCarry (c::Z).reverse 0=0 := by
          simpa only [hLword] using hLr
        rw [hLword]
        simp only [phase6Residual,digits,List.cons_append,List.zipWith_cons_cons,
          List.headD_cons,hcons,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod]
      have hheadH : H.headD 0=8+c := by
        have hh := congrArg (fun A : List Nat => A.headD 0) h6H
        rw [hformula] at hh
        have hc1mod : (c+1)%10=c+1 := Nat.mod_eq_of_lt (by omega)
        rw [hc1mod] at hh
        cases H with
        | nil => exact False.elim (hHne rfl)
        | cons a T =>
          simp only [List.cons_append,List.headD_cons] at hh ⊢
          omega
      let G := N152CarrySeparation.NeutralRunInverse.aligned H 1 0++[8]
      have hWword : W=9::G := by
        simpa only [aligned_cons,hHr,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
          List.cons_append,G] using hWmap
      have hG : bounded G := by
        intro x hx
        apply hW x
        rw [hWword]
        exact List.mem_cons_of_mem 9 hx
      have hGr : exitCarry G.reverse 0=0 := by
        simpa only [hWword,List.tail_cons] using hWr
      have hGhead : G.headD 0≤9 := reverse_zero_head_upper G hGr
      have hc1 : c=1 := by
        by_cases heq : c=1
        · exact heq
        · have hc0 : c=0 := by omega
          have hH8 : H.headD 0=8 := by omega
          exfalso
          cases H with
          | nil => exact hHne rfl
          | cons a T =>
            have ha : a=8 := by simpa only [List.headD_cons] using hH8
            subst a
            have hT : bounded T := by
              intro x hx
              exact hH x (List.mem_cons_of_mem 8 hx)
            have hTr : exitCarry T.reverse 0≤1 :=
              exit_bound T.reverse 0 (by decide)
                (fun x hx => hT x (List.mem_reverse.mp hx))
            have hsmall : 8+exitCarry T.reverse 0<10 := by omega
            have hGlarge : 17≤G.headD 0 := by
              dsimp only [G]
              simp only [aligned_cons,List.cons_append,List.headD_cons,
                Nat.reduceAdd,Nat.reduceMod]
              rw [Nat.mod_eq_of_lt hsmall]
              omega
            omega
      have hJ2r : exitCarry J2.reverse 1=1 := hc1
      have hJ2low : 9≤J2.headD 0 :=
        reverse_one_head_lower J2 hJ2 hJ2ne hJ2r
      have hC4head : C4.headD 0≤17 :=
        aligned_reverse_one_head_upper D4 C4 hD4 hD4ne hD4r hC4map
      have hJ2upper : J2.headD 0≤8 :=
        phase4_neutral_head_upper C4 J2 hC4 hC4ne hJ2ne hC4head hC4r h4rest
      omega

end OpeningThirteenTwelveFourteenSevenExclusion

/-- The early t7 peel and the late B12 producer use the same F7, identified
by cancelling the three physical Q7 heads. No early/late D or E is identified. -/
theorem returning_phase10_twelve_one_fourteen_seven_impossible
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (R : List Nat) (z : Nat) (hz : z=5 ∨ z=14)
    (hrow10 : Q 10=R++[z,14])
    (V B : List Nat) (htrace : PhaseTenTwelveOneTwoFourTrace Q V B)
    (F7 : List Nat) (hrow7 : Q 7=8::13::12::F7)
    (C0 D0 E0 J0 K0 : List Nat) (k0 : Nat)
    (hpeel : FourteenPhaseFourTail C0 D0 E0 J0 K0 F7 k0)
    (hF14 : F7.headD 0=14) : False := by
  obtain ⟨hold,h8,h9,hmap8,hmap9,h9f,h9r,r,s,A,T,D,
    hA,hAne,hR,hT,hTne,hTf,hTr,hTi,h11,h12,hstates,hD,hDne,hDid,hfront9,
    p,b,a,x,E,k,U,u,v,F,l,h9word,hE,hEne,h8word,hk,hfront8,hfull,hneutral,
    hU,hUne,h7word,hUr,hUf,h8fromU,h8f,
    hF,hFne,hUword,hl,hfirst,hsecond,hFf,hEfull,hl1,hjoint,hfour,hset,hFset,
    hlinked,hlate,hcorrelation,hBsecond,hfourteen⟩ :=
    returning_phase10_twelve_one_fourteen_late_reverse
      Q h R z hz hrow10 V B htrace
  have hFF7 : F=F7 := by
    have hh : 8::u::v::F=8::13::12::F7 := by
      simpa only [hUword] using h7word.symm.trans hrow7
    have ht := congrArg (fun W : List Nat => W.tail.tail.tail) hh
    simpa only [List.tail_cons] using ht
  subst F
  have hEfull1 :
      E=N152CarrySeparation.NeutralRunInverse.aligned F7 1 0++[8] := by
    simpa only [hl1] using hEfull
  have hboundary :
      exitCarry F7.tail.reverse 0=0 ∧ exitCarry E.tail.reverse 0=0 := by
    have hrows := hlinked
    simp only [ThirteenTwelveFourthHeads.SevenLinkedFronts] at hrows
    omega
  exact OpeningThirteenTwelveFourteenSevenExclusion.fourteen_seven_tail_impossible
    C0 D0 E0 J0 K0 F7 E k0 hpeel hF hE hF14
    hboundary.1 hEfull1 hboundary.2

#print axioms OpeningThirteenTwelveFourteenSevenExclusion.fourteen_seven_tail_impossible
#print axioms returning_phase10_twelve_one_fourteen_seven_impossible
end UniformCapLeftTailDynamics
