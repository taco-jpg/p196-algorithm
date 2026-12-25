import P196.UniformCapLeftTailDynamics.RootEightPhaseFourFiveComplete
import P196.UniformCapLeftTailDynamics.RootEightPhaseFiveSevenHeadCoupling

/-! The actual phase7 head16 and reverse-tail inlet0 exit0 select
a complete phase5/6/7 prefix. The same phase4 residual excludes the
alternative phase5 tail head9. All terminal coefficients are retained. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFourSevenSixteenFront
open PhaseFourFiveComplete PhaseSixSevenComplete

private theorem reverse_cons_exit (x : Nat) (L : List Nat) (k : Nat) :
    exitCarry (x::L).reverse k=(x+exitCarry L.reverse k)/10 := by
  simp only [List.reverse_cons,exit_append,exitCarry]

private theorem reverse_zero_head_le_nine (L : List Nat)
    (h : exitCarry L.reverse 0=0) : L.headD 0≤9 := by
  cases L with
  | nil => decide
  | cons x L =>
    rw [reverse_cons_exit] at h
    change x≤9
    omega

private theorem phase4_residual_cons
    (G : List Nat) (m v : Nat)
    (hk : (m+v/10)/10=m/10) :
    phase4Residual (m::G) v=
      ((m+v/10)%10+(v+exitCarry (m::G).reverse 1)%10)::
        phase4Residual G m := by
  have hhi : (digits (m::G).reverse 1).reverse=
      (m+exitCarry G.reverse 1)%10::(digits G.reverse 1).reverse := by
    simp only [List.reverse_cons,digits_append,digits,List.reverse_append,
      List.reverse_nil,List.nil_append,List.singleton_append]
  simp only [phase4Residual,digits,exitCarry,List.cons_append,hhi,
    List.zipWith_cons_cons,hk]

private theorem phase6_residual_cons
    (G : List Nat) (m a : Nat)
    (hk : (m+a/10)/10=m/10) :
    phase6Residual (m::G) a=
      ((m+a/10)%10+(a+exitCarry (m::G).reverse 0)%10)::
        phase6Residual G m := by
  have hhi : (digits (m::G).reverse 0).reverse=
      (m+exitCarry G.reverse 0)%10::(digits G.reverse 0).reverse := by
    simp only [List.reverse_cons,digits_append,digits,List.reverse_append,
      List.reverse_nil,List.nil_append,List.singleton_append]
  simp only [phase6Residual,digits,exitCarry,List.cons_append,hhi,
    List.zipWith_cons_cons,hk]

private theorem seven_sixteen_scalar
    (d c q : Nat) (hc : c≤1) (hq : q≤1) (hdc : d+c≤9)
    (hs : (2*d+c)%10+(7+(2*d+c+q)/10)%10=16) :
    (d=4 ∧ c=1 ∧ q=0) ∨ (d=9 ∧ c=0) := by
  have ht : 2*d+c≤18 := by omega
  have hh : (2*d+c+q)/10≤1 := by omega
  have hmod : (7+(2*d+c+q)/10)%10=7+(2*d+c+q)/10 := by
    apply Nat.mod_eq_of_lt
    omega
  rw [hmod] at hs
  by_cases hlt : 2*d+c<10
  · have he := Nat.mod_eq_of_lt hlt
    rw [he] at hs
    have hq0 : (2*d+c+q)/10=0 := by omega
    have ht9 : 2*d+c=9 := by omega
    have hc1 : c=1 := by omega
    exact Or.inl ⟨by omega,hc1,by omega⟩
  · have he : (2*d+c)%10+10=2*d+c := by omega
    have ht18 : 2*d+c=18 := by omega
    exact Or.inr ⟨by omega,by omega⟩

private theorem phase4_nine_second_lower
    (C R : List Nat) (v t : Nat) (hC : bounded C)
    (hv : v=2 ∨ v=11)
    (hmap : phase4Residual C v=(9::t::R)++[10]) : 6≤t := by
  cases C with
  | nil =>
    have he := congrArg List.length hmap
    simp only [phase4Residual,digits,exitCarry,List.reverse_nil,
      List.nil_append,List.zipWith_cons_cons,List.zipWith_nil_left,
      List.length_cons,List.length_nil,List.length_append] at he
    omega
  | cons m F =>
    have hm : m≤18 := hC m List.mem_cons_self
    have hF : bounded F := by
      intro x hx
      exact hC x (List.mem_cons_of_mem m hx)
    let e := exitCarry F.reverse 1
    have he : e≤1 := exit_bound F.reverse 1 (by decide)
      (fun x hx => hF x (List.mem_reverse.mp hx))
    have hq : (m+e)/10≤1 := by omega
    have hhead : (m+v/10)%10+(v+(m+e)/10)%10=9 := by
      have hh := congrArg (fun L : List Nat => L.headD 0) hmap
      simpa only [phase4Residual,digits,List.cons_append,
        List.zipWith_cons_cons,List.headD_cons,reverse_cons_exit,e] using hh
    have hm7 : m=7 ∨ m=16 := by
      rcases hv with hv2|hv11
      · rw [hv2] at hhead
        have hp : (2+(m+e)/10)%10=2+(m+e)/10 := by
          apply Nat.mod_eq_of_lt
          omega
        simp only [Nat.reduceDiv,Nat.add_zero,hp] at hhead
        exact ffba_phase4_digit_preimage m e 7 hm he (by decide)
          (Or.inl (by omega))
      · rw [hv11] at hhead
        have hp : (11+(m+e)/10)%10=1+(m+e)/10 := by omega
        simp only [Nat.reduceDiv,hp] at hhead
        exact ffba_phase4_digit_preimage m e 7 hm he (by decide)
          (Or.inr (by omega))
    have hk : (m+v/10)/10=m/10 := by
      rcases hm7 with hm7|hm16 <;> rcases hv with hv2|hv11 <;>
        subst m <;> subst v <;> decide
    have htail : phase4Residual F m=(t::R)++[10] := by
      have hh := congrArg (fun L : List Nat => L.tail) hmap
      simpa only [phase4_residual_cons F m v hk,List.cons_append,
        List.tail_cons] using hh
    cases F with
    | nil =>
      have hh := congrArg List.length htail
      simp only [phase4Residual,digits,exitCarry,List.reverse_nil,
        List.nil_append,List.zipWith_cons_cons,List.zipWith_nil_left,
        List.length_cons,List.length_nil,List.length_append] at hh
      omega
    | cons f G =>
      have hf : exitCarry (f::G).reverse 1≤1 :=
        exit_bound (f::G).reverse 1 (by decide)
          (fun x hx => hF x (List.mem_reverse.mp hx))
      have hp : 6≤(m+exitCarry (f::G).reverse 1)%10 := by
        rcases hm7 with rfl|rfl <;> omega
      have hh := congrArg (fun L : List Nat => L.headD 0) htail
      have ht :
          (f+m/10)%10+(m+exitCarry (f::G).reverse 1)%10=t := by
        simpa only [phase4Residual,digits,List.cons_append,
          List.zipWith_cons_cons,List.headD_cons] using hh
      omega

/-- The same complete phase4/5/6 words force the next phase7 coefficient9.
The true reverse inlet0 exit of U.tail is an explicit hypothesis. -/
theorem phase7_sixteen_reverse_zero_front
    (U A B C : List Nat) (v : Nat)
    (hU : bounded U) (hA : bounded A) (hAne : A≠[])
    (hB : bounded B) (hC : bounded C)
    (hBf : exitCarry B 0=1) (hBr : exitCarry B.reverse 1=0)
    (hrest : A=N152CarrySeparation.NeutralRunInverse.aligned B 0 1)
    (hfull : phase6Residual A 7=U++[4])
    (hhead : U.headD 0=16) (hUf : exitCarry U 0=0)
    (hUr : exitCarry U.tail.reverse 0=0)
    (hv : v=2 ∨ v=11) (hmap4 : phase4Residual C v=B++[10]) :
    U.tail.headD 0=9 ∧
      ∃ R X, bounded R ∧ bounded X ∧
        B=4::10::R ∧
        A=9::0::N152CarrySeparation.NeutralRunInverse.aligned R 1 1 ∧
        U=16::9::X ∧
        exitCarry R.reverse 1=0 ∧ exitCarry R 1=1 ∧
        exitCarry X.reverse 0=0 ∧ exitCarry X 1=0 ∧
        phase6Residual
          (N152CarrySeparation.NeutralRunInverse.aligned R 1 1) 0=X++[4] := by
  cases U with
  | nil =>
    change (0 : Nat)=16 at hhead
    omega
  | cons u W =>
    change u=16 at hhead
    subst u
    change exitCarry W.reverse 0=0 at hUr
    change exitCarry W 1=0 at hUf
    cases B with
    | nil =>
      change (0 : Nat)=1 at hBf
      omega
    | cons d D =>
      have hD : bounded D := by
        intro x hx
        exact hB x (List.mem_cons_of_mem d hx)
      let c := exitCarry D.reverse 1
      have hc : c≤1 := exit_bound D.reverse 1 (by decide)
        (fun x hx => hD x (List.mem_reverse.mp hx))
      have hdc : d+c≤9 := by
        have hh : (d+c)/10=0 := by
          simpa only [reverse_cons_exit,c] using hBr
        omega
      have hdm : d%10=d := Nat.mod_eq_of_lt (by omega)
      have hdcm : (d+c)%10=d+c := Nat.mod_eq_of_lt (by omega)
      have hdd : d/10=0 := by omega
      have hsum : d+(d+c)=2*d+c := by omega
      let E := N152CarrySeparation.NeutralRunInverse.aligned D 0 1
      have hAword : A=(2*d+c)::E := by
        rw [hrest,aligned_cons]
        change (d%10+(d+c)%10)::
          N152CarrySeparation.NeutralRunInverse.aligned D (d/10) 1=
          (2*d+c)::E
        rw [hdm,hdcm,hdd,hsum]
      have hE : bounded E := by
        intro x hx
        apply hA x
        rw [hAword]
        exact List.mem_cons_of_mem _ hx
      let q := exitCarry E.reverse 0
      have hq : q≤1 := exit_bound E.reverse 0 (by decide)
        (fun x hx => hE x (List.mem_reverse.mp hx))
      have hDf : exitCarry D 0=1 := by
        simpa only [exitCarry,Nat.add_zero,hdd] using hBf
      have hscalar :
          (2*d+c)%10+(7+(2*d+c+q)/10)%10=16 := by
        have hh := congrArg (fun L : List Nat => L.headD 0) hfull
        simpa only [hAword,phase6Residual,Nat.reduceDiv,digits,
          Nat.add_zero,List.cons_append,List.zipWith_cons_cons,
          List.headD_cons,reverse_cons_exit,q] using hh
      rcases seven_sixteen_scalar d c q hc hq hdc hscalar with
        ⟨hd4,hc1,hq0⟩|⟨hd9,hc0⟩
      · subst d
        have hA9 : A=9::E := by
          simpa only [hc1,Nat.reduceMul,Nat.reduceAdd] using hAword
        have hDr : exitCarry D.reverse 1=1 := by simpa only [c] using hc1
        have hEr : exitCarry E.reverse 0=0 := by simpa only [q] using hq0
        have hfull9 : phase6Residual E 9=W++[4] := by
          have hh := congrArg (fun L : List Nat => L.tail) hfull
          simpa only [hA9,phase6_residual_cons E 9 7 (by decide),
            List.cons_append,List.tail_cons] using hh
        cases D with
        | nil =>
          change (0 : Nat)=1 at hDf
          omega
        | cons t R =>
          have ht : t≤18 := hD t List.mem_cons_self
          have hR : bounded R := by
            intro x hx
            exact hD x (List.mem_cons_of_mem t hx)
          let r := exitCarry R.reverse 1
          have hr : r≤1 := exit_bound R.reverse 1 (by decide)
            (fun x hx => hR x (List.mem_reverse.mp hx))
          have htr : (t+r)/10=1 := by
            simpa only [reverse_cons_exit,r] using hDr
          let m := t%10+(t+r)%10
          let P := N152CarrySeparation.NeutralRunInverse.aligned R (t/10) 1
          have hEword : E=m::P := by
            simpa only [E,aligned_cons,Nat.add_zero,m,P,r]
          have hm : m≤9 := by
            have hh := reverse_zero_head_le_nine E hEr
            simpa only [hEword,List.headD_cons] using hh
          have hrawhead : (phase6Residual E 9).headD 0=m%10+9 := by
            unfold phase6Residual
            rw [hEr,hEword] <;>
              simp only [digits,Nat.reduceDiv,Nat.add_zero,List.cons_append,
                List.zipWith_cons_cons,List.headD_cons,Nat.reduceMod]
          have htargethead : (W++[4]).headD 0≤9 := by
            cases W with
            | nil => decide
            | cons w X =>
              have hh := reverse_zero_head_le_nine (w::X) hUr
              simpa only [List.cons_append,List.headD_cons] using hh
          have hm0 : m=0 := by
            have hh : m%10+9≤9 := by
              rw [← hrawhead,hfull9]
              exact htargethead
            have he := Nat.mod_eq_of_lt (by omega : m<10)
            omega
          have hcell :
              (t+0)%10+(t+r)%10=(10+0)%10+(10+0)%10 := by
            simpa only [m,Nat.add_zero,Nat.reduceMod] using hm0
          have hnotnine : (t+0)%10+(t+r)%10≠9 := by
            change m≠9
            omega
          obtain ⟨ht10,hr0⟩ := nonnine_cell_unique t 10 0 r 0
            ht (by decide) (by decide) hr (by decide)
            (by simpa only [Nat.reduceAdd,Nat.reduceDiv] using htr)
            hcell hnotnine
          subst t
          have hRr : exitCarry R.reverse 1=0 := by simpa only [r] using hr0
          have hRf : exitCarry R 1=1 := by
            simpa only [exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hDf
          have hE0 : E=0::N152CarrySeparation.NeutralRunInverse.aligned R 1 1 := by
            simpa only [m,P,hr0,Nat.reduceMod,Nat.reduceAdd,Nat.reduceDiv]
              using hEword
          have hWtop : (W++[4]).headD 0=9 := by
            simpa only [hfull9,hm0,Nat.reduceMod,Nat.zero_add] using hrawhead
          cases W with
          | nil =>
            change (4 : Nat)=9 at hWtop
            omega
          | cons w X =>
            change w=9 at hWtop
            subst w
            have hX : bounded X := by
              intro x hx
              exact hU x (List.mem_cons_of_mem 16 (List.mem_cons_of_mem 9 hx))
            have hXr : exitCarry X.reverse 0=0 := by
              have hh : (9+exitCarry X.reverse 0)/10=0 := by
                simpa only [reverse_cons_exit] using hUr
              omega
            have hXf : exitCarry X 1=0 := by
              simpa only [exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hUf
            have htail :
                phase6Residual
                  (N152CarrySeparation.NeutralRunInverse.aligned R 1 1) 0=
                    X++[4] := by
              have hh := congrArg (fun L : List Nat => L.tail) hfull9
              simpa only [hE0,phase6_residual_cons _ 0 9 (by decide),
                List.cons_append,List.tail_cons] using hh
            refine ⟨rfl,R,X,hR,hX,rfl,?_,rfl,hRr,hRf,hXr,hXf,htail⟩
            rw [hA9,hE0]
      · subst d
        have hA18 : A=18::E := by
          simpa only [hc0,Nat.reduceMul,Nat.reduceAdd] using hAword
        have hDr : exitCarry D.reverse 1=0 := by simpa only [c] using hc0
        have hfull18 : phase6Residual E 18=W++[4] := by
          have hh := congrArg (fun L : List Nat => L.tail) hfull
          simpa only [hA18,phase6_residual_cons E 18 7 (by decide),
            List.cons_append,List.tail_cons] using hh
        cases D with
        | nil =>
          change (0 : Nat)=1 at hDf
          omega
        | cons t R =>
          have ht : t≤18 := hD t List.mem_cons_self
          have hR : bounded R := by
            intro x hx
            exact hD x (List.mem_cons_of_mem t hx)
          have ht6 : 6≤t := phase4_nine_second_lower C R v t hC hv hmap4
          let r := exitCarry R.reverse 1
          have hr : r≤1 := exit_bound R.reverse 1 (by decide)
            (fun x hx => hR x (List.mem_reverse.mp hx))
          have htr : t+r≤9 := by
            have hh : (t+r)/10=0 := by
              simpa only [reverse_cons_exit,r] using hDr
            omega
          have htm : t%10=t := Nat.mod_eq_of_lt (by omega)
          have htrm : (t+r)%10=t+r := Nat.mod_eq_of_lt (by omega)
          have htd : t/10=0 := by omega
          have hsum : t+(t+r)=2*t+r := by omega
          let P := N152CarrySeparation.NeutralRunInverse.aligned R 0 1
          have hEword : E=(2*t+r)::P := by
            dsimp only [E]
            rw [aligned_cons]
            change (t%10+(t+r)%10)::
              N152CarrySeparation.NeutralRunInverse.aligned R (t/10) 1=
              (2*t+r)::P
            rw [htm,htrm,htd,hsum]
          have hP : bounded P := by
            intro x hx
            apply hE x
            rw [hEword]
            exact List.mem_cons_of_mem _ hx
          let e := exitCarry P.reverse 0
          have he : e≤1 := exit_bound P.reverse 0 (by decide)
            (fun x hx => hP x (List.mem_reverse.mp hx))
          have hEr : exitCarry E.reverse 0=1 := by
            rw [hEword,reverse_cons_exit]
            change (2*t+r+e)/10=1
            omega
          have hrawhead :
              (phase6Residual E 18).headD 0=(2*t+r+1)%10+9 := by
            unfold phase6Residual
            rw [hEr,hEword] <;>
              simp only [digits,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod,
                List.cons_append,List.zipWith_cons_cons,List.headD_cons]
          have hlow : 12≤(2*t+r+1)%10+9 := by omega
          have htargethead : (W++[4]).headD 0≤9 := by
            cases W with
            | nil => decide
            | cons w X =>
              have hh := reverse_zero_head_le_nine (w::X) hUr
              simpa only [List.cons_append,List.headD_cons] using hh
          have hh : 12≤(W++[4]).headD 0 := by
            rw [← hfull18,hrawhead]
            exact hlow
          omega

end PhaseFourSevenSixteenFront

/-- The whole-word consequence retains the original Q4 through Q8,
the same phase4 residual, and both genuine R/X scans. -/
theorem returning_phase4_seven_sixteen_front
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hs : (Q 7).tail.headD 0=16)
    (hr : exitCarry (Q 7).tail.tail.reverse 0=0) :
    ∃ R X v C, bounded R ∧ bounded X ∧ bounded C ∧ C≠[] ∧
      Q 4=v::C ∧ (v=2 ∨ v=11) ∧
      PhaseFourFiveComplete.phase4Prefix (Q 4)=Q 5++[10] ∧
      PhaseFourFiveComplete.phase4Residual C v=(4::10::R)++[10] ∧
      Q 5=3::4::10::R ∧
      Q 6=7::9::0::N152CarrySeparation.NeutralRunInverse.aligned R 1 1 ∧
      Q 6=N152CarrySeparation.NeutralRunInverse.aligned (Q 5) 1 1 ∧
      PhaseSixSevenComplete.phase6Prefix (Q 6)=Q 7++[4] ∧
      Q 7=8::16::9::X ∧
      Q 8=N152CarrySeparation.NeutralRunInverse.aligned (16::9::X) 0 0++[8] ∧
      exitCarry (Q 5) 1=1 ∧ exitCarry (Q 5).reverse 1=0 ∧
      exitCarry (Q 8) 1=0 ∧
      exitCarry R.reverse 1=0 ∧ exitCarry R 1=1 ∧
      exitCarry X.reverse 0=0 ∧ exitCarry X 1=0 ∧
      PhaseSixSevenComplete.phase6Residual
        (N152CarrySeparation.NeutralRunInverse.aligned R 1 1) 0=X++[4] := by
  obtain ⟨U,a,A,b,B,v,C,hU,hUne,h7,hUr,hUf,h8,h8f,
      hA,hAne,h6word,hfront,hmap6,hfull6,h6f,h6r,
      hmap5,h5f,h5r,hB,hBne,h5word,hfront5,hBf,hrest,
      hC,hCne,h4word,hfront4,hmap4,hfull4,h4f,h4r⟩ :=
    returning_phase4_five_six_seven_complete_cut Q h
  have hhead : U.headD 0=16 := by
    simpa only [h7,List.tail_cons] using hs
  have htailzero : exitCarry U.tail.reverse 0=0 := by
    simpa only [h7,List.tail_cons] using hr
  obtain ⟨ha7,hb3,hBr⟩ :=
    PhaseFiveSevenHeadCoupling.phase7_head_sixteen_forces_phase6_seven
      U A B a b hA hAne hB hfront5 hrest hfull6 hhead
  subst a
  subst b
  have hv : v=2 ∨ v=11 := by
    rcases hfront4 with hh|hh
    · exact hh.2
    · omega
  obtain ⟨hsecond,R,X,hR,hX,hBword,hAword,hUword,hRr,hRf,hXr,hXf,hres⟩ :=
    PhaseFourSevenSixteenFront.phase7_sixteen_reverse_zero_front
      U A B C v hU hA hAne hB hC hBf hBr hrest hfull6
        hhead hUf htailzero hv hfull4
  refine ⟨R,X,v,C,hR,hX,hC,hCne,h4word,hv,hmap4,?_,?_,?_,
    hmap5,hmap6,?_,?_,h5f,h5r,h8f,hRr,hRf,hXr,hXf,hres⟩
  · simpa only [hBword] using hfull4
  · simpa only [hBword] using h5word
  · simpa only [hAword] using h6word
  · simpa only [hUword] using h7
  · simpa only [hUword] using h8

/-- Compact same-Q projection for the phase7 predecessor classifiers. -/
theorem returning_phase7_sixteen_reverse_zero_second
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hs : (Q 7).tail.headD 0=16)
    (hr : exitCarry (Q 7).tail.tail.reverse 0=0) :
    (Q 7).tail.tail.headD 0=9 := by
  obtain ⟨R,X,v,C,hR,hX,hC,hCne,h4,hv,hmap4,hres4,h5,h6,
      hmap5,hmap6,h7,h8,h5f,h5r,h8f,hRr,hRf,hXr,hXf,hres⟩ :=
    returning_phase4_seven_sixteen_front Q h hs hr
  simp only [h7,List.tail_cons,List.headD_cons]

#print axioms PhaseFourSevenSixteenFront.phase7_sixteen_reverse_zero_front
#print axioms returning_phase4_seven_sixteen_front
#print axioms returning_phase7_sixteen_reverse_zero_second
end UniformCapLeftTailDynamics
