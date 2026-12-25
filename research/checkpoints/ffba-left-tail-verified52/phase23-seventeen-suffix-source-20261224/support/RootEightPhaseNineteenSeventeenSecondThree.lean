import P196.UniformCapLeftTailDynamics.RootEightPhaseNineteenSeventeenFourth

/-! The same explicit B fourth17 fixes the actual Q23 second coefficient.
All phase20/22 words and the phase25 reverse-tail premise remain explicit. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseTwentyPrefix PhaseFifteenNineteenHead PhaseFifteenTwelveOneSecond
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseNineteenSeventeenSecondThree

private theorem bounded_tail (A : List Nat) (hA : bounded A) :
    bounded A.tail := by
  cases A with
  | nil => exact hA
  | cons a T =>
    intro x hx
    exact hA x (List.mem_cons_of_mem a hx)

private theorem positive_small_reverse_zero
    (A : List Nat) (hA : bounded A)
    (hlo : 1≤A.headD 0) (hhi : A.headD 0≤2) :
    exitCarry A.reverse 1=0 := by
  cases A with
  | nil =>
    change 1≤(0:Nat) at hlo
    omega
  | cons a T =>
    have hT : bounded T := bounded_tail (a::T) hA
    have hc : exitCarry T.reverse 1≤1 :=
      exit_bound T.reverse 1 (by decide)
        (fun x hx => hT x (List.mem_reverse.mp hx))
    have ha : a≤2 := by simpa only [List.headD_cons] using hhi
    have hq : (a+exitCarry T.reverse 1)/10=0 :=
      Nat.div_eq_of_lt (by omega)
    simpa only [List.reverse_cons,exit_append,exitCarry] using hq

/-- The complete terminal16 supplies an actual fourth S cell. Its zero
reverse outlet would force a positive C third cell at most2, contradicting
the same C outlet required when its second coefficient is2. -/
theorem phase19_small_fourth_second_three
    (a : Nat) (N W S D C : List Nat)
    (ha3 : 3≤a) (ha6 : a≤6)
    (hN : bounded N) (hW : bounded W) (hS : bounded S)
    (hD : bounded D) (hC : bounded C)
    (hWform : W=N152CarrySeparation.NeutralRunInverse.aligned
      (13::3::4::a::N) 1 0)
    (hm20 : phase20Prefix W=S++[16])
    (hDform : D=N152CarrySeparation.NeutralRunInverse.aligned S 0 1)
    (hm22 : phase22Prefix D=10::C)
    (hsecond2 : C.tail.headD 0=2 → exitCarry C.tail.tail.reverse 1=1) :
    ∃ s R, S=7::14::15::s::R ∧ bounded R ∧ 9≤s ∧
      exitCarry (s::R).reverse 1=1 ∧ C.tail.headD 0=3 := by
  let e := exitCarry N.reverse 0
  have he : e≤1 := exit_bound N.reverse 0 (by decide)
    (fun x hx => hN x (List.mem_reverse.mp hx))
  have haq : a/10=0 := Nat.div_eq_of_lt (by omega)
  have ham : a%10=a := Nat.mod_eq_of_lt (by omega)
  have haeq : (a+e)/10=0 := Nat.div_eq_of_lt (by omega)
  have haem : (a+e)%10=a+e := Nat.mod_eq_of_lt (by omega)
  have har : exitCarry (a::N).reverse 0=0 := by
    simpa only [List.reverse_cons,exit_append,exitCarry,e] using haeq
  have h4r : exitCarry (4::a::N).reverse 0=0 := by
    rw [List.reverse_cons,exit_append]
    change (4+exitCarry (a::N).reverse 0)/10=0
    rw [har]
  have h3r : exitCarry (3::4::a::N).reverse 0=0 := by
    rw [List.reverse_cons,exit_append]
    change (3+exitCarry (4::a::N).reverse 0)/10=0
    rw [h4r]
  let w := 2*a+e
  let K := N152CarrySeparation.NeutralRunInverse.aligned N 0 0
  have hadd : a+(a+e)=w := by dsimp only [w]; omega
  have hWword : W=7::7::8::w::K := by
    rw [hWform,aligned_cons,aligned_cons,aligned_cons,aligned_cons]
    simp only [h3r,h4r,har,e,haq,ham,haem,hadd,K,
      Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
  have hw6 : 6≤w := by dsimp only [w]; omega
  have hw13 : w≤13 := by dsimp only [w]; omega
  have hK : bounded K := by
    intro x hx
    apply hW x
    rw [hWword]
    exact List.mem_cons_of_mem 7 (List.mem_cons_of_mem 7
      (List.mem_cons_of_mem 8 (List.mem_cons_of_mem w hx)))
  let r := exitCarry K.reverse 0
  have hr : r≤1 := exit_bound K.reverse 0 (by decide)
    (fun x hx => hK x (List.mem_reverse.mp hx))
  let q := (w+r)/10
  have hq : q≤1 := by dsimp only [q]; omega
  have hwr : exitCarry (w::K).reverse 0=q := by
    simp only [List.reverse_cons,exit_append,exitCarry,q,r]
  have h8qm : (8+q)%10=8+q := Nat.mod_eq_of_lt (by omega)
  have h8r : exitCarry (8::w::K).reverse 0=0 := by
    have hx : (8+q)/10=0 := Nat.div_eq_of_lt (by omega)
    simpa only [List.reverse_cons,exit_append,exitCarry,hwr] using hx
  have h78r : exitCarry (7::8::w::K).reverse 0=0 := by
    rw [List.reverse_cons,exit_append]
    change (7+exitCarry (8::w::K).reverse 0)/10=0
    rw [h8r]
  have h778r : exitCarry (7::7::8::w::K).reverse 0=0 := by
    rw [List.reverse_cons,exit_append]
    change (7+exitCarry (7::8::w::K).reverse 0)/10=0
    rw [h78r]
  have hhiW : (digits (7::7::8::w::K).reverse 0).reverse=
      7::7::(8+q)::(w+r)%10::(digits K.reverse 0).reverse := by
    rw [ffba_twelve_nine_nine_reverse_digits_cons,
      ffba_twelve_nine_nine_reverse_digits_cons,
      ffba_twelve_nine_nine_reverse_digits_cons,
      ffba_twelve_nine_nine_reverse_digits_cons]
    simp only [h78r,h8r,hwr,h8qm,r,Nat.reduceAdd,Nat.reduceMod]
  let s := w%10+8+q
  have hs9 : 9≤s := by
    by_cases hw : w<10
    · have hm : w%10=w := Nat.mod_eq_of_lt hw
      dsimp only [s]
      rw [hm]
      omega
    · have hm : w%10=w-10 := by omega
      have hq1 : q=1 := by dsimp only [q]; omega
      dsimp only [s]
      rw [hm,hq1]
      omega
  let L := List.zipWith (·+·)
    (digits K (w/10)++[8+exitCarry K (w/10)])
    ((w+r)%10::(digits K.reverse 0).reverse)
  have hfull20 : (7::14::15::s::L)=S++[16] := by
    rw [hWword] at hm20
    simpa only [phase20Prefix,h778r,hhiW,digits,exitCarry,
      List.cons_append,List.zipWith_cons_cons,Nat.add_zero,
      Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,s,L,Nat.add_assoc] using hm20
  have hSlen : 4≤S.length := by
    have hh := congrArg List.length hm20
    rw [hWword] at hh
    simp [phase20Prefix,digits_length] at hh
    omega
  cases S with
  | nil => simp only [List.length_nil] at hSlen; omega
  | cons s0 S1 =>
    cases S1 with
    | nil => simp only [List.length_cons,List.length_nil] at hSlen; omega
    | cons s1 S2 =>
      cases S2 with
      | nil => simp only [List.length_cons,List.length_nil] at hSlen; omega
      | cons s2 S3 =>
        cases S3 with
        | nil => simp only [List.length_cons,List.length_nil] at hSlen; omega
        | cons s3 R =>
          simp only [List.cons_append,List.cons.injEq] at hfull20
          have hs0 : s0=7 := hfull20.1.symm
          have hs1 : s1=14 := hfull20.2.1.symm
          have hs2 : s2=15 := hfull20.2.2.1.symm
          have hs3 : s3=s := hfull20.2.2.2.1.symm
          subst s0 s1 s2 s3
          have hR : bounded R := by
            intro x hx
            exact hS x (List.mem_cons_of_mem 7 (List.mem_cons_of_mem 14
              (List.mem_cons_of_mem 15 (List.mem_cons_of_mem s hx))))
          have hsR : bounded (s::R) :=
            bounded_tail (15::s::R)
              (bounded_tail (14::15::s::R)
                (bounded_tail (7::14::15::s::R) hS))
          let b := exitCarry R.reverse 1
          have hb : b≤1 := exit_bound R.reverse 1 (by decide)
            (fun x hx => hR x (List.mem_reverse.mp hx))
          let c := exitCarry (s::R).reverse 1
          have hc : c≤1 := exit_bound (s::R).reverse 1 (by decide)
            (fun x hx => hsR x (List.mem_reverse.mp hx))
          have hcr : c=(s+b)/10 := by
            simp only [c,b,List.reverse_cons,exit_append,exitCarry]
          have h15r : exitCarry (15::s::R).reverse 1=1 := by
            have hh : (15+c)/10=1 := by omega
            simpa only [List.reverse_cons,exit_append,exitCarry,c] using hh
          have h14r : exitCarry (14::15::s::R).reverse 1=1 := by
            rw [List.reverse_cons,exit_append]
            change (14+exitCarry (15::s::R).reverse 1)/10=1
            rw [h15r]
          let v := (s+1)%10+(s+b)%10
          let M := N152CarrySeparation.NeutralRunInverse.aligned R ((s+1)/10) 1
          have h15m : (15+c)%10=5+c := by omega
          have hDword : D=15::9::(11+c)::v::M := by
            rw [hDform,aligned_cons,aligned_cons,aligned_cons,aligned_cons]
            simp only [h14r,h15r,c,b,h15m,v,M,Nat.add_zero,
              Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] <;>
              simp only [← Nat.add_assoc,Nat.reduceAdd]
          have hM : bounded M := by
            intro x hx
            apply hD x
            rw [hDword]
            exact List.mem_cons_of_mem 15 (List.mem_cons_of_mem 9
              (List.mem_cons_of_mem (11+c) (List.mem_cons_of_mem v hx)))
          have hvM : bounded (v::M) := by
            intro x hx
            apply hD x
            rw [hDword]
            exact List.mem_cons_of_mem 15 (List.mem_cons_of_mem 9
              (List.mem_cons_of_mem (11+c) hx))
          let f := exitCarry (v::M).reverse 1
          have hf : f≤1 := exit_bound (v::M).reverse 1 (by decide)
            (fun x hx => hvM x (List.mem_reverse.mp hx))
          have h11r : exitCarry ((11+c)::v::M).reverse 1=1 := by
            have hh : (11+c+f)/10=1 := by omega
            simpa only [List.reverse_cons,exit_append,exitCarry,f] using hh
          have h9r : exitCarry (9::(11+c)::v::M).reverse 1=1 := by
            rw [List.reverse_cons,exit_append]
            change (9+exitCarry ((11+c)::v::M).reverse 1)/10=1
            rw [h11r]
          have hDr : exitCarry (15::9::(11+c)::v::M).reverse 1=1 := by
            rw [List.reverse_cons,exit_append]
            change (15+exitCarry (9::(11+c)::v::M).reverse 1)/10=1
            rw [h9r]
          have hhiD : (digits (15::9::(11+c)::v::M).reverse 1).reverse=
              6::0::(11+c+f)%10::(digits (v::M).reverse 1).reverse := by
            rw [ffba_twelve_nine_nine_reverse_digits_cons,
              ffba_twelve_nine_nine_reverse_digits_cons,
              ffba_twelve_nine_nine_reverse_digits_cons]
            simp only [h9r,h11r,f,Nat.reduceAdd,Nat.reduceMod]
          have h12m : (11+c+1)%10=2+c := by omega
          have h12q : (11+c+1)/10=1 := by omega
          have hsecond : C.tail.headD 0=2+c := by
            have hh := congrArg (fun X : List Nat => X.tail.tail.headD 0) hm22
            rw [hDword] at hh
            simpa only [phase22Prefix,hDr,hhiD,digits,exitCarry,
              List.cons_append,List.zipWith_cons_cons,List.tail_cons,List.headD_cons,
              h12m,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using hh.symm
          have hc1 : c=1 := by
            by_cases hc0 : c=0
            · have hs_eq9 : s=9 := by omega
              have hb0 : b=0 := by omega
              have hv9 : v=9 := by
                simp only [v,hs_eq9,hb0,Nat.reduceAdd,Nat.reduceMod]
              have hm : (11+c+f)%10=1+f := by omega
              have hthird : C.tail.tail.headD 0=1+f := by
                have hh := congrArg
                  (fun X : List Nat => X.tail.tail.tail.headD 0) hm22
                rw [hDword] at hh
                simp only [phase22Prefix,hDr,hhiD] at hh
                simpa only [digits,exitCarry,
                  List.cons_append,List.zipWith_cons_cons,List.tail_cons,List.headD_cons,
                  h12q,hv9,hm,Nat.zero_add,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
                    using hh.symm
              have hC2 : bounded C.tail.tail := bounded_tail C.tail (bounded_tail C hC)
              have hzero : exitCarry C.tail.tail.reverse 1=0 :=
                positive_small_reverse_zero C.tail.tail hC2 (by omega) (by omega)
              have hone := hsecond2 (by omega)
              omega
            · omega
          refine ⟨s,R,rfl,hR,hs9,?_,?_⟩
          · exact hc1
          · omega


/-- The actual phase25 outlet and every earlier trace refer to the SAME
Q and the SAME displayed B. The phase20 terminal16 remains in htrace. -/
theorem returning_nine_nine_seventeen_second_three
    (Q : Nat → List Nat) (V B J : List Nat)
    (htrace : PhaseFifteenNineteenHeadTrace Q V B)
    (hlater : PhaseFifteenTwelveOneSecondTrace Q B)
    (hBword : B=12::9::9::17::J)
    (h23 : PhaseTwentyThreeTwentySevenTrace Q (Q 23))
    (h25tail : exitCarry (Q 25).tail.reverse 0=1) :
    PhaseFifteenNineteenHeadTrace Q V B ∧
      PhaseFifteenTwelveOneSecondTrace Q B ∧
      PhaseTwentyThreeTwentySevenTrace Q (Q 23) ∧
      B=12::9::9::17::J ∧ (Q 23).tail.headD 0=3 ∧
      ∃ s R, Q 21=7::14::15::s::R ∧ bounded R ∧ 9≤s ∧
        exitCarry (s::R).reverse 1=1 := by
  have hB := htrace.2.1.1
  have hJ : bounded J := by
    intro x hx
    apply hB x
    rw [hBword]
    exact List.mem_cons_of_mem 12 (List.mem_cons_of_mem 9
      (List.mem_cons_of_mem 9 (List.mem_cons_of_mem 17 hx)))
  let j := exitCarry J.reverse 1
  have hj : j≤1 := exit_bound J.reverse 1 (by decide)
    (fun x hx => hJ x (List.mem_reverse.mp hx))
  have h17r : exitCarry (17::J).reverse 1=1 := by
    have hq : (17+j)/10=1 := by omega
    simpa only [List.reverse_cons,exit_append,exitCarry,j] using hq
  have h9r : exitCarry (9::17::J).reverse 1=1 := by
    rw [List.reverse_cons,exit_append]
    change (9+exitCarry (17::J).reverse 1)/10=1
    rw [h17r]
  have h99r : exitCarry (9::9::17::J).reverse 1=1 := by
    rw [List.reverse_cons,exit_append]
    change (9+exitCarry (9::17::J).reverse 1)/10=1
    rw [h9r]
  have h12 : B.headD 0=12 := by simpa only [hBword,List.headD_cons]
  have h9 : B.tail.headD 0=9 := by
    simp only [hBword,List.tail_cons,List.headD_cons]
  have h99 : B.tail.tail.headD 0=9 := by
    simp only [hBword,List.tail_cons,List.headD_cons]
  have hport : exitCarry B.tail.tail.tail.reverse 1=1 := by
    simpa only [hBword,List.tail_cons] using h17r
  have hBt : exitCarry B.tail.reverse 1=1 := by
    simpa only [hBword,List.tail_cons] using h99r
  have hports := ffba_nine_nine_row_ports _ _ _ _ _
    htrace.2.2.2.1 h12 hBt
  have hAhead := hports.1
  have hknown := PhaseFifteenTwelveNineNineLater.returning_twelve_nine_nine_later
    Q V B htrace hlater h12 h9 h99 hport
  have hsecond : (Q 19).tail.headD 0=3 := hknown.2.2.1
  have hthird : (Q 19).tail.tail.headD 0=4 :=
    (PhaseNineteenThirdFour.returning_nine_nine_third_four
      Q V B htrace hlater h12 h9 h99 hport).2.2.1
  have hfourth := (PhaseNineteenSeventeenFourth.returning_nine_nine_seventeen_fourth
    Q V B J htrace hBword).2
  have hsupport := (PhaseTwentyThreeNineNineSecond.returning_nine_nine_second_support
    Q V B htrace hlater h12 h9 h99 hport h23 h25tail).2.2.2
  have hsecond2 : (Q 23).tail.headD 0=2 →
      exitCarry (Q 23).tail.tail.reverse 1=1 := by
    intro hx
    exact (hsupport.2.1 hx).1
  have hC : bounded (Q 23) := h23.1
  rcases htrace.2.2.1 with ⟨h18,h20,_⟩
  rcases h18 with ⟨_,_,hA,_,_,hWform,_,_,_⟩
  rcases h20 with ⟨hW,he20,hS,hm20,hDform,_,_,hD,hm22,_,_⟩
  have hWbound : bounded (Q 20) := by rw [he20]; exact hW
  have hm20actual : phase20Prefix (Q 20)=Q 21++[16] := by
    rw [he20]
    exact hm20
  cases heA : Q 19 with
  | nil =>
    have hz : (0:Nat)=13 := by simpa only [heA,List.headD_nil] using hAhead
    omega
  | cons a0 A1 =>
    have ha0 : a0=13 := by simpa only [heA,List.headD_cons] using hAhead
    subst a0
    cases A1 with
    | nil =>
      have hz : (0:Nat)=3 := by
        simpa only [heA,List.tail_cons,List.headD_nil] using hsecond
      omega
    | cons a1 A2 =>
      have ha1 : a1=3 := by
        simpa only [heA,List.tail_cons,List.headD_cons] using hsecond
      subst a1
      cases A2 with
      | nil =>
        have hz : (0:Nat)=4 := by
          simpa only [heA,List.tail_cons,List.headD_nil] using hthird
        omega
      | cons a2 A3 =>
        have ha2 : a2=4 := by
          simpa only [heA,List.tail_cons,List.headD_cons] using hthird
        subst a2
        cases A3 with
        | nil =>
          have hz : 3≤(0:Nat) := by
            simpa only [heA,List.tail_cons,List.headD_nil] using hfourth.1
          omega
        | cons a N =>
          have ha3 : 3≤a := by
            simpa only [heA,List.tail_cons,List.headD_cons] using hfourth.1
          have ha6 : a≤6 := by
            simpa only [heA,List.tail_cons,List.headD_cons] using hfourth.2
          have hN : bounded N := by
            intro x hx
            apply hA x
            rw [heA]
            exact List.mem_cons_of_mem 13 (List.mem_cons_of_mem 3
              (List.mem_cons_of_mem 4 (List.mem_cons_of_mem a hx)))
          have hWactual :
              Q 20=N152CarrySeparation.NeutralRunInverse.aligned (13::3::4::a::N) 1 0 := by
            simpa only [heA] using hWform
          obtain ⟨s,R,hword,hR,hs,hcarry,hthree⟩ :=
            phase19_small_fourth_second_three a N (Q 20) (Q 21) (Q 22) (Q 23)
              ha3 ha6 hN hWbound hS hD hC hWactual hm20actual hDform hm22 hsecond2
          exact ⟨htrace,hlater,h23,hBword,hthree,s,R,hword,hR,hs,hcarry⟩

end PhaseNineteenSeventeenSecondThree
#print axioms PhaseNineteenSeventeenSecondThree.phase19_small_fourth_second_three
#print axioms PhaseNineteenSeventeenSecondThree.returning_nine_nine_seventeen_second_three
end UniformCapLeftTailDynamics
