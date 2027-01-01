import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFifteenTwelveNineNineLater

/-! The same nine-nine source cannot take the phase19 third-five arm.
The complete phase20 and phase22 words retain terminal16 and consumed10. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseTwentyPrefix PhaseFifteenNineteenHead PhaseFifteenTwelveOneSecond
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseNineteenThirdFour

private theorem third_scalar
    (a e r b d w s v : Nat)
    (ha : a=4 ∨ a=5) (he : e≤1) (hr : r≤1) (hb : b≤1) (hd : d≤1)
    (hw : w=2*a+e) (hs : s=w%10+7+(w+r)/10)
    (hv : v=(s+1)%10+(s+b)%10)
    (hsc : (s+b)/10=1) (hvc : (v+d)/10=1) :
    a=4 ∧ (s=15 ∨ s=16 ∨ s=17) ∧ 11≤v ∧ v≤16 := by
  have hec : e=0 ∨ e=1 := by omega
  have hrc : r=0 ∨ r=1 := by omega
  have hbc : b=0 ∨ b=1 := by omega
  have hdc : d=0 ∨ d=1 := by omega
  subst w s v
  rcases ha with rfl|rfl <;>
  rcases hec with rfl|rfl <;>
  rcases hrc with rfl|rfl <;>
  rcases hbc with rfl|rfl <;>
  rcases hdc with rfl|rfl <;> simp_all

/-- All carries are computed on the displayed complete words. -/
theorem phase19_four_five_third
    (a : Nat) (H W S D C : List Nat)
    (ha : a=4 ∨ a=5)
    (hH : bounded H) (hW : bounded W) (hS : bounded S) (hD : bounded D)
    (hWform : W=N152CarrySeparation.NeutralRunInverse.aligned (13::3::a::H) 1 0)
    (hm20 : phase20Prefix W=S++[16])
    (hDform : D=N152CarrySeparation.NeutralRunInverse.aligned S 0 1)
    (hm22 : phase22Prefix D=10::C)
    (hScarry : exitCarry S.tail.tail.reverse 1=1)
    (hChead : C.headD 0=6) :
    a=4 ∧
      (S.tail.tail.headD 0=15 ∨ S.tail.tail.headD 0=16 ∨ S.tail.tail.headD 0=17) ∧
      11≤D.tail.tail.headD 0 ∧ D.tail.tail.headD 0≤16 ∧
      2≤C.tail.headD 0 ∧ C.tail.headD 0≤7 := by
  have ha4 : 4≤a := by omega
  have ha5 : a≤5 := by omega
  let e := exitCarry H.reverse 0
  have he : e≤1 := exit_bound H.reverse 0 (by decide)
    (fun x hx => hH x (List.mem_reverse.mp hx))
  have haq : a/10=0 := Nat.div_eq_of_lt (by omega)
  have ham : a%10=a := Nat.mod_eq_of_lt (by omega)
  have haeq : (a+e)/10=0 := Nat.div_eq_of_lt (by omega)
  have haem : (a+e)%10=a+e := Nat.mod_eq_of_lt (by omega)
  have hAr : exitCarry (a::H).reverse 0=0 := by
    simpa only [List.reverse_cons,exit_append,exitCarry,e] using haeq
  have h3r : exitCarry (3::a::H).reverse 0=0 := by
    rw [List.reverse_cons,exit_append]
    change (3+exitCarry (a::H).reverse 0)/10=0
    rw [hAr]
  let w := 2*a+e
  let K := N152CarrySeparation.NeutralRunInverse.aligned H 0 0
  have hWword : W=7::7::w::K := by
    have hadd : a+(a+e)=2*a+e := by omega
    rw [hWform,aligned_cons,aligned_cons,aligned_cons]
    simp only [h3r,hAr,haq,ham,e,haem,hadd,K,w,Nat.add_zero,
      Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
  have hw8 : 8≤w := by dsimp only [w]; omega
  have hw11 : w≤11 := by dsimp only [w]; omega
  have hK : bounded K := by
    intro x hx
    apply hW x
    rw [hWword]
    exact List.mem_cons_of_mem 7
      (List.mem_cons_of_mem 7 (List.mem_cons_of_mem w hx))
  let r := exitCarry K.reverse 0
  have hr : r≤1 := exit_bound K.reverse 0 (by decide)
    (fun x hx => hK x (List.mem_reverse.mp hx))
  let q := (w+r)/10
  have hq : q≤1 := by dsimp only [q]; omega
  have hwr : exitCarry (w::K).reverse 0=q := by
    simp only [List.reverse_cons,exit_append,exitCarry,q,r]
  have h7qr : (7+q)/10=0 := Nat.div_eq_of_lt (by omega)
  have h7qm : (7+q)%10=7+q := Nat.mod_eq_of_lt (by omega)
  have h7r : exitCarry (7::w::K).reverse 0=0 := by
    simpa only [List.reverse_cons,exit_append,exitCarry,hwr] using h7qr
  have h77r : exitCarry (7::7::w::K).reverse 0=0 := by
    rw [List.reverse_cons,exit_append]
    change (7+exitCarry (7::w::K).reverse 0)/10=0
    rw [h7r]
  have hhiW : (digits (7::7::w::K).reverse 0).reverse=
      7::(7+q)::(w+r)%10::(digits K.reverse 0).reverse := by
    rw [ffba_twelve_nine_nine_reverse_digits_cons,
      ffba_twelve_nine_nine_reverse_digits_cons,
      ffba_twelve_nine_nine_reverse_digits_cons]
    simp only [h7r,hwr,h7qm,r,Nat.reduceAdd,Nat.reduceMod]
  let s := w%10+7+q
  let L := List.zipWith (·+·)
    (digits K (w/10)++[8+exitCarry K (w/10)])
    ((w+r)%10::(digits K.reverse 0).reverse)
  have hfull20 : (7::14::s::L)=S++[16] := by
    rw [hWword] at hm20
    simpa only [phase20Prefix,h77r,hhiW,digits,exitCarry,List.cons_append,
      List.zipWith_cons_cons,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,
      Nat.reduceDiv,s,L,Nat.add_assoc] using hm20
  have hSlen : 3≤S.length := by
    have hl := congrArg List.length hm20
    rw [hWword] at hl
    simp [phase20Prefix,digits_length] at hl
    omega
  cases S with
  | nil => simp only [List.length_nil] at hSlen; omega
  | cons s0 S1 =>
    cases S1 with
    | nil => simp only [List.length_cons,List.length_nil] at hSlen; omega
    | cons s1 S2 =>
      cases S2 with
      | nil => simp only [List.length_cons,List.length_nil] at hSlen; omega
      | cons s2 T =>
        simp only [List.cons_append,List.cons.injEq] at hfull20
        have hs0 : s0=7 := hfull20.1.symm
        have hs1 : s1=14 := hfull20.2.1.symm
        have hs2 : s2=s := hfull20.2.2.1.symm
        subst s0 s1 s2
        have hT : bounded T := by
          intro x hx
          exact hS x (List.mem_cons_of_mem 7
            (List.mem_cons_of_mem 14 (List.mem_cons_of_mem s hx)))
        let b := exitCarry T.reverse 1
        have hb : b≤1 := exit_bound T.reverse 1 (by decide)
          (fun x hx => hT x (List.mem_reverse.mp hx))
        have hsc : (s+b)/10=1 := by
          simpa only [List.tail_cons,List.reverse_cons,exit_append,exitCarry,b]
            using hScarry
        have hsr : exitCarry (s::T).reverse 1=1 := hScarry
        have h14r : exitCarry (14::s::T).reverse 1=1 := by
          rw [List.reverse_cons,exit_append]
          change (14+exitCarry (s::T).reverse 1)/10=1
          rw [hsr]
        let v := (s+1)%10+(s+b)%10
        let M := N152CarrySeparation.NeutralRunInverse.aligned T ((s+1)/10) 1
        have hDword : D=15::9::v::M := by
          rw [hDform,aligned_cons,aligned_cons,aligned_cons]
          simp only [h14r,hsr,b,v,M,Nat.add_zero,
            Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
        have hv18 : v≤18 := hD v (by rw [hDword]; simp)
        have hM : bounded M := by
          intro x hx
          exact hD x (by rw [hDword]; simp [hx])
        let d := exitCarry M.reverse 1
        have hd : d≤1 := exit_bound M.reverse 1 (by decide)
          (fun x hx => hM x (List.mem_reverse.mp hx))
        let p := (v+d)/10
        have hp : p≤1 := by dsimp only [p]; omega
        have hvr : exitCarry (v::M).reverse 1=p := by
          simp only [List.reverse_cons,exit_append,exitCarry,p,d]
        have h9r : exitCarry (9::v::M).reverse 1=(9+p)/10 := by
          rw [List.reverse_cons,exit_append]
          change (9+exitCarry (v::M).reverse 1)/10=(9+p)/10
          rw [hvr]
        have h9p : (9+p)/10≤1 := by omega
        have h15mod : (15+(9+p)/10)%10=5+(9+p)/10 := by omega
        have hhiD := ffba_twelve_nine_nine_reverse_digits_cons 15 (9::v::M) 1
        have hhead : 5+(9+p)/10=6 := by
          have hh := congrArg (fun X : List Nat => X.tail.headD 0) hm22
          rw [hDword] at hh
          have ht : (15+exitCarry (9::v::M).reverse 1)%10=C.headD 0 := by
            simpa only [phase22Prefix,hhiD,digits,List.cons_append,
              List.zipWith_cons_cons,List.tail_cons,List.headD_cons,Nat.add_zero,
              Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,Nat.zero_add] using hh
          rw [h9r,h15mod,hChead] at ht
          exact ht
        have hp1 : p=1 := by omega
        have hresult := third_scalar a e r b d w s v ha he hr hb hd
          rfl rfl rfl hsc hp1
        obtain ⟨haeq,hsvals,hvlo,hvhi⟩ := hresult
        have h9mod : (9+p)%10=0 := by rw [hp1]
        have hhiD2 : (digits (15::9::v::M).reverse 1).reverse=
            (15+exitCarry (9::v::M).reverse 1)%10::
              (9+p)%10::(digits (v::M).reverse 1).reverse := by
          rw [ffba_twelve_nine_nine_reverse_digits_cons,
            ffba_twelve_nine_nine_reverse_digits_cons]
          rw [hvr]
        have hsecond : (v+1)%10=C.tail.headD 0 := by
          have hh := congrArg (fun X : List Nat => X.tail.tail.headD 0) hm22
          rw [hDword] at hh
          simpa only [phase22Prefix,hhiD2,h9mod,digits,List.cons_append,
            List.zipWith_cons_cons,List.tail_cons,List.headD_cons,Nat.add_zero,
            Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using hh
        have hvm : (v+1)%10=v-9 := by omega
        rw [hvm] at hsecond
        refine ⟨haeq,?_,?_,?_,?_,?_⟩
        · simpa only [List.tail_cons,List.headD_cons] using hsvals
        · simpa only [hDword,List.tail_cons,List.headD_cons] using hvlo
        · simpa only [hDword,List.tail_cons,List.headD_cons] using hvhi
        · omega
        · omega


macro "ffba_nine_nine_row_ports" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFifteenTwelveOneSecondPhysical
    `UniformCapLeftTailDynamics.twelve_one_row_ports))

/-- Apply the new third-cell restriction to the original Q and original B. -/
theorem returning_nine_nine_third_four
    (Q : Nat → List Nat) (V B : List Nat)
    (htrace : PhaseFifteenNineteenHeadTrace Q V B)
    (hlater : PhaseFifteenTwelveOneSecondTrace Q B)
    (h12 : B.headD 0=12) (h9 : B.tail.headD 0=9)
    (h99 : B.tail.tail.headD 0=9)
    (hport : exitCarry B.tail.tail.tail.reverse 1=1) :
    PhaseFifteenNineteenHeadTrace Q V B ∧
      PhaseFifteenTwelveOneSecondTrace Q B ∧
      (Q 19).tail.tail.headD 0=4 ∧
      ((Q 21).tail.tail.headD 0=15 ∨
       (Q 21).tail.tail.headD 0=16 ∨ (Q 21).tail.tail.headD 0=17) ∧
      11≤(Q 22).tail.tail.headD 0 ∧ (Q 22).tail.tail.headD 0≤16 ∧
      2≤(Q 23).tail.headD 0 ∧ (Q 23).tail.headD 0≤7 := by
  have hknown := PhaseFifteenTwelveNineNineLater.returning_twelve_nine_nine_later
    Q V B htrace hlater h12 h9 h99 hport
  obtain ⟨_,_,hsecond,hthird,_,_,_,hScarry,_,hChead⟩ := hknown
  have hB2 : exitCarry B.tail.tail.reverse 1=1 := by
    have hs := hlater.2.2.2.1
    rw [h9] at hs
    simp [TwelveOneSourceSecondState] at hs
    exact hs.1
  have hBt : exitCarry B.tail.reverse 1=1 := by
    cases he : B.tail with
    | nil =>
      have hh : (0:Nat)=9 := by simpa only [he,List.headD_nil] using h9
      omega
    | cons x J =>
      have hx : x=9 := by simpa only [he,List.headD_cons] using h9
      have hJ : exitCarry J.reverse 1=1 := by
        simpa only [he,List.tail_cons] using hB2
      simp only [he,List.reverse_cons,exit_append,exitCarry,hx,hJ,
        Nat.reduceAdd,Nat.reduceDiv]
  have hports := ffba_nine_nine_row_ports _ _ _ _ _
    htrace.2.2.2.1 h12 hBt
  have hAhead := hports.1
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
        have hz : (0:Nat)=4 ∨ (0:Nat)=5 := by
          simpa only [heA,List.tail_cons,List.headD_nil] using hthird
        omega
      | cons a H =>
        have ha : a=4 ∨ a=5 := by
          simpa only [heA,List.tail_cons,List.headD_cons] using hthird
        have hH : bounded H := by
          intro x hx
          apply hA x
          rw [heA]
          exact List.mem_cons_of_mem 13
            (List.mem_cons_of_mem 3 (List.mem_cons_of_mem a hx))
        have hWactual :
            Q 20=N152CarrySeparation.NeutralRunInverse.aligned (13::3::a::H) 1 0 := by
          simpa only [heA] using hWform
        have hnew := phase19_four_five_third a H (Q 20) (Q 21) (Q 22) (Q 23)
          ha hH hWbound hS hD hWactual hm20actual hDform hm22 hScarry hChead
        refine ⟨htrace,hlater,?_,hnew.2⟩
        simpa only [heA,List.tail_cons,List.headD_cons] using hnew.1


end PhaseNineteenThirdFour
#print axioms PhaseNineteenThirdFour.phase19_four_five_third
#print axioms PhaseNineteenThirdFour.returning_nine_nine_third_four
end UniformCapLeftTailDynamics

