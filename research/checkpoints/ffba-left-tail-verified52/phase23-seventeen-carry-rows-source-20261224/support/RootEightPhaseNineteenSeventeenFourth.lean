import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyThreeNineNineSecond

/-! Pull the SAME original fourth17 through complete phase16/18 words. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseSixteenPrefix PhaseEighteenPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseNineteenSeventeenFourth

private theorem fourth_append_four (A : List Nat) (a : Nat)
    (hlen : 4≤A.length)
    (hh : (A++[4]).tail.tail.tail.headD 0=a) :
    A.tail.tail.tail.headD 0=a := by
  cases A with
  | nil => simp only [List.length_nil] at hlen; omega
  | cons x X =>
    cases X with
    | nil => simp only [List.length_cons,List.length_nil] at hlen; omega
    | cons y Y =>
      cases Y with
      | nil => simp only [List.length_cons,List.length_nil] at hlen; omega
      | cons z Z =>
        cases Z with
        | nil => simp only [List.length_cons,List.length_nil] at hlen; omega
        | cons w W =>
          simpa only [List.cons_append,List.tail_cons,List.headD_cons] using hh

/-- The fourth target cell is3..6; all carries are actual suffix scans. -/
theorem zero_zero_high_phase19_fourth
    (k : Nat) (N E U A : List Nat)
    (hk15 : 15≤k) (hk16 : k≤16)
    (hN : bounded N) (hE : bounded E) (hU : bounded U)
    (hEform : E=phase16Prefix (6::0::0::k::N))
    (hUform : U=N152CarrySeparation.NeutralRunInverse.aligned E 1 1)
    (hmap18 : phase18Prefix U=A++[4]) :
    3≤A.tail.tail.tail.headD 0 ∧ A.tail.tail.tail.headD 0≤6 := by
  let d := exitCarry N.reverse 1
  have hd : d≤1 := exit_bound N.reverse 1 (by decide)
    (fun x hx => hN x (List.mem_reverse.mp hx))
  have hkq : k/10=1 := by omega
  have hkr : exitCarry (k::N).reverse 1=1 := by
    have hq : (k+d)/10=1 := by omega
    simpa only [List.reverse_cons,exit_append,exitCarry,d] using hq
  have h0r : exitCarry (0::k::N).reverse 1=0 := by
    rw [List.reverse_cons,exit_append]
    change (0+exitCarry (k::N).reverse 1)/10=0
    rw [hkr]
  have h00r : exitCarry (0::0::k::N).reverse 1=0 := by
    rw [List.reverse_cons,exit_append]
    change (0+exitCarry (0::k::N).reverse 1)/10=0
    rw [h0r]
  have hDr : exitCarry (6::0::0::k::N).reverse 1=0 := by
    rw [List.reverse_cons,exit_append]
    change (6+exitCarry (0::0::k::N).reverse 1)/10=0
    rw [h00r]
  have hhi : (digits (6::0::0::k::N).reverse 1).reverse=
      6::0::1::(k+d)%10::(digits N.reverse 1).reverse := by
    rw [ffba_twelve_nine_nine_reverse_digits_cons,
      ffba_twelve_nine_nine_reverse_digits_cons,
      ffba_twelve_nine_nine_reverse_digits_cons,
      ffba_twelve_nine_nine_reverse_digits_cons]
    simp only [h00r,h0r,hkr,d,Nat.reduceAdd,Nat.reduceMod]
  let e := k%10+1
  have he6 : 6≤e := by dsimp only [e]; omega
  have he7 : e≤7 := by dsimp only [e]; omega
  let G := List.zipWith (·+·)
    (digits N 1++[4+exitCarry N 1])
    ((k+d)%10::(digits N.reverse 1).reverse)
  have hEword : E=9::6::0::e::G := by
    rw [hEform]
    simp only [phase16Prefix,hDr,hhi,digits,exitCarry,hkq,
      List.cons_append,List.zipWith_cons_cons,Nat.add_zero,
      Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,e,G]
  have hG : bounded G := by
    intro x hx
    exact hE x (by rw [hEword]; simp [hx])
  have hGlen : G.length=N.length+1 := by
    simp [G,digits_length]
  let g := exitCarry G.reverse 1
  have hg : g≤1 := exit_bound G.reverse 1 (by decide)
    (fun x hx => hG x (List.mem_reverse.mp hx))
  have heq : e/10=0 := Nat.div_eq_of_lt (by omega)
  have hem : e%10=e := Nat.mod_eq_of_lt (by omega)
  have hegm : (e+g)%10=e+g := Nat.mod_eq_of_lt (by omega)
  have her : exitCarry (e::G).reverse 1=0 := by
    have hq : (e+g)/10=0 := Nat.div_eq_of_lt (by omega)
    simpa only [List.reverse_cons,exit_append,exitCarry,g] using hq
  have he0r : exitCarry (0::e::G).reverse 1=0 := by
    rw [List.reverse_cons,exit_append]
    change (0+exitCarry (e::G).reverse 1)/10=0
    rw [her]
  have he60r : exitCarry (6::0::e::G).reverse 1=0 := by
    rw [List.reverse_cons,exit_append]
    change (6+exitCarry (0::e::G).reverse 1)/10=0
    rw [he0r]
  let u := 2*e+g
  let H := N152CarrySeparation.NeutralRunInverse.aligned G 0 1
  have hu12 : 12≤u := by dsimp only [u]; omega
  have hu15 : u≤15 := by dsimp only [u]; omega
  have hUword : U=9::13::0::u::H := by
    have hadd : e+(e+g)=2*e+g := by omega
    rw [hUform,hEword,aligned_cons,aligned_cons,aligned_cons,aligned_cons]
    simp only [he60r,he0r,her,heq,hem,g,hegm,hadd,H,u,
      Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
  have hH : bounded H := by
    intro x hx
    exact hU x (by rw [hUword]; simp [hx])
  have hHlen : H.length=N.length+1 := by
    simpa only [H,N152CarrySeparation.NeutralRunInverse.aligned,
      List.length_zipWith,List.length_reverse,digits_length,Nat.min_self] using hGlen
  let r := exitCarry H.reverse 0
  have hr : r≤1 := exit_bound H.reverse 0 (by decide)
    (fun x hx => hH x (List.mem_reverse.mp hx))
  have hur : exitCarry (u::H).reverse 0=1 := by
    have hq : (u+r)/10=1 := by omega
    simpa only [List.reverse_cons,exit_append,exitCarry,r] using hq
  have hu0r : exitCarry (0::u::H).reverse 0=0 := by
    rw [List.reverse_cons,exit_append]
    change (0+exitCarry (u::H).reverse 0)/10=0
    rw [hur]
  have hu13r : exitCarry (13::0::u::H).reverse 0=1 := by
    rw [List.reverse_cons,exit_append]
    change (13+exitCarry (0::u::H).reverse 0)/10=1
    rw [hu0r]
  have hu9r : exitCarry (9::13::0::u::H).reverse 0=1 := by
    rw [List.reverse_cons,exit_append]
    change (9+exitCarry (13::0::u::H).reverse 0)/10=1
    rw [hu13r]
  have hhiU : (digits (9::13::0::u::H).reverse 0).reverse=
      0::3::1::(u+r)%10::(digits H.reverse 0).reverse := by
    rw [ffba_twelve_nine_nine_reverse_digits_cons,
      ffba_twelve_nine_nine_reverse_digits_cons,
      ffba_twelve_nine_nine_reverse_digits_cons,
      ffba_twelve_nine_nine_reverse_digits_cons]
    simp only [hu13r,hu0r,hur,r,Nat.zero_add,Nat.reduceAdd,Nat.reduceMod]
  have hfourth : (A++[4]).tail.tail.tail.headD 0=u%10+1 := by
    have hh := congrArg (fun X : List Nat => X.tail.tail.tail.headD 0) hmap18
    rw [hUword] at hh
    simpa only [phase18Prefix,hu9r,hhiU,digits,exitCarry,List.cons_append,
      List.zipWith_cons_cons,List.tail_cons,List.headD_cons,Nat.add_zero,
      Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using hh.symm
  have hAlen : 4≤A.length := by
    have hh := congrArg List.length hmap18
    rw [hUword] at hh
    simp [phase18Prefix,digits_length] at hh
    omega
  have hcell := fourth_append_four A (u%10+1) hAlen hfourth
  omega

/-- No new B witness is chosen: its displayed fourth17 is transported. -/
theorem returning_nine_nine_seventeen_fourth
    (Q : Nat → List Nat) (V B J : List Nat)
    (htrace : PhaseFifteenNineteenHeadTrace Q V B)
    (hBword : B=12::9::9::17::J) :
    PhaseFifteenNineteenHeadTrace Q V B ∧
      3≤(Q 19).tail.tail.tail.headD 0 ∧
      (Q 19).tail.tail.tail.headD 0≤6 := by
  have ht := htrace.2.1
  have ht19 := htrace.2.2.1.1
  rcases ht with ⟨hB,hBne,h15,hBf,hBr,hD,h16,h17,hE,h18,hEf,hEr,hElast,hEdrop,hBends⟩
  rcases ht19 with ⟨hU,h18same,hA,hAne,hmap18,h20,hAf,hAr,hAends⟩
  have hJ : bounded J := by
    intro x hx
    exact hB x (by rw [hBword]; simp [hx])
  let c := exitCarry J.reverse 1
  have hc : c≤1 := exit_bound J.reverse 1 (by decide)
    (fun x hx => hJ x (List.mem_reverse.mp hx))
  have h17r : exitCarry (17::J).reverse 1=1 := by
    have hq : (17+c)/10=1 := by omega
    simpa only [List.reverse_cons,exit_append,exitCarry,c] using hq
  have h9r : exitCarry (9::17::J).reverse 1=1 := by
    rw [List.reverse_cons,exit_append]
    change (9+exitCarry (17::J).reverse 1)/10=1
    rw [h17r]
  have h99r : exitCarry (9::9::17::J).reverse 1=1 := by
    rw [List.reverse_cons,exit_append]
    change (9+exitCarry (9::17::J).reverse 1)/10=1
    rw [h9r]
  let N := N152CarrySeparation.NeutralRunInverse.aligned J 1 1
  have h17m : (17+c)%10=7+c := by omega
  have hDword : N152CarrySeparation.NeutralRunInverse.aligned B 1 1=
      6::0::0::(15+c)::N := by
    rw [hBword,aligned_cons,aligned_cons,aligned_cons,aligned_cons]
    simp only [h99r,h9r,h17r,c,h17m,N,Nat.reduceAdd,Nat.reduceMod,
      Nat.reduceDiv,Nat.add_assoc]
    simp only [← Nat.add_assoc,Nat.reduceAdd]
  have hN : bounded N := by
    intro x hx
    exact hD x (by rw [hDword]; simp [hx])
  have hEform : Q 17=phase16Prefix (6::0::0::(15+c)::N) := by
    simpa only [hDword] using h17
  have hEb : bounded (Q 17) := by simpa only [h17] using hE
  have hUb : bounded (Q 18) := by simpa only [h18] using hU
  have hUform : Q 18=N152CarrySeparation.NeutralRunInverse.aligned (Q 17) 1 1 := by
    simpa only [h17] using h18
  have hm18 : phase18Prefix (Q 18)=Q 19++[4] := by
    simpa only [h18] using hmap18
  exact ⟨htrace,zero_zero_high_phase19_fourth (15+c) N (Q 17) (Q 18) (Q 19)
    (by omega) (by omega) hN hEb hUb hEform hUform hm18⟩

end PhaseNineteenSeventeenFourth
#print axioms PhaseNineteenSeventeenFourth.zero_zero_high_phase19_fourth
#print axioms PhaseNineteenSeventeenFourth.returning_nine_nine_seventeen_fourth
end UniformCapLeftTailDynamics
