import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFifteenTwelveOneSecondPhysical
import Lean.PrivateName

/-! The same B=12::9::9::J suffix fixes the later actual carry row.
The complete phase16 and phase18 words retain their terminal cells. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseSixteenPrefix PhaseEighteenPrefix PhaseFifteenTwelveOneSecond
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseFifteenTwelveNineNineLater

macro "ffba_twelve_nine_nine_reverse_digits_cons" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFifteenTwelveOneSecond
    `UniformCapLeftTailDynamics.PhaseFifteenTwelveOneSecond.reverse_digits_cons))

/-- The complete three-edge image of the two actual zero cells. -/
theorem zero_zero_phase19_cells
    (K E U A : List Nat)
    (hK : bounded K) (hE : bounded E) (hU : bounded U) (hA : bounded A)
    (hEform : E=phase16Prefix (6::0::0::K))
    (hUform : U=N152CarrySeparation.NeutralRunInverse.aligned E 1 1)
    (hmap18 : phase18Prefix U=A++[4]) :
    A.tail.headD 0=3 ∧
      (A.tail.tail.headD 0=4 ∨ A.tail.tail.headD 0=5) ∧
      exitCarry A.tail.tail.reverse 0=0 := by
  let d := exitCarry K.reverse 1
  have hd : d≤1 := exit_bound K.reverse 1 (by decide)
    (fun x hx => hK x (List.mem_reverse.mp hx))
  have hdq : d/10=0 := Nat.div_eq_of_lt (by omega)
  have hdm : d%10=d := Nat.mod_eq_of_lt (by omega)
  have hrev0 : exitCarry (0::K).reverse 1=0 := by
    simpa only [List.reverse_cons,exit_append,exitCarry,Nat.zero_add,d] using hdq
  have hrev00 : exitCarry (0::0::K).reverse 1=0 := by
    rw [List.reverse_cons,exit_append]
    change (0+exitCarry (0::K).reverse 1)/10=0
    rw [hrev0]
  have hrev600 : exitCarry (6::0::0::K).reverse 1=0 := by
    rw [List.reverse_cons,exit_append]
    change (6+exitCarry (0::0::K).reverse 1)/10=0
    rw [hrev00]
  have hhi : (digits (6::0::0::K).reverse 1).reverse=
      6::0::d::(digits K.reverse 1).reverse := by
    rw [ffba_twelve_nine_nine_reverse_digits_cons,
      ffba_twelve_nine_nine_reverse_digits_cons,
      ffba_twelve_nine_nine_reverse_digits_cons]
    simp only [hrev00,hrev0,Nat.reduceAdd,Nat.reduceMod,Nat.zero_add,d,hdm]
  let G := List.zipWith (·+·)
    (digits K 0++[4+exitCarry K 0])
    (d::(digits K.reverse 1).reverse)
  have hEword : E=9::6::0::G := by
    rw [hEform]
    simp only [phase16Prefix,hrev600,hhi,digits,exitCarry,
      List.cons_append,List.zipWith_cons_cons,Nat.reduceAdd,
      Nat.reduceDiv,Nat.reduceMod,G]
  have hG : bounded G := by
    intro x hx
    apply hE x
    rw [hEword]
    exact List.mem_cons_of_mem 9
      (List.mem_cons_of_mem 6 (List.mem_cons_of_mem 0 hx))
  have hGlen : G.length=K.length+1 := by
    simp [G,digits_length]
  let g := exitCarry G.reverse 1
  have hg : g≤1 := exit_bound G.reverse 1 (by decide)
    (fun x hx => hG x (List.mem_reverse.mp hx))
  have hgq : g/10=0 := Nat.div_eq_of_lt (by omega)
  have hgm : g%10=g := Nat.mod_eq_of_lt (by omega)
  have hG0 : exitCarry (0::G).reverse 1=0 := by
    simpa only [List.reverse_cons,exit_append,exitCarry,Nat.zero_add,g] using hgq
  have hG60 : exitCarry (6::0::G).reverse 1=0 := by
    rw [List.reverse_cons,exit_append]
    change (6+exitCarry (0::G).reverse 1)/10=0
    rw [hG0]
  let H := N152CarrySeparation.NeutralRunInverse.aligned G 0 1
  have hUword : U=9::13::g::H := by
    rw [hUform,hEword,aligned_cons,aligned_cons,aligned_cons]
    simp only [hG60,hG0,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
      Nat.zero_add,g,hgm,H]
  have hH : bounded H := by
    intro x hx
    apply hU x
    rw [hUword]
    exact List.mem_cons_of_mem 9
      (List.mem_cons_of_mem 13 (List.mem_cons_of_mem g hx))
  have hHlen : H.length=K.length+1 := by
    simpa only [H,N152CarrySeparation.NeutralRunInverse.aligned,
      List.length_zipWith,List.length_reverse,digits_length,Nat.min_self] using hGlen
  let e := exitCarry H.reverse 0
  have he : e≤1 := exit_bound H.reverse 0 (by decide)
    (fun x hx => hH x (List.mem_reverse.mp hx))
  have hgeq : (g+e)/10=0 := Nat.div_eq_of_lt (by omega)
  have hgem : (g+e)%10=g+e := Nat.mod_eq_of_lt (by omega)
  have hg1m : (g+1)%10=g+1 := Nat.mod_eq_of_lt (by omega)
  have hg1q : (g+1)/10=0 := Nat.div_eq_of_lt (by omega)
  have hgrev : exitCarry (g::H).reverse 0=0 := by
    simpa only [List.reverse_cons,exit_append,exitCarry,e] using hgeq
  have h13rev : exitCarry (13::g::H).reverse 0=1 := by
    rw [List.reverse_cons,exit_append]
    change (13+exitCarry (g::H).reverse 0)/10=1
    rw [hgrev]
  have h9rev : exitCarry (9::13::g::H).reverse 0=1 := by
    rw [List.reverse_cons,exit_append]
    change (9+exitCarry (13::g::H).reverse 0)/10=1
    rw [h13rev]
  have hhiU : (digits (9::13::g::H).reverse 0).reverse=
      0::3::(g+e)::(digits H.reverse 0).reverse := by
    rw [ffba_twelve_nine_nine_reverse_digits_cons,
      ffba_twelve_nine_nine_reverse_digits_cons,
      ffba_twelve_nine_nine_reverse_digits_cons]
    simp only [h13rev,hgrev,e,hgem,Nat.reduceAdd,Nat.reduceMod]
  let R := List.zipWith (·+·)
    (digits H 0++[2+exitCarry H 0])
    ((g+e)::(digits H.reverse 0).reverse)
  have hfull : (13::3::(4+g)::R)=A++[4] := by
    rw [hUword] at hmap18
    have hsum : (g+1)+3=4+g := by omega
    simpa only [phase18Prefix,h9rev,hhiU,digits,exitCarry,
      List.cons_append,List.zipWith_cons_cons,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,hg1m,hg1q,hsum,R] using hmap18
  have hlen : 4≤A.length := by
    have hl := congrArg List.length hmap18
    rw [hUword] at hl
    simp [phase18Prefix,digits_length] at hl
    omega
  cases A with
  | nil => simp only [List.length_nil] at hlen; omega
  | cons a A1 =>
    cases A1 with
    | nil => simp only [List.length_cons,List.length_nil] at hlen; omega
    | cons b A2 =>
      cases A2 with
      | nil => simp only [List.length_cons,List.length_nil] at hlen; omega
      | cons c A3 =>
        have hb : b=3 := by
          have hh := congrArg (fun L : List Nat => L.tail.headD 0) hfull
          simpa only [List.cons_append,List.tail_cons,List.headD_cons] using hh.symm
        have hc : c=4+g := by
          have hh := congrArg (fun L : List Nat => L.tail.tail.headD 0) hfull
          simpa only [List.cons_append,List.tail_cons,List.headD_cons] using hh.symm
        have hA3 : bounded A3 := by
          intro x hx
          exact hA x (List.mem_cons_of_mem a
            (List.mem_cons_of_mem b (List.mem_cons_of_mem c hx)))
        have hr : exitCarry A3.reverse 0≤1 :=
          exit_bound A3.reverse 0 (by decide)
            (fun x hx => hA3 x (List.mem_reverse.mp hx))
        have hq : (c+exitCarry A3.reverse 0)/10=0 :=
          Nat.div_eq_of_lt (by omega)
        refine ⟨?_,?_,?_⟩
        · simpa only [List.tail_cons,List.headD_cons] using hb
        · simp only [List.tail_cons,List.headD_cons]
          omega
        · simpa only [List.tail_cons,List.reverse_cons,exit_append,exitCarry] using hq

/-- The original B witness supplies the two zero cells without selecting a new cap. -/
theorem returning_twelve_nine_nine_later
    (Q : Nat → List Nat) (V B : List Nat)
    (htrace : PhaseFifteenNineteenHeadTrace Q V B)
    (hlater : PhaseFifteenTwelveOneSecondTrace Q B)
    (h12 : B.headD 0=12) (h9 : B.tail.headD 0=9)
    (h99 : B.tail.tail.headD 0=9)
    (hport : exitCarry B.tail.tail.tail.reverse 1=1) :
    PhaseFifteenNineteenHeadTrace Q V B ∧
      PhaseFifteenTwelveOneSecondTrace Q B ∧
      (Q 19).tail.headD 0=3 ∧
      ((Q 19).tail.tail.headD 0=4 ∨ (Q 19).tail.tail.headD 0=5) ∧
      exitCarry (Q 19).tail.tail.reverse 0=0 ∧
      (Q 20).tail.headD 0=7 ∧ (Q 21).tail.headD 0=14 ∧
      exitCarry (Q 21).tail.tail.reverse 1=1 ∧
      (Q 22).tail.headD 0=9 ∧ (Q 23).headD 0=6 := by
  have ht := htrace.2.1
  have ht19 := htrace.2.2.1.1
  rcases ht with ⟨hB,hBne,h15,hBf,hBr,hD,h16,h17,hE,h18,hEf,hEr,hElast,hEdrop,hBends⟩
  rcases ht19 with ⟨hU,h18same,hA,hAne,hmap18,h20,hAf,hAr,hAends⟩
  cases B with
  | nil =>
    have hbad : (0:Nat)=12 := by simpa only [List.headD_nil] using h12
    omega
  | cons b B1 =>
    have hb : b=12 := by simpa only [List.headD_cons] using h12
    subst b
    cases B1 with
    | nil =>
      have hbad : (0:Nat)=9 := by simpa only [List.tail_cons,List.headD_nil] using h9
      omega
    | cons b B2 =>
      have hb : b=9 := by simpa only [List.tail_cons,List.headD_cons] using h9
      subst b
      cases B2 with
      | nil =>
        have hbad : (0:Nat)=9 := by
          simpa only [List.tail_cons,List.headD_nil] using h99
        omega
      | cons b J =>
        have hb : b=9 := by simpa only [List.tail_cons,List.headD_cons] using h99
        subst b
        have hJr : exitCarry J.reverse 1=1 := by
          simpa only [List.tail_cons] using hport
        have h9r : exitCarry (9::J).reverse 1=1 := by
          simp only [List.reverse_cons,exit_append,exitCarry,hJr,Nat.reduceAdd,Nat.reduceDiv]
        have h99r : exitCarry (9::9::J).reverse 1=1 := by
          rw [List.reverse_cons,exit_append]
          change (9+exitCarry (9::J).reverse 1)/10=1
          rw [h9r]
        let K := N152CarrySeparation.NeutralRunInverse.aligned J 1 1
        have hDword : N152CarrySeparation.NeutralRunInverse.aligned (12::9::9::J) 1 1=
            6::0::0::K := by
          rw [aligned_cons,aligned_cons,aligned_cons]
          simp only [h99r,h9r,hJr,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,K]
        have hK : bounded K := by
          intro x hx
          apply hD x
          rw [hDword]
          exact List.mem_cons_of_mem 6
            (List.mem_cons_of_mem 0 (List.mem_cons_of_mem 0 hx))
        have hEform : Q 17=phase16Prefix (6::0::0::K) := by
          simpa only [hDword] using h17
        have hEb : bounded (Q 17) := by simpa only [h17] using hE
        have hUb : bounded (Q 18) := by simpa only [h18] using hU
        have hUform : Q 18=N152CarrySeparation.NeutralRunInverse.aligned (Q 17) 1 1 := by
          simpa only [h17] using h18
        have hm18 : phase18Prefix (Q 18)=Q 19++[4] := by
          simpa only [h18] using hmap18
        obtain ⟨ha3,hacells,hacarry⟩ := zero_zero_phase19_cells
          K (Q 17) (Q 18) (Q 19) hK hEb hUb hA hEform hUform hm18
        have hstates := hlater.2.2.2.2.1
        have hfixed :
            (Q 20).tail.headD 0=7 ∧ (Q 21).tail.headD 0=14 ∧
            exitCarry (Q 21).tail.tail.reverse 1=1 ∧
            (Q 22).tail.headD 0=9 ∧ (Q 23).headD 0=6 := by
          rw [ha3,hacarry] at hstates
          simpa [TwelveOneLaterSecondState] using hstates
        exact ⟨htrace,hlater,ha3,hacells,hacarry,hfixed⟩

end PhaseFifteenTwelveNineNineLater
#print axioms PhaseFifteenTwelveNineNineLater.zero_zero_phase19_cells
#print axioms PhaseFifteenTwelveNineNineLater.returning_twelve_nine_nine_later
end UniformCapLeftTailDynamics
