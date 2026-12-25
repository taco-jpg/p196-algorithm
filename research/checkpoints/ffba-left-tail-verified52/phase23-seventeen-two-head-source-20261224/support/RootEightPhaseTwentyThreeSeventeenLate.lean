import P196.UniformCapLeftTailDynamics.RootEightPhaseNineteenSeventeenSecondThree
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySevenNineNineSecond

/-! SAME original fourth17: complete phase24/28/30 maps sharpen the
actual later second cells and remove head4 at phase31. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseTwentyFourPrefix PhaseTwentyEightPrefix
open PhaseTwentySevenNineNineSecond
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseTwentyThreeSeventeenLate

/-- The second target cell is real: the actual reverse-zero tail outlet1
excludes both empty and singleton Z. The full terminal4 is retained. -/
theorem phase23_three_next_second
    (C E Z : List Nat) (hC : bounded C) (hE : bounded E)
    (hhead : C.headD 0=6) (hsecond : C.tail.headD 0=3)
    (hEform : E=N152CarrySeparation.NeutralRunInverse.aligned C 1 1)
    (hmap : phase24Prefix E=Z++[4])
    (hZtail : exitCarry Z.tail.reverse 0=1) :
    Z.tail.headD 0=10+exitCarry C.tail.tail.reverse 1 := by
  cases C with
  | nil =>
    change (0:Nat)=6 at hhead
    omega
  | cons c T =>
    have hc : c=6 := by simpa only [List.headD_cons] using hhead
    subst c
    cases T with
    | nil =>
      change (0:Nat)=3 at hsecond
      omega
    | cons x X =>
      have hx : x=3 := by simpa only [List.tail_cons,List.headD_cons] using hsecond
      subst x
      have hX : bounded X := by
        intro y hy
        exact hC y (List.mem_cons_of_mem 6 (List.mem_cons_of_mem 3 hy))
      let k := exitCarry X.reverse 1
      have hk : k≤1 := exit_bound X.reverse 1 (by decide)
        (fun y hy => hX y (List.mem_reverse.mp hy))
      have h3q : (3+k)/10=0 := Nat.div_eq_of_lt (by omega)
      have h3m : (3+k)%10=3+k := Nat.mod_eq_of_lt (by omega)
      have htail : exitCarry (3::X).reverse 1=0 := by
        simpa only [List.reverse_cons,exit_append,exitCarry,k] using h3q
      let t := 6+k
      let R := N152CarrySeparation.NeutralRunInverse.aligned X 0 1
      have hEword : E=13::t::R := by
        have hadd : 3+(3+k)=6+k := by omega
        rw [hEform,aligned_cons,aligned_cons]
        simp only [htail,k,h3m,hadd,t,R,Nat.add_zero,
          Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
      have ht : t≤7 := by dsimp only [t]; omega
      have hR : bounded R := by
        intro y hy
        apply hE y
        rw [hEword]
        exact List.mem_cons_of_mem 13 (List.mem_cons_of_mem t hy)
      let e := exitCarry R.reverse 0
      have he : e≤1 := exit_bound R.reverse 0 (by decide)
        (fun y hy => hR y (List.mem_reverse.mp hy))
      have htr : exitCarry (t::R).reverse 0=0 := by
        have hq : (t+e)/10=0 := Nat.div_eq_of_lt (by omega)
        simpa only [List.reverse_cons,exit_append,exitCarry,e] using hq
      have htm : (t+1)%10=t+1 := Nat.mod_eq_of_lt (by omega)
      have hhi := ffba_twelve_nine_nine_reverse_digits_cons 13 (t::R) 0
      cases Z with
      | nil =>
        change (0:Nat)=1 at hZtail
        omega
      | cons z Y1 =>
        cases Y1 with
        | nil =>
          change (0:Nat)=1 at hZtail
          omega
        | cons y Y =>
          have hh := congrArg (fun A : List Nat => A.tail.headD 0) hmap
          rw [hEword] at hh
          simp only [phase24Prefix,hhi,htr] at hh
          have hv : (t+1)+3=y := by
            simpa only [digits,List.cons_append,
              List.zipWith_cons_cons,List.tail_cons,List.headD_cons,
              htm,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using hh
          have hy : y=10+k := by dsimp only [t] at hv; omega
          simpa only [List.tail_cons,List.headD_cons,k] using hy

/-- The full terminal10 and consumed6 equations transport the actual
second2/second5 alternatives. The latter carries its actual following1. -/
theorem phase27_two_five_head31
    (P W A D Z : List Nat)
    (hP : bounded P) (hW : bounded W) (hA : bounded A) (hD : bounded D)
    (hPhead : P.headD 0=1) (hPtail : exitCarry P.tail.reverse 1=0)
    (hWform : W=N152CarrySeparation.NeutralRunInverse.aligned P 1 1)
    (hm28 : phase28Prefix W=A++[10])
    (hAhead : A.headD 0=10) (hAtail : exitCarry A.tail.reverse 1=0)
    (hDform : D=N152CarrySeparation.NeutralRunInverse.aligned A 0 1)
    (hm30 : phase30Prefix D=6::Z)
    (hrows : P.tail.headD 0=2 ∨
      (P.tail.headD 0=5 ∧ exitCarry P.tail.tail.reverse 1=1))
    (hZhead : Head31Set (Z.headD 0)) :
    (A.tail.headD 0=5 ∨ A.tail.headD 0=7 ∨ A.tail.headD 0=8) ∧
      (Z.headD 0=2 ∨ Z.headD 0=3 ∨ Z.headD 0=7 ∨ Z.headD 0=8) := by
  cases P with
  | nil =>
    change (0:Nat)=1 at hPhead
    omega
  | cons p T =>
    have hp : p=1 := by simpa only [List.headD_cons] using hPhead
    subst p
    cases T with
    | nil =>
      change (1:Nat)=0 at hPtail
      omega
    | cons u U =>
      have hU : bounded U := by
        intro x hx
        exact hP x (List.mem_cons_of_mem 1 (List.mem_cons_of_mem u hx))
      let k := exitCarry U.reverse 1
      have hk : k≤1 := exit_bound U.reverse 1 (by decide)
        (fun x hx => hU x (List.mem_reverse.mp hx))
      have hcases : u=2 ∨ (u=5 ∧ k=1) := by
        simpa only [List.tail_cons,List.headD_cons,k] using hrows
      have hu5 : u≤5 := by rcases hcases with hu|⟨hu,_⟩ <;> omega
      have hum : u%10=u := Nat.mod_eq_of_lt (by omega)
      have huq : u/10=0 := Nat.div_eq_of_lt (by omega)
      have hukm : (u+k)%10=u+k := Nat.mod_eq_of_lt (by omega)
      have hwhole : exitCarry (u::U).reverse 1=0 := hPtail
      let t := 2*u+k
      let R := N152CarrySeparation.NeutralRunInverse.aligned U 0 1
      have hWword : W=3::t::R := by
        have hadd : u+(u+k)=2*u+k := by omega
        rw [hWform,aligned_cons,aligned_cons]
        simp only [hwhole,k,hum,huq,hukm,hadd,t,R,Nat.add_zero,
          Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
      have ht11 : t≤11 := by dsimp only [t]; omega
      have hR : bounded R := by
        intro x hx
        apply hW x
        rw [hWword]
        exact List.mem_cons_of_mem 3 (List.mem_cons_of_mem t hx)
      let e := exitCarry R.reverse 1
      have he : e≤1 := exit_bound R.reverse 1 (by decide)
        (fun x hx => hR x (List.mem_reverse.mp hx))
      have htr : exitCarry (t::R).reverse 1=(t+e)/10 := by
        simp only [List.reverse_cons,exit_append,exitCarry,e]
      have htq : (t+e)/10≤1 := by omega
      have hpad : (3+(t+e)/10)%10=3+(t+e)/10 :=
        Nat.mod_eq_of_lt (by omega)
      cases A with
      | nil =>
        change (1:Nat)=0 at hAtail
        omega
      | cons a A1 =>
        have ha : a=10 := by simpa only [List.headD_cons] using hAhead
        subst a
        cases A1 with
        | nil =>
          change (1:Nat)=0 at hAtail
          omega
        | cons v V =>
          have hhi := ffba_twelve_nine_nine_reverse_digits_cons 3 (t::R) 1
          have hvform : v=t%10+3+(t+e)/10 := by
            have hh := congrArg (fun L : List Nat => L.tail.headD 0) hm28
            rw [hWword] at hh
            simp only [phase28Prefix,hhi] at hh
            have hraw : t%10+(3+exitCarry (t::R).reverse 1)%10=v := by
              simpa only [digits,List.cons_append,
                List.zipWith_cons_cons,List.tail_cons,List.headD_cons,
                Nat.add_zero,Nat.reduceDiv] using hh
            rw [htr,hpad] at hraw
            simpa only [Nat.add_assoc] using hraw.symm
          have hvals : v=5 ∨ v=7 ∨ v=8 := by
            rcases hcases with hu|⟨hu,hk1⟩
            · have ht4 : 4≤t := by dsimp only [t]; omega
              have ht5 : t≤5 := by dsimp only [t]; omega
              have htm : t%10=t := Nat.mod_eq_of_lt (by omega)
              have ht0 : (t+e)/10=0 := Nat.div_eq_of_lt (by omega)
              rw [htm,ht0] at hvform
              omega
            · have ht11eq : t=11 := by dsimp only [t]; omega
              have ht1 : (11+e)/10=1 := by omega
              rw [ht11eq,ht1] at hvform
              simp only [Nat.reduceMod,Nat.reduceAdd] at hvform
              omega
          have hv5 : 5≤v := by rcases hvals with hh|hh|hh <;> omega
          have hv8 : v≤8 := by rcases hvals with hh|hh|hh <;> omega
          have hV : bounded V := by
            intro x hx
            exact hA x (List.mem_cons_of_mem 10 (List.mem_cons_of_mem v hx))
          let c := exitCarry V.reverse 1
          have hc : c≤1 := exit_bound V.reverse 1 (by decide)
            (fun x hx => hV x (List.mem_reverse.mp hx))
          have hwholeA : exitCarry (v::V).reverse 1=0 := hAtail
          have hvlm : (v+1)%10=v+1 := Nat.mod_eq_of_lt (by omega)
          have hvrm : (v+c)%10=v+c := Nat.mod_eq_of_lt (by omega)
          have hvq : (v+1)/10=0 := Nat.div_eq_of_lt (by omega)
          let s := 2*v+1+c
          let M := N152CarrySeparation.NeutralRunInverse.aligned V 0 1
          have hDword : D=0::s::M := by
            have hadd : (v+1)+(v+c)=2*v+1+c := by omega
            rw [hDform,aligned_cons,aligned_cons]
            simp only [hwholeA,c,hvlm,hvrm,hvq,hadd,s,M,Nat.add_zero,
              Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
          have hs11 : 11≤s := by dsimp only [s]; omega
          have hs18 : s≤18 := by dsimp only [s]; omega
          have hM : bounded M := by
            intro x hx
            apply hD x
            rw [hDword]
            exact List.mem_cons_of_mem 0 (List.mem_cons_of_mem s hx)
          let q := exitCarry M.reverse 0
          have hq : q≤1 := exit_bound M.reverse 0 (by decide)
            (fun x hx => hM x (List.mem_reverse.mp hx))
          have hsr : exitCarry (s::M).reverse 0=(s+q)/10 := by
            simp only [List.reverse_cons,exit_append,exitCarry,q]
          have hsdiv : (s+q)/10=1 := by omega
          have hsmod : s%10=s-10 := by omega
          have hhiD := ffba_twelve_nine_nine_reverse_digits_cons 0 (s::M) 0
          have hz : s%10+1=Z.headD 0 := by
            have hh := congrArg (fun L : List Nat => L.tail.headD 0) hm30
            rw [hDword] at hh
            simp only [phase30Prefix,hhiD,hsr,hsdiv] at hh
            simpa only [digits,List.cons_append,
              List.zipWith_cons_cons,List.tail_cons,List.headD_cons,
              Nat.add_zero,Nat.zero_add,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
                using hh
          rw [hsmod] at hz
          have hzset : Z.headD 0=2 ∨ Z.headD 0=3 ∨ Z.headD 0=7 ∨ Z.headD 0=8 := by
            rcases hvals with hv|hv|hv <;>
            rcases hZhead with h2|h3|h4|h7|h8 <;>
            dsimp only [s] at hz <;> omega
          simpa only [List.tail_cons,List.headD_cons] using And.intro hvals hzset

private theorem bounded_tail (A : List Nat) (hA : bounded A) :
    bounded A.tail := by
  cases A with
  | nil => exact hA
  | cons a T =>
    intro x hx
    exact hA x (List.mem_cons_of_mem a hx)

abbrev SeventeenLateCells (Q : Nat → List Nat) : Prop :=
  let k := exitCarry (Q 23).tail.tail.reverse 1
  (Q 25).headD 0=5 ∧ (Q 27).headD 0=1 ∧ (Q 29).headD 0=10 ∧
    k≤1 ∧ (Q 25).tail.headD 0=10+k ∧
    ((k=0 ∧ exitCarry (Q 25).tail.tail.reverse 0=0 ∧
        (Q 27).tail.headD 0=2) ∨
     (k=1 ∧ exitCarry (Q 25).tail.tail.reverse 0=1 ∧
        (Q 27).tail.headD 0=5 ∧ exitCarry (Q 27).tail.tail.reverse 1=1)) ∧
    ((Q 29).tail.headD 0=5 ∨ (Q 29).tail.headD 0=7 ∨ (Q 29).tail.headD 0=8) ∧
    ((Q 31).headD 0=2 ∨ (Q 31).headD 0=3 ∨
      (Q 31).headD 0=7 ∨ (Q 31).headD 0=8) ∧
    (Q 31).headD 0≠4

/-- Exact private head-row projection from verified341e, supplying only
same-Q heads, never a replacement for the original B. -/
macro "seventeen_late_same_q_heads" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySevenNineNineSecond
    `UniformCapLeftTailDynamics.PhaseTwentySevenNineNineSecond.six_row_later_heads))

/-- Retain the complete earlier same-B result, including its actual Q21
word. Auxiliary B0 supplies only same-Q traces through the accepted API. -/
theorem returning_nine_nine_seventeen_head31
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (V B J : List Nat)
    (htrace : PhaseFifteenNineteenHeadTrace Q V B)
    (hlater : PhaseFifteenTwelveOneSecondTrace Q B)
    (hBword : B=12::9::9::17::J) :
    PhaseFifteenNineteenHeadTrace Q V B ∧
      PhaseFifteenTwelveOneSecondTrace Q B ∧
      PhaseTwentyThreeTwentySevenTrace Q (Q 23) ∧
      B=12::9::9::17::J ∧ (Q 23).tail.headD 0=3 ∧
      ∃ s R, Q 21=7::14::15::s::R ∧ bounded R ∧ 9≤s ∧
        exitCarry (s::R).reverse 1=1 ∧
        PhaseTwentySevenThirtyOneTrace Q (Q 27) ∧
        ((Q 29).tail.headD 0≠4 ∧ (Q 29).tail.headD 0≠9 ∧
          MiddleSupport ((Q 27).tail.headD 0)
            (exitCarry (Q 27).tail.tail.reverse 1) ∧
          LatePorts ((Q 25).tail.headD 0) (exitCarry (Q 25).tail.tail.reverse 0)
            ((Q 27).tail.headD 0) (exitCarry (Q 27).tail.tail.reverse 1)) ∧
        SeventeenLateCells Q := by
  have hB := htrace.2.1.1
  have hJ : bounded J := by
    intro x hx
    apply hB x
    rw [hBword]
    exact List.mem_cons_of_mem 12 (List.mem_cons_of_mem 9
      (List.mem_cons_of_mem 9 (List.mem_cons_of_mem 17 hx)))
  have hcJ := exit_bound J.reverse 1 (by decide)
    (fun x hx => hJ x (List.mem_reverse.mp hx))
  have h17r : exitCarry (17::J).reverse 1=1 := by
    have hq : (17+exitCarry J.reverse 1)/10=1 := by omega
    simpa only [List.reverse_cons,exit_append,exitCarry] using hq
  have h12 : B.headD 0=12 := by simp only [hBword,List.headD_cons]
  have h9 : B.tail.headD 0=9 := by simp only [hBword,List.tail_cons,List.headD_cons]
  have h99 : B.tail.tail.headD 0=9 := by
    simp only [hBword,List.tail_cons,List.headD_cons]
  have hport : exitCarry B.tail.tail.tail.reverse 1=1 := by
    simpa only [hBword,List.tail_cons] using h17r
  have hknown := PhaseFifteenTwelveNineNineLater.returning_twelve_nine_nine_later
    Q V B htrace hlater h12 h9 h99 hport
  have hChead : (Q 23).headD 0=6 := hknown.2.2.2.2.2.2.2.2.2
  obtain ⟨B0,_,_,_,_,_,_,_,_,h23,h27,_,_,_,_,_,hs31,h29ten,_,h25tail,htwo⟩ :=
    returning_phase12_two_phase29_ten_trace Q h P hrow12
  have hheads := seventeen_late_same_q_heads _ _ _ _ _ _ hChead htwo
  obtain ⟨_,_,_,_,hCsecond,s,R,hSword,hR,hs9,hScarry⟩ :=
    PhaseNineteenSeventeenSecondThree.returning_nine_nine_seventeen_second_three
      Q V B J htrace hlater hBword h23 h25tail
  have hstates := same_trace_late_second_ports Q h23 h27 hheads.1 h25tail
    hheads.2.1 hheads.2.2 h29ten hs31
  have hlate := hstates.2.2.2
  have h23copy := h23
  rcases h23copy with ⟨hC,_,_,_,_,hEform,hE,hm24,_,_⟩
  let k := exitCarry (Q 23).tail.tail.reverse 1
  have hC2 : bounded (Q 23).tail.tail :=
    bounded_tail (Q 23).tail (bounded_tail (Q 23) hC)
  have hk : k≤1 := exit_bound (Q 23).tail.tail.reverse 1 (by decide)
    (fun x hx => hC2 x (List.mem_reverse.mp hx))
  have hy : (Q 25).tail.headD 0=10+k :=
    phase23_three_next_second (Q 23) (Q 24) (Q 25)
      hC hE hChead hCsecond hEform hm24 h25tail
  have hrows :
      (k=0 ∧ exitCarry (Q 25).tail.tail.reverse 0=0 ∧
        (Q 27).tail.headD 0=2) ∨
      (k=1 ∧ exitCarry (Q 25).tail.tail.reverse 0=1 ∧
        (Q 27).tail.headD 0=5 ∧
        exitCarry (Q 27).tail.tail.reverse 1=1) := by
    by_cases hk0 : k=0
    · have h10 : (Q 25).tail.headD 0=10 := by omega
      have hp := hlate.1 h10
      exact Or.inl ⟨hk0,hp.1,hp.2⟩
    · have hk1 : k=1 := by omega
      have h11 : (Q 25).tail.headD 0=11 := by omega
      have hp := hlate.2.1 h11
      exact Or.inr ⟨hk1,hp.1,hp.2.1,hp.2.2⟩
  have h27rows : (Q 27).tail.headD 0=2 ∨
      ((Q 27).tail.headD 0=5 ∧
        exitCarry (Q 27).tail.tail.reverse 1=1) := by
    rcases hrows with ⟨_,_,hu⟩|⟨_,_,hu,hc⟩
    · exact Or.inl hu
    · exact Or.inr ⟨hu,hc⟩
  have h27copy := h27
  rcases h27copy with
    ⟨hP27,_,_,_,h28form,h28,hm28,hA,h30form,_,_,hD,hm30,_,hcases⟩
  have h29tail : exitCarry (Q 29).tail.reverse 1=0 := by
    rcases hcases with ⟨h9,_,_⟩|⟨_,hzero⟩|⟨h14,_,_⟩
    · have hh : (10:Nat)=9 := h29ten.symm.trans h9
      omega
    · exact hzero
    · have hh : (10:Nat)=14 := h29ten.symm.trans h14
      omega
  have h31head : Head31Set ((Q 31).headD 0) :=
    nine_nine_late_head31_support _ _ _ hs31
  have hnew := phase27_two_five_head31
    (Q 27) (Q 28) (Q 29) (Q 30) (Q 31)
    hP27 h28 hA hD hheads.2.1 hheads.2.2 h28form hm28
    h29ten h29tail h30form hm30 h27rows h31head
  have hne4 : (Q 31).headD 0≠4 := by
    rcases hnew.2 with h2|h3|h7|h8 <;> omega
  exact ⟨htrace,hlater,h23,hBword,hCsecond,s,R,hSword,hR,hs9,hScarry,
    h27,hstates,hheads.1,hheads.2.1,h29ten,hk,hy,hrows,hnew.1,hnew.2,hne4⟩

end PhaseTwentyThreeSeventeenLate
#print axioms PhaseTwentyThreeSeventeenLate.phase23_three_next_second
#print axioms PhaseTwentyThreeSeventeenLate.phase27_two_five_head31
#print axioms PhaseTwentyThreeSeventeenLate.returning_nine_nine_seventeen_head31
end UniformCapLeftTailDynamics
