import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyThreeSeventeenLate

/-! SAME original B and complete later trace: expose the actual carry
correlations which refine the verified phase31 head support. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseTwentyFourPrefix PhaseTwentyEightPrefix
open PhaseTwentySevenNineNineSecond PhaseTwentyThreeSeventeenLate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseTwentyThreeSeventeenCarryRows

abbrev Phase27CorrelatedHeads (u k v c a : Nat) : Prop :=
  (u=2 ∧ k=0 ∧ v=7 ∧ c=1 ∧ a=7) ∨
  (u=2 ∧ k=1 ∧ v=8 ∧ c=0 ∧ a=8) ∨
  (u=5 ∧ k=1 ∧ v=5 ∧ c=0 ∧ a=2) ∨
  (u=5 ∧ k=1 ∧ v=5 ∧ c=1 ∧ a=3)

abbrev SeventeenCarryRows (k23 k27 v29 c29 a31 : Nat) : Prop :=
  (k23=0 ∧ k27=0 ∧ v29=7 ∧ c29=1 ∧ a31=7) ∨
  (k23=0 ∧ k27=1 ∧ v29=8 ∧ c29=0 ∧ a31=8) ∨
  (k23=1 ∧ k27=1 ∧ v29=5 ∧ c29=0 ∧ a31=2) ∨
  (k23=1 ∧ k27=1 ∧ v29=5 ∧ c29=1 ∧ a31=3)

private theorem correlated_scalar
    (u k e v c a : Nat)
    (hk : k≤1) (he : e≤1) (hc : c≤1)
    (hu : u=2 ∨ (u=5 ∧ k=1))
    (hv : v=(2*u+k)%10+3+(2*u+k+e)/10)
    (ha : (2*v+1+c)-10+1=a)
    (hhead : a=2 ∨ a=3 ∨ a=7 ∨ a=8) :
    Phase27CorrelatedHeads u k v c a := by
  rcases hu with hu2|⟨hu5,hk1⟩
  · by_cases hk0 : k=0
    · have ht : 2*u+k=4 := by omega
      have hed : (4+e)/10=0 := Nat.div_eq_of_lt (by omega)
      have hv7 : v=7 := by
        rw [ht,hed] at hv
        simpa only [Nat.reduceMod,Nat.reduceAdd] using hv
      have hca : c=1 ∧ a=7 := by
        rw [hv7] at ha
        rcases hhead with h2|h3|h7|h8 <;> omega
      exact Or.inl ⟨hu2,hk0,hv7,hca.1,hca.2⟩
    · have hk1 : k=1 := by omega
      have ht : 2*u+k=5 := by omega
      have hed : (5+e)/10=0 := Nat.div_eq_of_lt (by omega)
      have hv8 : v=8 := by
        rw [ht,hed] at hv
        simpa only [Nat.reduceMod,Nat.reduceAdd] using hv
      have hca : c=0 ∧ a=8 := by
        rw [hv8] at ha
        rcases hhead with h2|h3|h7|h8 <;> omega
      exact Or.inr (Or.inl ⟨hu2,hk1,hv8,hca.1,hca.2⟩)
  · have ht : 2*u+k=11 := by omega
    have hed : (11+e)/10=1 := by omega
    have hv5 : v=5 := by
      rw [ht,hed] at hv
      simpa only [Nat.reduceMod,Nat.reduceAdd] using hv
    by_cases hc0 : c=0
    · have ha2 : a=2 := by rw [hv5,hc0] at ha; omega
      exact Or.inr (Or.inr (Or.inl ⟨hu5,hk1,hv5,hc0,ha2⟩))
    · have hc1 : c=1 := by omega
      have ha3 : a=3 := by rw [hv5,hc1] at ha; omega
      exact Or.inr (Or.inr (Or.inr ⟨hu5,hk1,hv5,hc1,ha3⟩))

private theorem two_five_tail_reverse_zero
    (P : List Nat) (hP : bounded P)
    (hrows : P.tail.headD 0=2 ∨
      (P.tail.headD 0=5 ∧ exitCarry P.tail.tail.reverse 1=1)) :
    exitCarry P.tail.reverse 1=0 := by
  cases P with
  | nil =>
    have hh : (0:Nat)=2 ∨ (0:Nat)=5 := by
      rcases hrows with h2|⟨h5,_⟩
      · exact Or.inl h2
      · exact Or.inr h5
    omega
  | cons p T =>
    cases T with
    | nil =>
      have hh : (0:Nat)=2 ∨ (0:Nat)=5 := by
        rcases hrows with h2|⟨h5,_⟩
        · exact Or.inl h2
        · exact Or.inr h5
      omega
    | cons u U =>
      have hu : u=2 ∨ u=5 := by
        rcases hrows with h2|⟨h5,_⟩
        · exact Or.inl h2
        · exact Or.inr h5
      have hu5 : u≤5 := by omega
      have hU : bounded U := by
        intro x hx
        exact hP x (List.mem_cons_of_mem p (List.mem_cons_of_mem u hx))
      have hk : exitCarry U.reverse 1≤1 := exit_bound U.reverse 1 (by decide)
        (fun x hx => hU x (List.mem_reverse.mp hx))
      have hq : (u+exitCarry U.reverse 1)/10=0 := Nat.div_eq_of_lt (by omega)
      simpa only [List.tail_cons,List.reverse_cons,exit_append,exitCarry] using hq

private theorem join_phase23_carry
    (k23 u k27 v c a : Nat)
    (hrows : (k23=0 ∧ u=2) ∨ (k23=1 ∧ u=5 ∧ k27=1))
    (hcor : Phase27CorrelatedHeads u k27 v c a) :
    SeventeenCarryRows k23 k27 v c a := by
  rcases hcor with ⟨hu,hk,hv,hc,ha⟩|⟨hu,hk,hv,hc,ha⟩|
    ⟨hu,hk,hv,hc,ha⟩|⟨hu,hk,hv,hc,ha⟩
  · have hzero : k23=0 := by
      rcases hrows with ⟨h0,_⟩|⟨_,h5,_⟩
      · exact h0
      · omega
    exact Or.inl ⟨hzero,hk,hv,hc,ha⟩
  · have hzero : k23=0 := by
      rcases hrows with ⟨h0,_⟩|⟨_,h5,_⟩
      · exact h0
      · omega
    exact Or.inr (Or.inl ⟨hzero,hk,hv,hc,ha⟩)
  · have hone : k23=1 := by
      rcases hrows with ⟨_,h2⟩|⟨h1,_,_⟩
      · omega
      · exact h1
    exact Or.inr (Or.inr (Or.inl ⟨hone,hk,hv,hc,ha⟩))
  · have hone : k23=1 := by
      rcases hrows with ⟨_,h2⟩|⟨h1,_,_⟩
      · omega
      · exact h1
    exact Or.inr (Or.inr (Or.inr ⟨hone,hk,hv,hc,ha⟩))

/-- Reuse the verified broad support, then retain the true phase27 and
phase29 following carries in the two complete-word head equations. -/
theorem phase27_two_five_correlated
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
    Phase27CorrelatedHeads (P.tail.headD 0) (exitCarry P.tail.tail.reverse 1)
      (A.tail.headD 0) (exitCarry A.tail.tail.reverse 1) (Z.headD 0) := by
  have hknown := PhaseTwentyThreeSeventeenLate.phase27_two_five_head31
    P W A D Z hP hW hA hD hPhead hPtail hWform hm28
    hAhead hAtail hDform hm30 hrows hZhead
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
            simpa only [List.tail_cons,List.headD_cons] using hknown.1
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
          have hrow : Phase27CorrelatedHeads u k v c (Z.headD 0) :=
            correlated_scalar u k e v c (Z.headD 0) hk he hc hcases
              (by simpa only [t] using hvform)
              (by simpa only [s] using hz) hknown.2
          simpa only [List.tail_cons,List.headD_cons,k,c] using hrow

abbrev CorrelatedLateCells (Q : Nat → List Nat) : Prop :=
  let k := exitCarry (Q 23).tail.tail.reverse 1
  SeventeenCarryRows k (exitCarry (Q 27).tail.tail.reverse 1)
    ((Q 29).tail.headD 0) (exitCarry (Q 29).tail.tail.reverse 1)
    ((Q 31).headD 0) ∧
  (k=0 → (Q 31).headD 0=7 ∨ (Q 31).headD 0=8) ∧
  (k=1 → (Q 31).headD 0=2 ∨ (Q 31).headD 0=3)

private theorem same_trace_carry_rows
    (Q : Nat → List Nat)
    (h27 : PhaseTwentySevenThirtyOneTrace Q (Q 27))
    (hcells : SeventeenLateCells Q) :
    CorrelatedLateCells Q := by
  obtain ⟨h25head,h27head,h29head,hk23,hy,hcarryrows,h29set,h31set,h31ne4⟩ := hcells
  have h27rows : (Q 27).tail.headD 0=2 ∨
      ((Q 27).tail.headD 0=5 ∧ exitCarry (Q 27).tail.tail.reverse 1=1) := by
    rcases hcarryrows with ⟨_,_,h2⟩|⟨_,_,h5,hk1⟩
    · exact Or.inl h2
    · exact Or.inr ⟨h5,hk1⟩
  obtain ⟨hP,_,_,_,hWform,hW,hm28,hA,hDform,_,_,hD,hm30,_,h29cases⟩ := h27
  have hPtail : exitCarry (Q 27).tail.reverse 1=0 :=
    two_five_tail_reverse_zero (Q 27) hP h27rows
  have hAtail : exitCarry (Q 29).tail.reverse 1=0 := by
    rcases h29cases with ⟨h9,_,_⟩|⟨_,hzero⟩|⟨h14,_,_⟩
    · have hh : (10:Nat)=9 := h29head.symm.trans h9
      omega
    · exact hzero
    · have hh : (10:Nat)=14 := h29head.symm.trans h14
      omega
  have h31head : Head31Set ((Q 31).headD 0) := by
    rcases h31set with h2|h3|h7|h8
    · exact Or.inl h2
    · exact Or.inr (Or.inl h3)
    · exact Or.inr (Or.inr (Or.inr (Or.inl h7)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h8)))
  have hraw := phase27_two_five_correlated
    (Q 27) (Q 28) (Q 29) (Q 30) (Q 31)
    hP hW hA hD h27head hPtail hWform hm28
    h29head hAtail hDform hm30 h27rows h31head
  let k := exitCarry (Q 23).tail.tail.reverse 1
  have hsourceRows : (k=0 ∧ (Q 27).tail.headD 0=2) ∨
      (k=1 ∧ (Q 27).tail.headD 0=5 ∧
        exitCarry (Q 27).tail.tail.reverse 1=1) := by
    rcases hcarryrows with ⟨hk,_,h2⟩|⟨hk,_,h5,hk27⟩
    · exact Or.inl ⟨hk,h2⟩
    · exact Or.inr ⟨hk,h5,hk27⟩
  have hjoin : SeventeenCarryRows k (exitCarry (Q 27).tail.tail.reverse 1)
      ((Q 29).tail.headD 0) (exitCarry (Q 29).tail.tail.reverse 1)
      ((Q 31).headD 0) :=
    join_phase23_carry _ _ _ _ _ _ hsourceRows hraw
  have hlow : k=0 → (Q 31).headD 0=7 ∨ (Q 31).headD 0=8 := by
    intro hk
    rcases hjoin with ⟨_,_,_,_,h7⟩|⟨_,_,_,_,h8⟩|
      ⟨h1,_,_,_,_⟩|⟨h1,_,_,_,_⟩
    · exact Or.inl h7
    · exact Or.inr h8
    · omega
    · omega
  have hhigh : k=1 → (Q 31).headD 0=2 ∨ (Q 31).headD 0=3 := by
    intro hk
    rcases hjoin with ⟨h0,_,_,_,_⟩|⟨h0,_,_,_,_⟩|
      ⟨_,_,_,_,h2⟩|⟨_,_,_,_,h3⟩
    · omega
    · omega
    · exact Or.inl h2
    · exact Or.inr h3
  exact ⟨hjoin,hlow,hhigh⟩

/-- Retain the verified same-B conclusion and its complete phase27 trace,
then append the four rows of actual following carries. -/
theorem returning_nine_nine_seventeen_carry_rows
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
        SeventeenLateCells Q ∧
        CorrelatedLateCells Q := by
  obtain ⟨hold,hlaterOld,h23,hword,hthree,s,R,hQ21,hR,hs,hcarry,h27,hports,hcells⟩ :=
    PhaseTwentyThreeSeventeenLate.returning_nine_nine_seventeen_head31
      Q h P hrow12 V B J htrace hlater hBword
  have hcorrelated := same_trace_carry_rows Q h27 hcells
  exact ⟨hold,hlaterOld,h23,hword,hthree,s,R,hQ21,hR,hs,hcarry,
    h27,hports,hcells,hcorrelated⟩

#print axioms phase27_two_five_correlated
#print axioms returning_nine_nine_seventeen_carry_rows
end PhaseTwentyThreeSeventeenCarryRows
end UniformCapLeftTailDynamics
