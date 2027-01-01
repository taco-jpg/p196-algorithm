import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseNineteenThirdFour
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseTwentyThreeSixPhysical

/-! The actual phase25 reverse-tail outlet sharpens the same nine-nine
phase23 second-cell bound. Full phase24 terminal4 is retained. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseTwentyFourPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseTwentyThreeNineNineSecond

abbrev SecondSupport (x k y g : Nat) : Prop :=
  (x=2 ∨ x=3 ∨ x=4 ∨ x=7) ∧
    (x=2 → k=1 ∧ y=9 ∧ g=1) ∧
    (x=4 → k=0 ∧ y=12) ∧
    (x=7 → k=0 → y=9 ∧ g=1)

private theorem second_scalar (x k e g y : Nat)
    (hx2 : 2≤x) (hx7 : x≤7)
    (hk : k≤1) (he : e≤1) (hg : g≤1)
    (hy : y=(2*x+k+1)%10+3+(2*x+k+e)/10)
    (hc : (y+g)/10=1) :
    SecondSupport x k y g := by
  have hx : x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 ∨ x=7 := by omega
  have hkc : k=0 ∨ k=1 := by omega
  have hec : e=0 ∨ e=1 := by omega
  have hgc : g=0 ∨ g=1 := by omega
  subst y
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;>
  rcases hkc with rfl|rfl <;>
  rcases hec with rfl|rfl <;>
  rcases hgc with rfl|rfl <;> simp_all [SecondSupport]

/-- Both following carries refer to the actual C and Z suffixes. -/
theorem phase23_second_seven_bound_support
    (C E Z : List Nat) (hC : bounded C) (hE : bounded E) (hZ : bounded Z)
    (hhead : C.headD 0=6) (hx2 : 2≤C.tail.headD 0)
    (hx7 : C.tail.headD 0≤7)
    (hEform : E=N152CarrySeparation.NeutralRunInverse.aligned C 1 1)
    (hmap : phase24Prefix E=Z++[4])
    (hztail : exitCarry Z.tail.reverse 0=1) :
    SecondSupport (C.tail.headD 0) (exitCarry C.tail.tail.reverse 1)
      (Z.tail.headD 0) (exitCarry Z.tail.tail.reverse 0) := by
  cases C with
  | nil =>
    change (0:Nat)=6 at hhead
    omega
  | cons c T =>
    have hc : c=6 := by simpa only [List.headD_cons] using hhead
    subst c
    cases T with
    | nil =>
      change 2≤(0:Nat) at hx2
      omega
    | cons x X =>
      change 2≤x at hx2
      change x≤7 at hx7
      have hX : bounded X := by
        intro t ht
        exact hC t (List.mem_cons_of_mem 6 (List.mem_cons_of_mem x ht))
      let k := exitCarry X.reverse 1
      have hk : k≤1 := exit_bound X.reverse 1 (by decide)
        (fun t ht => hX t (List.mem_reverse.mp ht))
      have hqx : (x+k)/10=0 := Nat.div_eq_of_lt (by omega)
      have hxm : x%10=x := Nat.mod_eq_of_lt (by omega)
      have hxkm : (x+k)%10=x+k := Nat.mod_eq_of_lt (by omega)
      have hxq : x/10=0 := Nat.div_eq_of_lt (by omega)
      have hxtail : exitCarry (x::X).reverse 1=0 := by
        simpa only [List.reverse_cons,exit_append,exitCarry,k] using hqx
      let t := 2*x+k
      let R := N152CarrySeparation.NeutralRunInverse.aligned X 0 1
      have hEword : E=13::t::R := by
        have hs : x+(x+k)=2*x+k := by omega
        rw [hEform,aligned_cons,aligned_cons]
        simp only [hxtail,hxq,hxm,k,hxkm,hs,t,R,Nat.add_zero,
          Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
      have ht15 : t≤15 := by dsimp only [t]; omega
      have hR : bounded R := by
        intro z hz
        exact hE z (by rw [hEword]; simp [hz])
      let e := exitCarry R.reverse 0
      have he : e≤1 := exit_bound R.reverse 0 (by decide)
        (fun z hz => hR z (List.mem_reverse.mp hz))
      have htr : exitCarry (t::R).reverse 0=(t+e)/10 := by
        simp only [List.reverse_cons,exit_append,exitCarry,e]
      have htq : (t+e)/10≤1 := by omega
      have htmod : (13+(t+e)/10)%10=3+(t+e)/10 := by omega
      cases Z with
      | nil =>
        change (0:Nat)=1 at hztail
        omega
      | cons z Y1 =>
        cases Y1 with
        | nil =>
          change (0:Nat)=1 at hztail
          omega
        | cons y Y =>
          have hY : bounded Y := by
            intro v hv
            exact hZ v (List.mem_cons_of_mem z (List.mem_cons_of_mem y hv))
          let g := exitCarry Y.reverse 0
          have hg : g≤1 := exit_bound Y.reverse 0 (by decide)
            (fun v hv => hY v (List.mem_reverse.mp hv))
          have hyc : (y+g)/10=1 := by
            simpa only [List.tail_cons,List.reverse_cons,exit_append,exitCarry,g]
              using hztail
          have hhi := ffba_twelve_nine_nine_reverse_digits_cons 13 (t::R) 0
          have hy : y=(2*x+k+1)%10+3+(2*x+k+e)/10 := by
            have hh := congrArg (fun W : List Nat => W.tail.headD 0) hmap
            rw [hEword] at hh
            have hraw : (t+1)%10+(13+exitCarry (t::R).reverse 0)%10=y := by
              simpa only [phase24Prefix,hhi,digits,List.cons_append,
                List.zipWith_cons_cons,List.tail_cons,List.headD_cons,Nat.add_zero,
                Nat.reduceAdd,Nat.reduceDiv] using hh
            rw [htr,htmod] at hraw
            simpa only [t,Nat.add_assoc] using hraw.symm
          have hs := second_scalar x k e g y hx2 hx7 hk he hg hy hyc
          simpa only [List.tail_cons,List.headD_cons,k,g] using hs

/-- No new B witness is selected when adding the actual phase25 outlet. -/
theorem returning_nine_nine_second_support
    (Q : Nat → List Nat) (V B : List Nat)
    (htrace : PhaseFifteenNineteenHeadTrace Q V B)
    (hlater : PhaseFifteenTwelveOneSecondTrace Q B)
    (h12 : B.headD 0=12) (h9 : B.tail.headD 0=9)
    (h99 : B.tail.tail.headD 0=9)
    (hport : exitCarry B.tail.tail.tail.reverse 1=1)
    (h23 : PhaseTwentyThreeTwentySevenTrace Q (Q 23))
    (h25tail : exitCarry (Q 25).tail.reverse 0=1) :
    PhaseFifteenNineteenHeadTrace Q V B ∧
      PhaseFifteenTwelveOneSecondTrace Q B ∧
      PhaseTwentyThreeTwentySevenTrace Q (Q 23) ∧
      SecondSupport ((Q 23).tail.headD 0) (exitCarry (Q 23).tail.tail.reverse 1)
        ((Q 25).tail.headD 0) (exitCarry (Q 25).tail.tail.reverse 0) := by
  have ht := PhaseNineteenThirdFour.returning_nine_nine_third_four
    Q V B htrace hlater h12 h9 h99 hport
  obtain ⟨_,_,_,_,_,_,hx2,hx7⟩ := ht
  have hb := PhaseFifteenTwelveNineNineLater.returning_twelve_nine_nine_later
    Q V B htrace hlater h12 h9 h99 hport
  have hhead := hb.2.2.2.2.2.2.2.2.2
  have hcopy := h23
  rcases hcopy with ⟨hC,_,_,_,_,hEform,hE,hmap,hZ,_⟩
  exact ⟨htrace,hlater,h23,phase23_second_seven_bound_support
    (Q 23) (Q 24) (Q 25) hC hE hZ hhead hx2 hx7 hEform hmap h25tail⟩

end PhaseTwentyThreeNineNineSecond
#print axioms PhaseTwentyThreeNineNineSecond.phase23_second_seven_bound_support
#print axioms PhaseTwentyThreeNineNineSecond.returning_nine_nine_second_support
end UniformCapLeftTailDynamics
