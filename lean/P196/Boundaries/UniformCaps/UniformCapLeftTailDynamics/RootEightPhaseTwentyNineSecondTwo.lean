import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseTwentySevenNineNineSecond

/-! A reusable same-word obstruction at the phase29 head10 tail.
The complete phase30 consumed6 map and its terminal are retained.
Only already accepted source APIs are imported; own native checks are pending. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseTwentyEightPrefix PhaseTwentySevenNineNineSecond
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseTwentyNineSecondTwo

/-- The actual tail reverse inlet1/outlet0 forces the aligned first cell0.
If its source second cell were2, the following complete phase30 output
would have head5 or6, outside the accepted phase31 head set.
The remaining suffix may be empty; its true inlet1 is retained. -/
theorem phase29_ten_second_ne_two
    (A D Z : List Nat) (hA : bounded A) (hD : bounded D)
    (hhead : A.headD 0=10) (htail : exitCarry A.tail.reverse 1=0)
    (hDform : D=N152CarrySeparation.NeutralRunInverse.aligned A 0 1)
    (hmap : phase30Prefix D=6::Z) (hZhead : Head31Set (Z.headD 0)) :
    A.tail.headD 0≠2 := by
  intro htwo
  cases A with
  | nil =>
    change (0:Nat)=10 at hhead
    omega
  | cons a T =>
    have ha : a=10 := by simpa only [List.headD_cons] using hhead
    subst a
    cases T with
    | nil =>
      change (1:Nat)=0 at htail
      omega
    | cons v V =>
      have hv : v=2 := by
        simpa only [List.tail_cons,List.headD_cons] using htwo
      subst v
      have hV : bounded V := by
        intro x hx
        exact hA x (List.mem_cons_of_mem 10 (List.mem_cons_of_mem 2 hx))
      let c := exitCarry V.reverse 1
      have hc : c≤1 := exit_bound V.reverse 1 (by decide)
        (fun x hx => hV x (List.mem_reverse.mp hx))
      have hwhole : exitCarry (2::V).reverse 1=0 := by
        simpa only [List.tail_cons] using htail
      let M := N152CarrySeparation.NeutralRunInverse.aligned V 0 1
      have hsmall : 2+exitCarry V.reverse 1<10 := by
        change 2+c<10
        omega
      have hmod : (2+exitCarry V.reverse 1)%10=2+exitCarry V.reverse 1 :=
        Nat.mod_eq_of_lt hsmall
      have hsum : 3+(2+exitCarry V.reverse 1)=5+exitCarry V.reverse 1 := by omega
      have hDword : D=0::(5+c)::M := by
        simpa only [aligned_cons,hwhole,Nat.add_zero,Nat.reduceAdd,
          Nat.reduceMod,Nat.reduceDiv,hmod,hsum,c,M] using hDform
      have hM : bounded M := by
        intro x hx
        apply hD x
        rw [hDword]
        exact List.mem_cons_of_mem 0 (List.mem_cons_of_mem (5+c) hx)
      let q := exitCarry M.reverse 0
      have hq : q≤1 := exit_bound M.reverse 0 (by decide)
        (fun x hx => hM x (List.mem_reverse.mp hx))
      have hsm : (5+c)%10=5+c := Nat.mod_eq_of_lt (by omega)
      have hquot : (5+c+q)/10=0 := Nat.div_eq_of_lt (by omega)
      have hsr : exitCarry ((5+c)::M).reverse 0=0 := by
        simpa only [List.reverse_cons,exit_append,exitCarry,q] using hquot
      have hhi := ffba_twelve_nine_nine_reverse_digits_cons 0 ((5+c)::M) 0
      have hz : Z.headD 0=5+c := by
        have hh := congrArg (fun W : List Nat => W.tail.headD 0) hmap
        rw [hDword] at hh
        have hh' : 5+c=Z.headD 0 := by
          simpa only [phase30Prefix,hhi,digits,List.cons_append,
            List.zipWith_cons_cons,List.tail_cons,List.headD_cons,hsm,hsr,
            Nat.add_zero,Nat.zero_add,Nat.reduceAdd,Nat.reduceDiv,
            Nat.reduceMod] using hh
        exact hh'.symm
      simp only [Head31Set] at hZhead
      omega

end PhaseTwentyNineSecondTwo

/-- The original phase12 cut supplies complete later words on the same Q.
Its auxiliary B witness is used only to obtain these Q-only traces.
Return the complete phase27--31 trace, actual ports and consumed6 equation
together with the new second-cell exclusion. -/
theorem returning_phase12_two_phase29_second_ne_two
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2]) :
    PhaseTwentySevenThirtyOneTrace Q (Q 27) ∧
      PhaseThirtyOneHeadState ((Q 31).headD 0)
        (exitCarry (Q 31).tail.reverse 0) ((Q 33).headD 0) ∧
      (Q 29).headD 0=10 ∧ exitCarry (Q 29).tail.reverse 1=0 ∧
      Q 30=N152CarrySeparation.NeutralRunInverse.aligned (Q 29) 0 1 ∧
      phase30Prefix (Q 30)=6::Q 31 ∧ (Q 29).tail.headD 0≠2 := by
  obtain ⟨B0,_,_,_,_,_,_,_,_,_,h27,_,_,_,_,_,hs31,h29ten,_,_,_⟩ :=
    returning_phase12_two_phase29_ten_trace Q h P hrow12
  have ht27 := h27
  rcases ht27 with ⟨_,_,_,_,_,_,_,hA,h30form,_,_,hD,hm30,_,hcases⟩
  have h29tail : exitCarry (Q 29).tail.reverse 1=0 := by
    rcases hcases with ⟨h9,_,_⟩|⟨_,hzero⟩|⟨h14,_,_⟩
    · have hh : (10:Nat)=9 := h29ten.symm.trans h9
      omega
    · exact hzero
    · have hh : (10:Nat)=14 := h29ten.symm.trans h14
      omega
  have h31head : Head31Set ((Q 31).headD 0) :=
    nine_nine_late_head31_support _ _ _ hs31
  have hnew := PhaseTwentyNineSecondTwo.phase29_ten_second_ne_two
    (Q 29) (Q 30) (Q 31) hA hD h29ten h29tail h30form hm30 h31head
  exact ⟨h27,hs31,h29ten,h29tail,h30form,hm30,hnew⟩

#print axioms PhaseTwentyNineSecondTwo.phase29_ten_second_ne_two
#print axioms returning_phase12_two_phase29_second_ne_two
end UniformCapLeftTailDynamics
