import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyOneHeadPhysical
import P196.UniformCapLeftTailDynamics.RootEightPhaseFifteenTwelveNineNineLater

/-! The complete phase32 terminal16 map excludes the actual phase31
prefix8::9. The phase33 reverse-tail carry is supplied by the same trace. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseThirtyTwoPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseThirtyOneEightNineExclusion

/-- Retain the full input and terminal16 output. Empty and singleton
outputs are rejected before selecting the second output cell. -/
theorem phase32_seventeen_nine_reverse_tail_impossible
    (K E : List Nat) (hK : bounded K) (hE : bounded E)
    (hmap : phase32Prefix (17::9::K)=E++[16])
    (hEr : exitCarry E.tail.reverse 1=1) : False := by
  let r := exitCarry K.reverse 0
  let q := exitCarry (9::K).reverse 0
  have hq : q≤1 := exit_bound (9::K).reverse 0 (by decide) (by
    intro x hx
    have hx' : x∈9::K := List.mem_reverse.mp hx
    rcases List.mem_cons.mp hx' with h9|hmem
    · subst x
      decide
    · exact hK x hmem)
  have hwhole : exitCarry (17::9::K).reverse 0=1 := by
    rw [List.reverse_cons,exit_append]
    change (17+q)/10=1
    omega
  have hmod : (17+q)%10=7+q := by omega
  have hlo : digits (17::9::K) 1=8::0::digits K 1 := rfl
  have helo : exitCarry (17::9::K) 1=exitCarry K 1 := rfl
  have hhi : (digits (17::9::K).reverse 0).reverse=
      (7+q)::((9+r)%10)::(digits K.reverse 0).reverse := by
    have h17 := ffba_twelve_nine_nine_reverse_digits_cons 17 (9::K) 0
    have h9 := ffba_twelve_nine_nine_reverse_digits_cons 9 K 0
    rw [h9] at h17
    change (digits (17::9::K).reverse 0).reverse=
      (17+q)%10::((9+r)%10)::(digits K.reverse 0).reverse at h17
    rw [hmod] at h17
    exact h17
  let R := List.zipWith (·+·) (digits K 1++[8+exitCarry K 1])
    (((9+r)%10)::(digits K.reverse 0).reverse)
  have hf : phase32Prefix (17::9::K)=12::(7+q)::R := by
    simp only [phase32Prefix,hlo,helo,hhi,hwhole,Nat.reduceAdd,
      Nat.zero_add,List.cons_append,List.zipWith_cons_cons,R]
  have hcut : 12::(7+q)::R=E++[16] := hf.symm.trans hmap
  cases E with
  | nil =>
    have hh := congrArg (fun X : List Nat => X.headD 0) hcut
    simp only [List.nil_append,List.headD_cons] at hh
    omega
  | cons a E1 =>
    cases E1 with
    | nil =>
      have hh := congrArg (fun X : List Nat => X.tail.headD 0) hcut
      simp only [List.cons_append,List.nil_append,List.tail_cons,List.headD_cons] at hh
      omega
    | cons b W =>
      have heq : 12=a ∧ 7+q=b ∧ R=W++[16] := by
        simpa only [List.cons_append,List.cons.injEq] using hcut
      have hb : b≤8 := by omega
      have hW : bounded W := by
        intro x hx
        exact hE x (List.mem_cons_of_mem a (List.mem_cons_of_mem b hx))
      have hg : exitCarry W.reverse 1≤1 := exit_bound W.reverse 1 (by decide)
        (fun x hx => hW x (List.mem_reverse.mp hx))
      have hzero : (b+exitCarry W.reverse 1)/10=0 :=
        Nat.div_eq_of_lt (by omega)
      have hone : (b+exitCarry W.reverse 1)/10=1 := by
        simpa only [List.tail_cons,List.reverse_cons,exit_append,exitCarry] using hEr
      omega

/-- Both head-state suppliers and every complete map refer to this Q.
The proof does not replace an earlier existential word. -/
theorem phase31_trace_eight_second_ne_nine
    (Q : Nat → List Nat) (htrace : PhaseThirtyOneThirtyEightTrace Q)
    (h8 : (Q 31).headD 0=8) :
    (Q 31).tail.headD 0≠9 := by
  intro h9
  have hheads := phase31_thirty_eight_head_states Q htrace
  have hfirst := phase31_thirty_eight_first_head_states Q htrace hheads.1
  have hstate8 : exitCarry (Q 31).tail.reverse 0=1 ∧
      (Q 33).headD 0=12 := by
    have hs := hfirst.2
    rw [h8] at hs
    simpa [PhaseThirtyOneHeadState] using hs
  have hstate12 : exitCarry (Q 33).tail.reverse 1=1 ∧
      (Q 35).headD 0=7 ∧ exitCarry (Q 35).tail.reverse 1=0 := by
    have hs := hheads.1
    rw [hstate8.2] at hs
    simpa [PhaseThirtyThreeHeadState] using hs
  obtain ⟨h31,_,_,hrow32,h32,hm32,h33,_⟩ := htrace
  cases hQ31 : Q 31 with
  | nil =>
    have hz : (0:Nat)=8 := by
      simpa only [hQ31,List.headD_nil] using h8
    omega
  | cons a T =>
    have ha : a=8 := by
      simpa only [hQ31,List.headD_cons] using h8
    subst a
    cases T with
    | nil =>
      have hz : (0:Nat)=9 := by
        simpa only [hQ31,List.tail_cons,List.headD_nil] using h9
      omega
    | cons b S =>
      have hb : b=9 := by
        simpa only [hQ31,List.tail_cons,List.headD_cons] using h9
      subst b
      have hS : bounded S := by
        intro x hx
        apply h31 x
        rw [hQ31]
        exact List.mem_cons_of_mem 8 (List.mem_cons_of_mem 9 hx)
      have hc : exitCarry S.reverse 0≤1 := exit_bound S.reverse 0 (by decide)
        (fun x hx => hS x (List.mem_reverse.mp hx))
      have hTr : exitCarry (9::S).reverse 0=1 := by
        simpa only [hQ31,List.tail_cons] using hstate8.1
      have hcarry : (9+exitCarry S.reverse 0)/10=1 := by
        simpa only [List.reverse_cons,exit_append,exitCarry] using hTr
      have hSr : exitCarry S.reverse 0=1 := by omega
      let K := N152CarrySeparation.NeutralRunInverse.aligned S 0 0
      have hDword : Q 32=17::9::K := by
        rw [hrow32,hQ31,aligned_cons,aligned_cons]
        simp only [hTr,hSr,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,
          Nat.reduceDiv,K]
      have hK : bounded K := by
        intro x hx
        apply h32 x
        rw [hDword]
        exact List.mem_cons_of_mem 17 (List.mem_cons_of_mem 9 hx)
      have hmap : phase32Prefix (17::9::K)=Q 33++[16] := by
        simpa only [hDword] using hm32
      exact phase32_seventeen_nine_reverse_tail_impossible K (Q 33)
        hK h33 hmap hstate12.1

/-- Preserve the complete same-Q trace and the two accepted head-state
conclusions, then append the new phase31 second-cell restriction. -/
theorem returning_phase31_eight_second_ne_nine
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) :
    PhaseThirtyOneThirtyEightTrace Q ∧
      (PhaseThirtyThreeHeadState ((Q 33).headD 0) (exitCarry (Q 33).tail.reverse 1)
        ((Q 35).headD 0) (exitCarry (Q 35).tail.reverse 1) ∧
        ((Q 33).headD 0=9 → exitCarry (Q 34).tail.reverse 1=1)) ∧
      (Q 31≠[] ∧ PhaseThirtyOneHeadState ((Q 31).headD 0)
        (exitCarry (Q 31).tail.reverse 0) ((Q 33).headD 0)) ∧
      ((Q 31).headD 0=8 → (Q 31).tail.headD 0≠9) := by
  have htrace := returning_phase31_thirty_eight_trace Q h
  have hheads := phase31_thirty_eight_head_states Q htrace
  have hfirst := phase31_thirty_eight_first_head_states Q htrace hheads.1
  exact ⟨htrace,hheads,hfirst,phase31_trace_eight_second_ne_nine Q htrace⟩

#print axioms phase32_seventeen_nine_reverse_tail_impossible
#print axioms phase31_trace_eight_second_ne_nine
#print axioms returning_phase31_eight_second_ne_nine
end PhaseThirtyOneEightNineExclusion
end UniformCapLeftTailDynamics
