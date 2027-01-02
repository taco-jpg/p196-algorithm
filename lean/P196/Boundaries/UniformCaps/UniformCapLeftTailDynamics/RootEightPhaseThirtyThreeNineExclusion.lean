import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseThirtyOneHeadPhysical
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFifteenTwelveNineNineLater

/-! The actual reverse tails in the complete phase33--36 maps exclude
phase33 head9. No earlier existential word is changed or introduced. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseThirtyTwoPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseThirtyThreeNineExclusion

private theorem aligned_high_tail_cell_bound
    (b c : Nat) (hb : b≤18) (hc : c≤1) (hbc : (b+c)/10=1) :
    b%10+(b+c)%10≤17 := by
  by_cases hb9 : b=9
  · have hc1 : c=1 := by omega
    simpa only [hb9,hc1,Nat.reduceAdd,Nat.reduceMod] using
      (show (9:Nat)≤17 by decide)
  · have hb10 : 10≤b := by omega
    have hm0 : b%10=b-10 := by omega
    have hm1 : (b+c)%10=b+c-10 := by omega
    rw [hm0,hm1]
    omega

/-- The full terminal10 map rules out the singleton before the next cell
is selected. Every carry below is a scan of the same input or output word. -/
theorem phase34_nine_reverse_tails_impossible
    (T D E : List Nat)
    (hT : bounded T) (hD : bounded D) (hE : bounded E)
    (hTr : exitCarry T.reverse 1=1)
    (hDword : D=N152CarrySeparation.NeutralRunInverse.aligned (9::T) 0 1)
    (hDr : exitCarry D.tail.reverse 1=1)
    (hmap : phase34Prefix D=E++[10])
    (hEr : exitCarry E.tail.reverse 1=1) : False := by
  cases T with
  | nil =>
    have hl := congrArg (fun X : List Nat => X.getLastD 0) hmap
    rw [hDword] at hl
    simp [N152CarrySeparation.NeutralRunInverse.aligned,
      phase34Prefix,digits,exitCarry,List.getLastD_concat] at hl
  | cons b S =>
    have hb : b≤18 := hT b List.mem_cons_self
    have hS : bounded S := by
      intro x hx
      exact hT x (List.mem_cons_of_mem b hx)
    let c := exitCarry S.reverse 1
    have hc : c≤1 := exit_bound S.reverse 1 (by decide)
      (fun x hx => hS x (List.mem_reverse.mp hx))
    have hbc : (b+c)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,c] using hTr
    let u := b%10+(b+c)%10
    let L := N152CarrySeparation.NeutralRunInverse.aligned S (b/10) 1
    have hu17 : u≤17 := aligned_high_tail_cell_bound b c hb hc hbc
    have hDform : D=9::u::L := by
      rw [hDword,aligned_cons,aligned_cons]
      simp only [hTr,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,u,c,L]
    have hL : bounded L := by
      intro x hx
      apply hD x
      rw [hDform]
      exact List.mem_cons_of_mem 9 (List.mem_cons_of_mem u hx)
    let r := exitCarry L.reverse 1
    have hr : r≤1 := exit_bound L.reverse 1 (by decide)
      (fun x hx => hL x (List.mem_reverse.mp hx))
    have hcarry : (u+r)/10=1 := by
      rw [hDform] at hDr
      simpa only [List.tail_cons,List.reverse_cons,exit_append,exitCarry,r] using hDr
    have hu9 : 9≤u := by omega
    have hud : (u+1)/10=1 := by omega
    have hum : (u+1)%10=u-9 := by omega
    have htail : exitCarry (u::L).reverse 1=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,r] using hcarry
    have hwhole : exitCarry (9::u::L).reverse 1=1 := by
      rw [List.reverse_cons,exit_append]
      change (9+exitCarry (u::L).reverse 1)/10=1
      rw [htail]
    have hlo : digits (9::u::L) 1=0::(u-9)::digits L 1 := by
      change 0::((u+1)%10)::digits L ((u+1)/10)=0::(u-9)::digits L 1
      rw [hum,hud]
    have helo : exitCarry (9::u::L) 1=exitCarry L 1 := by
      change exitCarry L ((u+1)/10)=exitCarry L 1
      rw [hud]
    have hhi : (digits (9::u::L).reverse 1).reverse=
        0::((u+r)%10)::(digits L.reverse 1).reverse := by
      have h9 := ffba_twelve_nine_nine_reverse_digits_cons 9 (u::L) 1
      have hu := ffba_twelve_nine_nine_reverse_digits_cons u L 1
      rw [hu,htail] at h9
      simpa only [Nat.reduceAdd,Nat.reduceMod,r] using h9
    let R := List.zipWith (·+·) (digits L 1++[4+exitCarry L 1])
      (((u+r)%10)::(digits L.reverse 1).reverse)
    have hf : phase34Prefix (9::u::L)=2::(u-9)::R := by
      simp only [phase34Prefix,hlo,helo,hhi,hwhole,Nat.reduceAdd,
        Nat.add_zero,List.cons_append,List.zipWith_cons_cons,R,r]
    have hcut : 2::(u-9)::R=E++[10] := by
      rw [hDform] at hmap
      exact hf.symm.trans hmap
    have hlen := congrArg (fun X : List Nat => X.length) hcut
    have hRlen : R.length=L.length+1 := by
      simp [R,digits_length]
    cases E with
    | nil =>
      simp only [List.length_cons,List.length_nil,List.length_append] at hlen
      omega
    | cons a E1 =>
      cases E1 with
      | nil =>
        simp only [List.length_cons,List.length_nil,List.length_append] at hlen
        omega
      | cons d W =>
        have heq : 2=a ∧ u-9=d ∧ R=W++[10] := by
          simpa only [List.cons_append,List.cons.injEq] using hcut
        have hd : d=u-9 := heq.2.1.symm
        have hW : bounded W := by
          intro x hx
          exact hE x (List.mem_cons_of_mem a (List.mem_cons_of_mem d hx))
        have hg : exitCarry W.reverse 1≤1 := exit_bound W.reverse 1 (by decide)
          (fun x hx => hW x (List.mem_reverse.mp hx))
        have hzero : (d+exitCarry W.reverse 1)/10=0 :=
          Nat.div_eq_of_lt (by omega)
        have hone : (d+exitCarry W.reverse 1)/10=1 := by
          simpa only [List.tail_cons,List.reverse_cons,exit_append,exitCarry] using hEr
        omega

/-- This statement uses the actual phase33, phase34 and phase35 words
already contained in the same complete phase31--38 trace. -/
theorem phase31_trace_phase33_head_ne_nine
    (Q : Nat → List Nat) (htrace : PhaseThirtyOneThirtyEightTrace Q) :
    (Q 33).headD 0≠9 := by
  intro h9
  obtain ⟨hheads,hDtail⟩ := phase31_thirty_eight_head_states Q htrace
  have hthree : exitCarry (Q 33).tail.reverse 1=1 ∧
      (Q 35).headD 0=2 ∧ exitCarry (Q 35).tail.reverse 1=1 := by
    have hs := hheads
    rw [h9] at hs
    simpa [PhaseThirtyThreeHeadState] using hs
  obtain ⟨_,_,_,_,_,_,h33,hrow34,_,_,h34,hm34,h35,_⟩ := htrace
  cases hQ33 : Q 33 with
  | nil =>
    have hz : (0:Nat)=9 := by
      simpa only [hQ33,List.headD_nil] using h9
    omega
  | cons a T =>
    have ha : a=9 := by
      simpa only [hQ33,List.headD_cons] using h9
    subst a
    have hT : bounded T := by
      intro x hx
      apply h33 x
      rw [hQ33]
      exact List.mem_cons_of_mem 9 hx
    have hTr : exitCarry T.reverse 1=1 := by
      simpa only [hQ33,List.tail_cons] using hthree.1
    have hDword : Q 34=N152CarrySeparation.NeutralRunInverse.aligned (9::T) 0 1 := by
      simpa only [hQ33] using hrow34
    exact phase34_nine_reverse_tails_impossible T (Q 34) (Q 35)
      hT h34 h35 hTr hDword (hDtail h9) hm34 hthree.2.2

/-- Retain the complete same-Q trace and both accepted head-state
conclusions, then append the phase33 head9 and phase31 head2 exclusions. -/
theorem returning_phase33_head_ne_nine
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) :
    PhaseThirtyOneThirtyEightTrace Q ∧
      (PhaseThirtyThreeHeadState ((Q 33).headD 0) (exitCarry (Q 33).tail.reverse 1)
        ((Q 35).headD 0) (exitCarry (Q 35).tail.reverse 1) ∧
        ((Q 33).headD 0=9 → exitCarry (Q 34).tail.reverse 1=1)) ∧
      (Q 31≠[] ∧ PhaseThirtyOneHeadState ((Q 31).headD 0)
        (exitCarry (Q 31).tail.reverse 0) ((Q 33).headD 0)) ∧
      (Q 33).headD 0≠9 ∧ (Q 31).headD 0≠2 := by
  have htrace := returning_phase31_thirty_eight_trace Q h
  have hheads := phase31_thirty_eight_head_states Q htrace
  have hfirst := phase31_thirty_eight_first_head_states Q htrace hheads.1
  have hnine := phase31_trace_phase33_head_ne_nine Q htrace
  have htwo : (Q 31).headD 0≠2 := by
    intro h2
    have hs := hfirst.2
    rw [h2] at hs
    have hp : exitCarry (Q 31).tail.reverse 0=1 ∧ (Q 33).headD 0=9 := by
      simpa [PhaseThirtyOneHeadState] using hs
    exact hnine hp.2
  exact ⟨htrace,hheads,hfirst,hnine,htwo⟩

#print axioms phase34_nine_reverse_tails_impossible
#print axioms phase31_trace_phase33_head_ne_nine
#print axioms returning_phase33_head_ne_nine
end PhaseThirtyThreeNineExclusion
end UniformCapLeftTailDynamics
