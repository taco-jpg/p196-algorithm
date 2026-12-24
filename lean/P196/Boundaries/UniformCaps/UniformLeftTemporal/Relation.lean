import P196.Boundaries.UniformCaps.UniformLeftTemporal.SecondTail
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.Basic
import P196.Boundaries.UniformCaps.UniformLeftTailTemporal.Countermodel
import P196.Boundaries.UniformCaps.UniformCapGluing.LeftTail

/-! Faithful extraction of the two-tail necessary relation. Existing
one-tail equations are imported from the earlier ffba608bf883 result.
The third source cell and inward carry remain actual physical data. -/
namespace N76UniformLeftTemporal
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformLeftTailTemporal
open UniformCapLeftTailDynamics
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

private theorem border_of_residue (u x a : Nat)
    (hu : N76UniformCapGluing.LeftTail.Six u)
    (hx : x≤18) (ha : a≤1) (hm : x%9=u%9) (hne : x≠9) :
    2*((u+u/10)%10)=(u+(x+a)/10)%10+(x+u/10)%10 := by
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl <;> omega

/-- A complete actual synthetic left edge with at least three source cap
cells satisfies precisely the two-tail relaxation. No converse is asserted:
the relaxed third cell and carry are not required to fit one finite prefix. -/
theorem accepted_two_tail_relation (f : CapFrame) (H m : Bool)
    (P Z : List Nat) (u w z x z' x' : Nat)
    (hf : Shape f) (hu : N76UniformCapGluing.LeftTail.Six u)
    (hH : f.highLeft0.length=if H then 1 else 0)
    (hM : f.targetLeft.length=if m then 1 else 0)
    (hcap : Accept (leftFrame f (u/10) ((u+u/10)%10)
        (((u+u/10)%10)+((u+u/10)%10)))
      (P++[w,z,x,u,u])
      (Z++[z',x',((u+u/10)%10)+((u+u/10)%10),
        ((u+u/10)%10)+((u+u/10)%10)])) :
    TwoTailStep H m u z x w (exitCarry P f.lowIn) z' x' := by
  let c := u/10
  let d := (u+c)%10
  have hu18 : u≤18 := by rcases hu with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hc : c≤1 := by dsimp [c]; omega
  have hr : ∀ b, b≤1 → (u+b)/10=c := by
    intro b hb
    dsimp [c]
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  have hd : (u+c)%10=d := rfl
  have hw : w≤18 := hcap.1 w (by simp)
  have hz : z≤18 := hcap.1 z (by simp)
  have hx : x≤18 := hcap.1 x (by simp)
  have hp : bounded P := by
    intro a ha
    exact hcap.1 a (List.mem_append_left _ ha)
  have hk := exit_bound P f.lowIn hf.lowIn hp
  let Q := P++[w,z]
  have hqfull : bounded (Q++[x,u,u]) := by
    simpa only [Q,List.append_assoc,List.cons_append,List.nil_append] using hcap.1
  have hq : bounded Q := fun a ha => hqfull a (List.mem_append_left _ ha)
  have hkq := exit_bound Q f.lowIn hf.lowIn hq
  have hexQ : exitCarry Q f.lowIn=(z+(w+exitCarry P f.lowIn)/10)/10 := by
    simp only [Q,exit_append,exitCarry]
  let A := if exitCarry (Q++[x,u,u]).reverse c=0 then f.highLeft0 else f.highLeft1
  have hAlen : A.length=f.highLeft0.length := by
    dsimp [A]
    split
    · rfl
    · exact hf.highLeft
  have hAH : A.length=if H then 1 else 0 := hAlen.trans hH
  have hwin : window (Q++[x,u,u]) f.lowIn c [d] A
      (List.replicate f.highRight0.length d) =
      f.targetLeft ++ (Z++[z',x',d+d,d+d]) ++ List.replicate f.targetRight.length (d+d) := by
    simpa only [frameWindow,leftFrame,ite_self,A,c,d,Q,List.append_assoc,
      List.cons_append,List.nil_append] using hcap.2.2.1
  have hhead (p : Nat) : (digits Q.reverse ((x+c)/10)++[p]).headD 0=
      (z+(x+c)/10)%10 := by
    simp only [Q,List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
      List.singleton_append,List.cons_append,digits,List.headD_cons]
  have hfirst :
      (if m then x' else d+d) = (u+(x+exitCarry Q f.lowIn)/10)%10+
        (if H then (x+c)%10 else d) ∧
      (m=false → x'=(x+exitCarry Q f.lowIn)%10+
        (if H then (z+(x+c)/10)%10 else (x+c)%10)) := by
    have hs := hf.highSum
    have ht := hf.targetSum
    cases H <;> cases m
    · have hA : A=[] := List.length_eq_zero_iff.mp hAH
      have hL : f.targetLeft=[] := List.length_eq_zero_iff.mp hM
      have hR : f.highRight0.length=1 := by simp only [Bool.false_eq_true,if_false] at hH; omega
      have hT : f.targetRight.length=1 := by simp only [Bool.false_eq_true,if_false] at hM; omega
      have hw' : window (Q++[x,u,u]) f.lowIn c [d] [] [d] =
          (Z++[z'])++[x',d+d,d+d,d+d] := by
        simpa only [hA,hL,hR,hT,List.replicate_succ,List.replicate_zero,
          List.nil_append,List.cons_append,List.append_nil,List.append_assoc] using hwin
      have hb := unshifted_stationary_tail Q (Z++[z']) u x f.lowIn c d x'
        hx hf.lowIn hc hq hr hd hw'
      have hb' := N76UniformCapGluing.LeftTail.unshifted_left_tail Q (Z++[z',x'])
        u x f.lowIn hu hx hf.lowIn hq
        (by simpa only [c,d,List.replicate_succ,List.replicate_zero,List.cons_append,
          List.nil_append,List.append_nil,List.append_assoc,Nat.two_mul] using hw')
      refine ⟨?_,fun _ => hb⟩
      change d+d=(u+(x+exitCarry Q f.lowIn)/10)%10+d
      rw [hb']
    · have hA : A=[] := List.length_eq_zero_iff.mp hAH
      obtain ⟨q,hL⟩ := List.length_eq_one_iff.mp hM
      have hR : f.highRight0.length=1 := by simp only [Bool.false_eq_true,if_false] at hH; omega
      have hT : f.targetRight.length=0 := by simp only [if_true] at hM; omega
      have hw' : window (Q++[x,u,u]) f.lowIn c [d] [] [d] =
          q::((Z++[z'])++[x',d+d,d+d]) := by
        simpa only [hA,hL,hR,hT,List.replicate_succ,List.replicate_zero,
          List.nil_append,List.cons_append,List.append_nil,List.append_assoc] using hwin
      exact ⟨unshifted_moving_tail Q (Z++[z']) u x f.lowIn c d q x'
        hx hf.lowIn hc hq hr hd hw',by simp⟩
    · obtain ⟨p,hA⟩ := List.length_eq_one_iff.mp hAH
      have hL : f.targetLeft=[] := List.length_eq_zero_iff.mp hM
      have hR : f.highRight0.length=0 := by simp only [if_true] at hH; omega
      have hT : f.targetRight.length=1 := by simp only [Bool.false_eq_true,if_false] at hM; omega
      have hw' : window (Q++[x,u,u]) f.lowIn c [d] [p] [] =
          (Z++[z'])++[x',d+d,d+d,d+d] := by
        simpa only [hA,hL,hR,hT,List.replicate_succ,List.replicate_zero,
          List.nil_append,List.cons_append,List.append_nil,List.append_assoc] using hwin
      have hb := shifted_stationary_tail Q (Z++[z']) u x f.lowIn c d p x'
        hx hf.lowIn hc hq hr hd hw'
      rw [hhead p] at hb
      have hb' := N76UniformCapGluing.LeftTail.shifted_left_tail Q (Z++[z',x'])
        u x f.lowIn p hu hx hf.lowIn hq
        (by simpa only [c,d,List.replicate_succ,List.replicate_zero,List.cons_append,
          List.nil_append,List.append_nil,List.append_assoc,Nat.two_mul] using hw')
      refine ⟨?_,fun _ => hb⟩
      change d+d=(u+(x+exitCarry Q f.lowIn)/10)%10+(x+c)%10
      have hres := hb'.1
      have hne := hb'.2.1
      simpa only [c,d,Nat.two_mul] using
        border_of_residue u x (exitCarry Q f.lowIn) hu hx hkq hres hne
    · obtain ⟨p,hA⟩ := List.length_eq_one_iff.mp hAH
      obtain ⟨q,hL⟩ := List.length_eq_one_iff.mp hM
      have hR : f.highRight0.length=0 := by simp only [if_true] at hH; omega
      have hT : f.targetRight.length=0 := by simp only [if_true] at hM; omega
      have hw' : window (Q++[x,u,u]) f.lowIn c [d] [p] [] =
          q::((Z++[z'])++[x',d+d,d+d]) := by
        simpa only [hA,hL,hR,hT,List.replicate_succ,List.replicate_zero,
          List.nil_append,List.cons_append,List.append_nil,List.append_assoc] using hwin
      exact ⟨shifted_moving_tail Q (Z++[z']) u x f.lowIn c d p q x'
        hx hf.lowIn hc hq hr hd hw',by simp⟩
  rw [hexQ] at hfirst
  have hsecond := accepted_left_second_tail f H m P Z u c d w z x z' x'
    hf hu18 hr hd hH hM hcap
  dsimp only at hsecond
  have hx'b : x'≤18 := by
    cases m with
    | false =>
      have he := hfirst.2 rfl
      cases H <;> simp only [Bool.false_eq_true,if_false,if_true] at he <;> omega
    | true =>
      have he := hfirst.1
      have hdB : d≤9 := by dsimp [d]; omega
      cases H <;> simp only [Bool.false_eq_true,if_false,if_true] at he <;> omega
  have hz'b : z'≤18 := by
    cases H <;> cases m <;>
      simp only [Bool.false_eq_true,if_false,if_true] at hsecond <;> omega
  unfold TwoTailStep
  dsimp only
  exact ⟨hu18,hz,hx,hw,hk,hz'b,hx'b,hfirst.1,hfirst.2,hsecond⟩

#print axioms accepted_two_tail_relation
end N76UniformLeftTemporal
