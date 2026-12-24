import Lean.PrivateName
import P196.NeutralNineCap.EightBulkFourThirteenOneTwo

/-! A zero root predecessor would force the phase5 one-two alternative.
The actual phase4/phase5 obstruction removes that possibility while
retaining the same original positive whole-clock returned family. -/
namespace NeutralNineCap.EightBulkFourThirteenNonzero

open N152CarrySeparation
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
open NeutralNineCap.EightBulkFourThirteenOneTwo
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "existingFourThirteenNonzeroRoute" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFourThirteenPredecessors
    `NeutralNineCap.EightBulkFourThirteenPredecessors.physical_route))

private theorem route_zero_forces_one (p : EightBulkFourThirteenArithmetic.Route)
    (ha : p.a=0) : p.w=1 := by
  have hc0 := p.c0_le
  have hj := p.j_le
  have hc1 := p.c1_le
  have hc2 := p.c2_le
  have hc3 := p.c3_le
  have hc4 := p.c4_le
  have hs := p.s_eq
  have ht := p.t_eq
  have hb := p.b_eq
  have hv := p.v_eq
  have hw := p.w_eq
  have hv18 := p.v_le
  have hd0 : (p.a+p.c0)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm0 : (p.a+p.j)%10=p.j := by
    simpa only [ha,Nat.zero_add] using
      (Nat.mod_eq_of_lt (show p.j<10 by omega))
  have hs4 : p.s=4 := by rw [hd0,hm0] at hs; omega
  have ht89 : p.t=8 ∨ p.t=9 := by omega
  have hopts := (EightBulkFourThirteenArithmetic.route_options p).2.1
  rcases ht89 with ht8|ht9
  · have hd2 : (p.t+p.c2)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm2 : (p.t+1)%10=9 := by rw [ht8] <;> rfl
    have hb9 : p.b=9 := by omega
    have hvv : p.v=18 := by omega
    have hd4 : (p.v+p.c4)/10=1 := by omega
    have hm4 : (p.v+1)%10=9 := by rw [hvv] <;> rfl
    have hw10 : p.w=10 := by omega
    rcases hopts with h0|h1|h5|h6 <;> omega
  · have hd2 : (p.t+p.c2)/10≤1 := by omega
    have hm2 : (p.t+1)%10=0 := by rw [ht9] <;> rfl
    have hb1 : p.b≤1 := by omega
    have hv3 : p.v≤3 := by omega
    have hd4 : (p.v+p.c4)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm4 : (p.v+1)%10=p.v+1 := Nat.mod_eq_of_lt (by omega)
    have hwlo : 1≤p.w := by omega
    have hwhi : p.w≤4 := by omega
    rcases hopts with h0|h1|h5|h6 <;> omega

theorem returning_full_four_thirteen_nonzero
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (a j : Nat) (hj : j≤1)
    (hroot : word 0++R 0=P++[a,4+9*j,1,1,4]) : a≠0 := by
  intro ha0
  obtain ⟨p,hpa,_,P5,_,hs5,_,_,_⟩ :=
    existingFourThirteenNonzeroRoute k R hk h P a j hj hroot
  have hpw : p.w=1 := route_zero_forces_one p (hpa.trans ha0)
  obtain ⟨_,Q5,w,hQ5,hw,_⟩ :=
    returning_full_four_thirteen_options k R hk h P a j hj hroot
  have he : (P5++[p.w])++[2]=(Q5++[w])++[2] := by
    simpa only [List.append_assoc,List.singleton_append] using hs5.symm.trans hQ5
  have hh := congrArg (fun L : List Nat => L.getLastD 0)
    (List.append_cancel_right he)
  have hsame : p.w=w := by simpa only [List.getLastD_concat] using hh
  rcases hw with h0|h5|h6 <;> omega

/-- All displayed alternatives are necessary conditions, not witnesses.
The previously possible root predecessor0 has been removed. -/
theorem returning_full_four_thirteen_refined_options
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (a j : Nat) (hj : j≤1)
    (hroot : word 0++R 0=P++[a,4+9*j,1,1,4]) :
    ((1≤a ∧ a≤3) ∨ (10≤a ∧ a≤12) ∨ (j=1 ∧ a=9)) ∧
    ∃ P5 w, word 5++R 5=P5++[w,2] ∧
      ((w=0 ∧ exitCarry P5 0=1) ∨
       (w=5 ∧ exitCarry P5 0=0) ∨ (w=6 ∧ exitCarry P5 0=0)) ∧
      ∃ P7 g, word 7++R 7=P7++[g] ∧
        exitCarry P7 (lowInAt 0 7)=0 ∧ (g=5 ∨ g=7) := by
  have hopt := returning_full_four_thirteen_options k R hk h P a j hj hroot
  have hne := returning_full_four_thirteen_nonzero k R hk h P a j hj hroot
  refine ⟨?_,hopt.2⟩
  rcases hopt.1 with hlo|hhi|h9
  · exact Or.inl ⟨by omega,hlo⟩
  · exact Or.inr (Or.inl hhi)
  · exact Or.inr (Or.inr h9)

theorem returning_cap_four_thirteen_refined_options
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (a j : Nat) (hj : j≤1)
    (hroot : R 0=P++[a,4+9*j,1,1,4]) :
    ((1≤a ∧ a≤3) ∨ (10≤a ∧ a≤12) ∨ (j=1 ∧ a=9)) ∧
    ∃ P5 w, word 5++R 5=P5++[w,2] ∧
      ((w=0 ∧ exitCarry P5 0=1) ∨
       (w=5 ∧ exitCarry P5 0=0) ∨ (w=6 ∧ exitCarry P5 0=0)) ∧
      ∃ P7 g, word 7++R 7=P7++[g] ∧
        exitCarry P7 (lowInAt 0 7)=0 ∧ (g=5 ∨ g=7) := by
  apply returning_full_four_thirteen_refined_options k R hk h (word 0++P) a j hj
  rw [hroot,List.append_assoc]

#print axioms returning_full_four_thirteen_nonzero
#print axioms returning_full_four_thirteen_refined_options
#print axioms returning_cap_four_thirteen_refined_options
end NeutralNineCap.EightBulkFourThirteenNonzero
