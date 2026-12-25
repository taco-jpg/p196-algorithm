import P196.UniformCapLeftTailDynamics.RootEightPhaseElevenEnds

/-! Pull the actual phase13 head6/second14 branch through the SAME
phase11 word and phase12 full image. No free reverse carry is chosen. -/
namespace UniformCapLeftTailDynamics.PhaseTwelveSixFourteen
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseTenFourteenPrefix PhaseTwelvePrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem second_four_quotient_forces_nine (r q : Nat)
    (hr : r≤18) (hq : q≤1) (heq : r%10+(4+q)=14) : r=9 := by
  have hmod : r%10<10 := Nat.mod_lt r (by decide)
  omega

private theorem first_form (u : Nat) (R : List Nat) :
    (phase12Prefix (u::R)).headD 0=
      u%10+(2+(u+exitCarry R.reverse 0)/10) := by
  simp only [phase12Prefix,digits,List.cons_append,
    List.zipWith_cons_cons,List.headD_cons,List.reverse_cons,
    exit_append,exitCarry,Nat.add_zero]

private theorem second_form (u r : Nat) (D : List Nat) :
    (phase12Prefix (u::r::D)).tail.headD 0=
      (r+u/10)%10+(u+exitCarry (r::D).reverse 0)%10 := by
  have hhi : (digits (u::r::D).reverse 0).reverse=
      (u+exitCarry (r::D).reverse 0)%10::
        (digits (r::D).reverse 0).reverse := by
    simp only [List.reverse_cons,digits_append,digits,
      List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append]
  simp only [phase12Prefix,hhi,digits,List.cons_append,
    List.zipWith_cons_cons,List.tail_cons,List.headD_cons,Nat.add_zero]

theorem phase12_six_fourteen_predecessor
    (S : List Nat) (hS : bounded S)
    (hSr : exitCarry S.reverse 1=1)
    (hU : bounded (N152CarrySeparation.NeutralRunInverse.aligned S 1 1))
    (hhead : (phase12Prefix
      (N152CarrySeparation.NeutralRunInverse.aligned S 1 1)).headD 0=6)
    (hsecond : (phase12Prefix
      (N152CarrySeparation.NeutralRunInverse.aligned S 1 1)).tail.headD 0=14) :
    ∃ T : List Nat, bounded T ∧ S=11::14::T ∧
      exitCarry T.reverse 1=0 ∧
      exitCarry (N152CarrySeparation.NeutralRunInverse.aligned T 1 1).reverse 0=1 := by
  obtain ⟨A,hA,hcases⟩ := phase12_head_two_or_six_predecessor
    S hS hSr hU (Or.inr hhead)
  rcases hcases with ⟨hS9,hAr⟩|⟨hS11,hAr⟩|⟨hS16,hAr⟩
  · let R := N152CarrySeparation.NeutralRunInverse.aligned A 1 1
    have hword : N152CarrySeparation.NeutralRunInverse.aligned S 1 1=0::R := by
      simp only [hS9,aligned_cons,hAr,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,R]
    have hR : bounded R := by
      intro x hx
      exact hU x (by rw [hword]; exact List.mem_cons_of_mem 0 hx)
    have hq : exitCarry R.reverse 0≤1 := exit_bound R.reverse 0 (by decide)
      (fun x hx => hR x (List.mem_reverse.mp hx))
    rw [hword,first_form] at hhead
    omega
  · cases A with
    | nil =>
      simp [hS11,N152CarrySeparation.NeutralRunInverse.aligned,
        phase12Prefix,digits,exitCarry] at hsecond
    | cons a T =>
      have ha : a≤18 := hA a List.mem_cons_self
      have hT : bounded T := by
        intro x hx
        exact hA x (List.mem_cons_of_mem a hx)
      let c := exitCarry T.reverse 1
      have hc : c≤1 := exit_bound T.reverse 1 (by decide)
        (fun x hx => hT x (List.mem_reverse.mp hx))
      have hout : (a+c)/10=1 := by
        simpa only [List.reverse_cons,exit_append,exitCarry,c] using hAr
      let r := (a+1)%10+(a+c)%10
      let D := N152CarrySeparation.NeutralRunInverse.aligned T ((a+1)/10) 1
      have hword : N152CarrySeparation.NeutralRunInverse.aligned S 1 1=4::r::D := by
        simp only [hS11,aligned_cons,hAr,Nat.reduceAdd,Nat.reduceMod,
          Nat.reduceDiv,r,c,D]
      have hr : r≤18 := hU r (by rw [hword]; simp)
      have hD : bounded D := by
        intro x hx
        exact hU x (by rw [hword]; exact List.mem_cons_of_mem 4 (List.mem_cons_of_mem r hx))
      let e := exitCarry D.reverse 0
      have he : e≤1 := exit_bound D.reverse 0 (by decide)
        (fun x hx => hD x (List.mem_reverse.mp hx))
      let q := exitCarry (r::D).reverse 0
      have hqform : q=(r+e)/10 := by
        simp only [q,List.reverse_cons,exit_append,exitCarry,e]
      have hq : q≤1 := by omega
      have h14 : r%10+(4+q)%10=14 := by
        simpa only [hword,second_form,Nat.reduceDiv,Nat.add_zero,q] using hsecond
      have hm : (4+q)%10=4+q := Nat.mod_eq_of_lt (by omega)
      rw [hm] at h14
      have hr9 : r=9 := second_four_quotient_forces_nine r q hr hq h14
      have he1 : e=1 := by omega
      have hrdef : r=(a+1)%10+(a+c)%10 := rfl
      have ha14 : a=14 := by omega
      have hc0 : c=0 := by omega
      have hDform : D=N152CarrySeparation.NeutralRunInverse.aligned T 1 1 := by
        simp only [D,ha14,Nat.reduceAdd,Nat.reduceDiv]
      refine ⟨T,hT,?_,hc0,?_⟩
      · simpa only [ha14] using hS11
      · change exitCarry D.reverse 0=1 at he1
        simpa only [hDform] using he1
  · cases A with
    | nil => simp [exitCarry] at hAr
    | cons a T =>
      let c := exitCarry T.reverse 1
      let r := (a+1)%10+(a+c)%10
      let D := N152CarrySeparation.NeutralRunInverse.aligned T ((a+1)/10) 1
      have hword : N152CarrySeparation.NeutralRunInverse.aligned S 1 1=13::r::D := by
        simp only [hS16,aligned_cons,hAr,Nat.reduceAdd,Nat.reduceMod,
          Nat.reduceDiv,r,c,D]
      have hR : bounded (r::D) := by
        intro x hx
        exact hU x (by rw [hword]; exact List.mem_cons_of_mem 13 hx)
      let q := exitCarry (r::D).reverse 0
      have hq : q≤1 := exit_bound (r::D).reverse 0 (by decide)
        (fun x hx => hR x (List.mem_reverse.mp hx))
      have h14 : (r+1)%10+(13+q)%10=14 := by
        simpa only [hword,second_form,Nat.reduceDiv,q] using hsecond
      have hm : (13+q)%10=3+q := by omega
      rw [hm] at h14
      have hrem := Nat.mod_lt (r+1) (by decide : 0<10)
      omega

/-- The existing physical producer supplies the same S, U and V.
The actual phase11 and phase12 rows retain their complete terminal words. -/
theorem returning_phase10_six_fourteen_predecessor
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (R : List Nat) (z : Nat) (hz : z=5 ∨ z=14)
    (hrow10 : Q 10=R++[z,14])
    (hhead13 : (Q 13).headD 0=6)
    (hsecond13 : (Q 13).tail.headD 0=14) :
    ∃ T : List Nat, bounded T ∧
      Q 11=(11::14::T)++[10] ∧
      Q 12=N152CarrySeparation.NeutralRunInverse.aligned (11::14::T) 1 1++[2] ∧
      exitCarry T.reverse 1=0 ∧
      exitCarry (N152CarrySeparation.NeutralRunInverse.aligned T 1 1).reverse 0=1 := by
  obtain ⟨_,h11,hS,_,hSr,h12,hU,h13,_⟩ :=
    returning_phase10_two_sided_prefix Q h R z hz hrow10
  have hhead : (phase12Prefix (N152CarrySeparation.NeutralRunInverse.aligned
      (phase10Prefix R z) 1 1)).headD 0=6 := by
    simpa only [h13] using hhead13
  have hsecond : (phase12Prefix (N152CarrySeparation.NeutralRunInverse.aligned
      (phase10Prefix R z) 1 1)).tail.headD 0=14 := by
    simpa only [h13] using hsecond13
  obtain ⟨T,hT,hword,hTr,hUr⟩ := phase12_six_fourteen_predecessor
    (phase10Prefix R z) hS hSr hU hhead hsecond
  refine ⟨T,hT,?_,?_,hTr,hUr⟩
  · simpa only [hword] using h11
  · simpa only [hword] using h12

#print axioms phase12_six_fourteen_predecessor
#print axioms returning_phase10_six_fourteen_predecessor
end UniformCapLeftTailDynamics.PhaseTwelveSixFourteen
