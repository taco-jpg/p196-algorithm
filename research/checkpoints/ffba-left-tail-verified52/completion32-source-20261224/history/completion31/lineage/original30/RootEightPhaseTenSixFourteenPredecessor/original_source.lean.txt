import P196.UniformCapLeftTailDynamics.RootEightPhaseTwelveSixFourteenPredecessor

/-! Continue the same phase13 head6/second14 branch through the complete
phase10 prefix map. The phase10 terminal parameter and actual reverse
inlet are retained; neither empty nor singleton predecessors are ignored. -/
namespace UniformCapLeftTailDynamics.PhaseTenSixFourteen
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseTenFourteenPrefix PhaseTwelveSixFourteen
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem first_form (r : Nat) (A : List Nat) (z : Nat) :
    (phase10Prefix (r::A) z).headD 0=
      r%10+(6+(r+exitCarry A.reverse ((z+1)/10))/10) := by
  simp only [phase10Prefix,digits,List.cons_append,List.zipWith_cons_cons,
    List.headD_cons,List.reverse_cons,exit_append,exitCarry,Nat.add_zero]

private theorem second_form (r a : Nat) (A : List Nat) (z : Nat) :
    (phase10Prefix (r::a::A) z).tail.headD 0=
      (a+r/10)%10+(r+exitCarry (a::A).reverse ((z+1)/10))%10 := by
  have hhi : (digits (r::a::A).reverse ((z+1)/10)).reverse=
      (r+exitCarry (a::A).reverse ((z+1)/10))%10::
        (digits (a::A).reverse ((z+1)/10)).reverse := by
    simp only [List.reverse_cons,digits_append,digits,List.reverse_append,
      List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append]
  simp only [phase10Prefix,hhi,digits,List.cons_append,
    List.zipWith_cons_cons,List.tail_cons,List.headD_cons,Nat.add_zero]

theorem phase10_eleven_fourteen_predecessor
    (R : List Nat) (z : Nat) (hz : z=5 ∨ z=14) (hR : bounded R)
    (hhead : (phase10Prefix R z).headD 0=11)
    (hsecond : (phase10Prefix R z).tail.headD 0=14) :
    ∃ A : List Nat, bounded A ∧
      ((R=5::9::A ∧ exitCarry A.reverse ((z+1)/10)=0) ∨
       R=5::18::A ∨ R=14::18::A) := by
  have hk : (z+1)/10≤1 := by
    rcases hz with rfl|rfl <;> decide
  cases R with
  | nil =>
    rcases hz with rfl|rfl <;>
      simp [phase10Prefix,digits,exitCarry] at hsecond
  | cons r B =>
    have hr : r≤18 := hR r List.mem_cons_self
    have hB : bounded B := by
      intro x hx
      exact hR x (List.mem_cons_of_mem r hx)
    have hb : exitCarry B.reverse ((z+1)/10)≤1 :=
      exit_bound B.reverse ((z+1)/10) hk
        (fun x hx => hB x (List.mem_reverse.mp hx))
    have hh := hhead
    rw [first_form] at hh
    have hrCases : r=5 ∨ r=14 := by omega
    cases B with
    | nil =>
      rcases hrCases with rfl|rfl <;> rcases hz with rfl|rfl <;>
        simp [phase10Prefix,digits,exitCarry] at hsecond
    | cons a A =>
      have ha : a≤18 := hB a List.mem_cons_self
      have hA : bounded A := by
        intro x hx
        exact hB x (List.mem_cons_of_mem a hx)
      let c := exitCarry A.reverse ((z+1)/10)
      have hc : c≤1 := exit_bound A.reverse ((z+1)/10) hk
        (fun x hx => hA x (List.mem_reverse.mp hx))
      have hqform : exitCarry (a::A).reverse ((z+1)/10)=(a+c)/10 := by
        simp only [List.reverse_cons,exit_append,exitCarry,c]
      have hq : (a+c)/10≤1 := by omega
      rcases hrCases with rfl|rfl
      · have hs : a%10+(5+(a+c)/10)%10=14 := by
          simpa only [second_form,hqform,Nat.reduceDiv,Nat.add_zero] using hsecond
        have hm : (5+(a+c)/10)%10=5+(a+c)/10 :=
          Nat.mod_eq_of_lt (by omega)
        rw [hm] at hs
        have hcased : (a=9 ∧ c=0) ∨ a=18 := by omega
        refine ⟨A,hA,?_⟩
        rcases hcased with ⟨ha9,hc0⟩|ha18
        · exact Or.inl ⟨by rw [ha9],hc0⟩
        · exact Or.inr (Or.inl (by rw [ha18]))
      · have hs : (a+1)%10+(14+(a+c)/10)%10=14 := by
          simpa only [second_form,hqform,Nat.reduceDiv] using hsecond
        have hm : (14+(a+c)/10)%10=4+(a+c)/10 := by omega
        rw [hm] at hs
        have ha18 : a=18 := by omega
        exact ⟨A,hA,Or.inr (Or.inr (by rw [ha18]))⟩

/-- Keep both the complete earlier rows and the same later tail guards. -/
theorem returning_phase10_six_fourteen_earlier_heads
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (R : List Nat) (z : Nat) (hz : z=5 ∨ z=14)
    (hrow10 : Q 10=R++[z,14])
    (hhead13 : (Q 13).headD 0=6)
    (hsecond13 : (Q 13).tail.headD 0=14) :
    ∃ T A : List Nat, bounded T ∧ bounded A ∧
      phase10Prefix R z=11::14::T ∧
      Q 11=(11::14::T)++[10] ∧
      Q 12=aligned (11::14::T) 1 1++[2] ∧
      exitCarry T.reverse 1=0 ∧
      exitCarry (aligned T 1 1).reverse 0=1 ∧
      ((R=5::9::A ∧ exitCarry A.reverse ((z+1)/10)=0) ∨
       R=5::18::A ∨ R=14::18::A) := by
  obtain ⟨T,hT,h11,h12,hTr,hUr⟩ :=
    returning_phase10_six_fourteen_predecessor Q h R z hz hrow10 hhead13 hsecond13
  obtain ⟨hR,h11full,_⟩ :=
    returning_phase10_five_or_fourteen_twelve_ports Q h R z hz hrow10
  have hword : phase10Prefix R z=11::14::T :=
    List.append_cancel_right (h11full.symm.trans h11)
  have hshead : (phase10Prefix R z).headD 0=11 := by
    simp only [hword,List.headD_cons]
  have hssecond : (phase10Prefix R z).tail.headD 0=14 := by
    simp only [hword,List.tail_cons,List.headD_cons]
  obtain ⟨A,hA,hcases⟩ := phase10_eleven_fourteen_predecessor R z hz hR hshead hssecond
  exact ⟨T,A,hT,hA,hword,h11,h12,hTr,hUr,hcases⟩

#print axioms phase10_eleven_fourteen_predecessor
#print axioms returning_phase10_six_fourteen_earlier_heads
end UniformCapLeftTailDynamics.PhaseTenSixFourteen

