import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyNinePrefixFilters

/-! Common original phase38/40 arithmetic and complete scan obstruction.
Three bodies are factored verbatim from the pending original C16 wrapper;
only the coefficient5 implication is new. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseThirtyNinePrefixFilters
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581U9SevenOriginalPhaseThirtyEightContraction

theorem original_phase38_cell_bounds
    (sigma tau rho zeta mu : Nat)
    (hSigma : sigma=1) (hTau : tau≤1) (hRho : rho≤1)
    (hZeta : zeta≤1) (hMu : mu≤1)
    (hC : (10-2*sigma+4*tau+2*rho+zeta+mu)/10=1) :
    let d := 10-2*sigma+4*tau+2*rho+zeta
    let a := (d+1)%10+(d+mu)%10
    a≤12 ∧ (a=0 → d=9 ∧ mu=1 ∧ (d+1)/10=1 ∧
      tau=0 ∧ rho=0 ∧ zeta=1) := by
  dsimp only
  have hdLower : 9≤10-2*sigma+4*tau+2*rho+zeta := by omega
  have hdUpper : 10-2*sigma+4*tau+2*rho+zeta≤15 := by omega
  have hForward : (10-2*sigma+4*tau+2*rho+zeta+1)/10=1 := by omega
  constructor
  · omega
  · intro ha
    have hd : 10-2*sigma+4*tau+2*rho+zeta=9 := by omega
    refine ⟨hd,?_,?_,?_,?_,?_⟩ <;> omega


theorem phase40_actual_fifth_eq (a v : Nat) (hv : v≤1) :
    (a+1)%10+(12+v)%10=(a+1)%10+2+v := by
  have hm : (12+v)%10=2+v := by omega
  omega


theorem phase38_small_pad_aligned_nine_impossible
    (G S : List Nat) (nu : Nat)
    (hS : bounded S) (hSNe : S≠[]) (hNu : nu≤1)
    (hReverse : exitCarry S.reverse 1=1)
    (hHead : (aligned S 1 1).headD 0=9)
    (hMap : phase38Scan G 0 (1+nu)=S) : False := by
  have hUpper : (phase38Scan G 0 (1+nu)).headD 0≤11 := by
    cases G with
    | nil =>
      change (8+0)+(1+nu)≤11
      omega
    | cons g A =>
      have hm : g%10<10 := Nat.mod_lt g (by decide)
      simp only [phase38_scan_cons,Nat.add_zero,List.headD_cons]
      omega
  have hSUpper : S.headD 0≤11 :=
    Eq.mp (congrArg (fun W : List Nat => W.headD 0≤11) hMap) hUpper
  obtain ⟨x,A,hWord⟩ : ∃ x A, S=x::A := by
    cases S with
    | nil => exact False.elim (hSNe rfl)
    | cons x A => exact ⟨x,A,rfl⟩
  have hA : bounded A := fun y hy => hS y
    (by rw [hWord]; exact List.mem_cons_of_mem x hy)
  let z := exitCarry A.reverse 1
  have hz : z≤1 := exit_bound A.reverse 1 (by decide)
    (fun y hy => hA y (List.mem_reverse.mp hy))
  have hxUpper : x≤11 := by
    simpa only [hWord,List.headD_cons] using hSUpper
  have hSource : (x+z)/10=1 := by
    simpa only [hWord,List.reverse_cons,exit_append,exitCarry] using hReverse
  have hForward : (x+1)/10=1 := by omega
  have hAligned : (x+1)%10+(x+z)%10=9 := by
    simpa only [hWord,aligned_cons,List.headD_cons] using hHead
  omega


theorem original_phase38_five_cell
    (sigma tau rho zeta mu : Nat)
    (hSigma : sigma=1) (hTau : tau≤1) (hRho : rho≤1)
    (hZeta : zeta≤1) (hMu : mu≤1)
    (hC : (10-2*sigma+4*tau+2*rho+zeta+mu)/10=1)
    (hFive : (10-2*sigma+4*tau+2*rho+zeta+1)%10+
      (10-2*sigma+4*tau+2*rho+zeta+mu)%10=5) :
    (10-2*sigma+4*tau+2*rho+zeta)=12 ∧ mu=0 ∧
      (10-2*sigma+4*tau+2*rho+zeta+1)/10=1 := by
  have hdLower : 9≤10-2*sigma+4*tau+2*rho+zeta := by omega
  have hdUpper : 10-2*sigma+4*tau+2*rho+zeta≤15 := by omega
  have hForward : (10-2*sigma+4*tau+2*rho+zeta+1)/10=1 := by omega
  have hd : 10-2*sigma+4*tau+2*rho+zeta=12 := by omega
  exact ⟨hd,by omega,hForward⟩

end B581U9SevenOriginalPhaseThirtyEightContraction
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.B581U9SevenOriginalPhaseThirtyEightContraction.original_phase38_cell_bounds
#print axioms UniformCapLeftTailDynamics.B581U9SevenOriginalPhaseThirtyEightContraction.phase40_actual_fifth_eq
#print axioms UniformCapLeftTailDynamics.B581U9SevenOriginalPhaseThirtyEightContraction.phase38_small_pad_aligned_nine_impossible
#print axioms UniformCapLeftTailDynamics.B581U9SevenOriginalPhaseThirtyEightContraction.original_phase38_five_cell
