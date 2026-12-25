import P196.UniformCapLeftTailDynamics.RootEightPhaseTenTwoSevenNineHeadBounds

/-! Necessary fourth-cell bounds for the SAME two surviving B10 phase7
fronts. The complete phase8 terminal16 equation and phase7 terminal8
factor are retained. No cap realization or branch exclusion is asserted. -/
namespace UniformCapLeftTailDynamics.PhaseSevenTwoSevenFourthBounds
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem residual_head_data
    (F E D : List Nat) (x : Nat)
    (hF : bounded F) (hE : bounded E) (hFne : F≠[]) (hDne : D≠[])
    (hEimage : E=N152CarrySeparation.NeutralRunInverse.aligned F 1 0++[8])
    (hresidual : PhaseTenTwoSevenSource.phase8Residual E x=D++[16]) :
    ∃ f c u e q, F.headD 0=f ∧ f≤18 ∧ c≤1 ∧ e≤1 ∧ q≤1 ∧
      exitCarry F.reverse 0=(f+c)/10 ∧
      u=(f+1)%10+(f+c)%10 ∧ q=(u+e)/10 ∧
      D.headD 0=(u+x/10)%10+(x+q)%10 := by
  cases F with
  | nil => exact False.elim (hFne rfl)
  | cons f G =>
    have hf : f≤18 := hF f List.mem_cons_self
    have hG : bounded G := by
      intro a ha
      exact hF a (List.mem_cons_of_mem f ha)
    let c := exitCarry G.reverse 0
    have hc : c≤1 := exit_bound G.reverse 0 (by decide)
      (fun a ha => hG a (List.mem_reverse.mp ha))
    let u := (f+1)%10+(f+c)%10
    let C := N152CarrySeparation.NeutralRunInverse.aligned G ((f+1)/10) 0++[8]
    have hEword : E=u::C := by
      simpa only [aligned_cons,List.cons_append,c,u,C] using hEimage
    have hC : bounded C := by
      intro a ha
      apply hE a
      rw [hEword]
      exact List.mem_cons_of_mem u ha
    let e := exitCarry C.reverse 0
    have he : e≤1 := exit_bound C.reverse 0 (by decide)
      (fun a ha => hC a (List.mem_reverse.mp ha))
    let q := exitCarry (u::C).reverse 0
    have hq : q≤1 := exit_bound (u::C).reverse 0 (by decide) (by
      intro a ha
      apply hE a
      rw [hEword]
      exact List.mem_reverse.mp ha)
    have hqform : q=(u+e)/10 := by
      simp only [q,List.reverse_cons,exit_append,exitCarry,e]
    have hFport : exitCarry (f::G).reverse 0=(f+c)/10 := by
      simp only [List.reverse_cons,exit_append,exitCarry,c]
    cases D with
    | nil => exact False.elim (hDne rfl)
    | cons d H =>
      have hh := congrArg (fun W : List Nat => W.headD 0) hresidual
      have hhead : (u+x/10)%10+(x+q)%10=d := by
        simpa only [hEword,PhaseTenTwoSevenSource.phase8Residual,digits,
          List.cons_append,List.zipWith_cons_cons,List.headD_cons,q] using hh
      exact ⟨f,c,u,e,q,rfl,hf,hc,he,hq,hFport,rfl,hqform,hhead.symm⟩

/-- The source outlet0 bounds f by9; the actual complete residual rejects
both f0 and f9. The true reverse quotient of E is retained throughout. -/
theorem phase8_one_aligned_source_bounds
    (F E D : List Nat)
    (hF : bounded F) (hE : bounded E) (hFne : F≠[]) (hDne : D≠[])
    (hFzero : exitCarry F.reverse 0=0)
    (hEimage : E=N152CarrySeparation.NeutralRunInverse.aligned F 1 0++[8])
    (hresidual : PhaseTenTwoSevenSource.phase8Residual E 1=D++[16])
    (hDfour : 4≤D.headD 0) (hDnine : D.headD 0≤9) :
    1≤F.headD 0 ∧ F.headD 0≤8 := by
  obtain ⟨f,c,u,e,q,hhead,hf,hc,he,hq,hFport,hu,hqform,hDhead⟩ :=
    residual_head_data F E D 1 hF hE hFne hDne hEimage hresidual
  have hfc : (f+c)/10=0 := by
    rw [←hFport]
    exact hFzero
  have hf9 : f≤9 := by omega
  have hfnezero : f≠0 := by
    intro hf0
    have hu2 : u≤2 := by omega
    have hq0 : q=0 := by omega
    have hD3 : D.headD 0≤3 := by omega
    omega
  have hfnenine : f≠9 := by
    intro hf9eq
    have hc0 : c=0 := by omega
    have hu9 : u=9 := by omega
    have hD10 : 10≤D.headD 0 := by omega
    omega
  constructor <;> rw [hhead] <;> omega

/-- The source outlet1 gives f≥9. If f≥16, the SAME E head lies13..18,
its actual reverse quotient is1, and the residual head is at least10. -/
theorem phase8_six_aligned_source_bounds
    (F E D : List Nat)
    (hF : bounded F) (hE : bounded E) (hFne : F≠[]) (hDne : D≠[])
    (hFone : exitCarry F.reverse 0=1)
    (hEimage : E=N152CarrySeparation.NeutralRunInverse.aligned F 1 0++[8])
    (hresidual : PhaseTenTwoSevenSource.phase8Residual E 6=D++[16])
    (hDnine : D.headD 0≤9) :
    9≤F.headD 0 ∧ F.headD 0≤15 := by
  obtain ⟨f,c,u,e,q,hhead,hf,hc,he,hq,hFport,hu,hqform,hDhead⟩ :=
    residual_head_data F E D 6 hF hE hFne hDne hEimage hresidual
  have hfc : (f+c)/10=1 := by
    rw [←hFport]
    exact hFone
  have hf9 : 9≤f := by omega
  have hf15 : f≤15 := by
    by_cases hh : f≤15
    · exact hh
    · have hf16 : 16≤f := by omega
      have hu13 : 13≤u := by omega
      have hu18 : u≤18 := by omega
      have hq1 : q=1 := by omega
      have hD10 : 10≤D.headD 0 := by omega
      omega
  constructor <;> rw [hhead] <;> omega

#print axioms phase8_one_aligned_source_bounds
#print axioms phase8_six_aligned_source_bounds
end UniformCapLeftTailDynamics.PhaseSevenTwoSevenFourthBounds

namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseSevenTwoSevenFourthBounds
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Preserve the complete previous same-B producer conclusion literally,
then append necessary bounds on the actual phase7 fourth coefficient.
The third14 arm is left unchanged; no new nonempty witness is selected. -/
theorem returning_phase10_two_early_branch_phase7_fourth_bounds
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (R : List Nat) (z : Nat) (hz : z=5 ∨ z=14)
    (hrow10 : Q 10=R++[z,14]) :
    let V := PhaseTwelvePrefix.phase12Prefix
      (N152CarrySeparation.NeutralRunInverse.aligned
        (PhaseTenFourteenPrefix.phase10Prefix R z) 1 1)
    ∃ B, PhaseTenEarlyTwoBranchTrace Q V B ∧
      (B.headD 0=10 → ∃ A T, PhaseTenTwoSevenCompleteSourceTrace Q R z A T) ∧
      (B.headD 0=10 →
        4≤(Q 9).tail.tail.headD 0 ∧ (Q 9).tail.tail.headD 0≤9 ∧
        2≤(Q 7).tail.tail.tail.length) ∧
      (B.headD 0=10 →
        ((Q 7).tail.tail.headD 0=10 →
          1≤(Q 7).tail.tail.tail.headD 0 ∧ (Q 7).tail.tail.tail.headD 0≤8) ∧
        ((Q 7).tail.tail.headD 0=12 →
          9≤(Q 7).tail.tail.tail.headD 0 ∧ (Q 7).tail.tail.tail.headD 0≤15)) := by
  let V := PhaseTwelvePrefix.phase12Prefix
    (N152CarrySeparation.NeutralRunInverse.aligned
      (PhaseTenFourteenPrefix.phase10Prefix R z) 1 1)
  obtain ⟨B,hbase,hsource,h9bounds⟩ :=
    returning_phase10_two_early_branch_phase9_bounds Q h R z hz hrow10
  refine ⟨B,hbase,hsource,h9bounds,?_⟩
  intro hB10
  obtain ⟨A,T,htrace⟩ := hsource hB10
  obtain ⟨hold,b,D,a,x,E,U,r,s,F,hD,hDne,h9word,hb,hDr,hDf,hAimage,
      hE,hEne,h8word,ha,hfront,hq8,hresidual,h7word,hU,hUne,hUr,hUf,h8image,
      h8f,hUword,hF,hFne,hfirst,hsecond,hq,hFf,hEimage,ha3,hr11,hc1,hjoint,
      hs14,hthree,hD4,hD9,hDlen,hFlen,hFtwo⟩ :=
    returning_phase10_two_seven_phase9_head_bounds Q h R A T z hz hrow10 htrace
  have hEF : E=N152CarrySeparation.NeutralRunInverse.aligned F 1 0++[8] := by
    simpa only [hc1] using hEimage
  constructor
  · intro hs
    have hs10 : s=10 := by
      simpa only [h7word,hUword,List.tail_cons,List.headD_cons] using hs
    have hxport : x=1 ∧ exitCarry F.reverse 0=0 := by
      rcases hthree with h10|h14|h12
      · exact ⟨h10.2.1,h10.2.2.2.2⟩
      · have he := h14.2.2.2.1
        omega
      · have he := h12.2.2.2.1
        omega
    have hres : PhaseTenTwoSevenSource.phase8Residual E 1=D++[16] := by
      simpa only [hxport.1] using hresidual
    have hh := phase8_one_aligned_source_bounds F E D hF hE hFne hDne
      hxport.2 hEF hres hD4 hD9
    simpa only [h7word,hUword,List.tail_cons] using hh
  · intro hs
    have hs12 : s=12 := by
      simpa only [h7word,hUword,List.tail_cons,List.headD_cons] using hs
    have hxport : x=6 ∧ exitCarry F.reverse 0=1 := by
      rcases hthree with h10|h14|h12
      · have he := h10.2.2.2.1
        omega
      · have he := h14.2.2.2.1
        omega
      · exact ⟨h12.2.1,h12.2.2.2.2⟩
    have hres : PhaseTenTwoSevenSource.phase8Residual E 6=D++[16] := by
      simpa only [hxport.1] using hresidual
    have hh := phase8_six_aligned_source_bounds F E D hF hE hFne hDne
      hxport.2 hEF hres hD9
    simpa only [h7word,hUword,List.tail_cons] using hh

#print axioms returning_phase10_two_early_branch_phase7_fourth_bounds
end UniformCapLeftTailDynamics

