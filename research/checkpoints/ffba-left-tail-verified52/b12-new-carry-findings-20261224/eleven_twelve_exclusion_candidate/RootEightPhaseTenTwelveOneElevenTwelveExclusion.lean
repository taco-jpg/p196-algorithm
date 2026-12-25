import P196.UniformCapLeftTailDynamics.RootEightPhaseSevenNextFronts
import P196.UniformCapLeftTailDynamics.RootEightPhaseSevenElevenNextLower

/-! The actual eleven/twelve B12 arm has phase9 reverse outlet0.
The earlier complete phase6 bound forces the same phase9 head above9. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseTenNineElevenSource PhaseTwelvePrefix
open PhaseEightSixteenPrefix PhaseNineTwoCellSource PhaseSevenTwelveOneSource
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseTenTwelveOneElevenTwelveExclusion

private theorem phase8_five_high_fourth_lower
    (f c e k d : Nat) (hlower : 7≤f) (hc : c≤1) (hk : k≤1)
    (hFr : (f+c)/10=0)
    (he : e=(f+1)%10+(f+c)%10)
    (hd : d=e%10+(5+(e+k)/10)%10) : 11≤d := by
  have hcases : f=7 ∨ f=8 ∨ f=9 := by omega
  rcases hcases with rfl|rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at * <;> omega

/-- The same actual F/E tails fix both carry quotients. The complete
phase8 target forces a head at least11, incompatible with its outlet0. -/
theorem aligned_one_phase8_five_high_fourth_impossible
    (F E D : List Nat) (hF : bounded F) (hFne : F≠[])
    (hlower : 7≤F.headD 0) (hE : bounded E) (hDne : D≠[])
    (hFr : exitCarry F.reverse 0=0)
    (hDr : exitCarry D.reverse 1=0)
    (hEfull : E=N152CarrySeparation.NeutralRunInverse.aligned F 1 0++[8])
    (hfull : phase8Residual E 0 5=D++[16]) : False := by
  cases F with
  | nil => exact hFne rfl
  | cons f J =>
    have hJ : bounded J := by
      intro x hx
      exact hF x (List.mem_cons_of_mem f hx)
    let c := exitCarry J.reverse 0
    have hc : c≤1 := exit_bound J.reverse 0 (by decide)
      (fun x hx => hJ x (List.mem_reverse.mp hx))
    have hFr' : (f+c)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,c] using hFr
    let e := (f+1)%10+(f+c)%10
    let K := N152CarrySeparation.NeutralRunInverse.aligned J ((f+1)/10) 0++[8]
    have hEword : E=e::K := by
      simpa only [aligned_cons,List.cons_append,c,e,K] using hEfull
    have hK : bounded K := by
      intro x hx
      apply hE x
      rw [hEword]
      exact List.mem_cons_of_mem e hx
    let k := exitCarry K.reverse 0
    have hk : k≤1 := exit_bound K.reverse 0 (by decide)
      (fun x hx => hK x (List.mem_reverse.mp hx))
    have hEr : exitCarry (e::K).reverse 0=(e+k)/10 := by
      simp only [List.reverse_cons,exit_append,exitCarry,k]
    cases D with
    | nil => exact hDne rfl
    | cons d C =>
      have hDr' : (d+exitCarry C.reverse 1)/10=0 := by
        simpa only [List.reverse_cons,exit_append,exitCarry] using hDr
      have hd : d=e%10+(5+(e+k)/10)%10 := by
        have hh := congrArg (fun W : List Nat => W.headD 0) hfull
        rw [hEword] at hh
        change e%10+(5+exitCarry (e::K).reverse 0)%10=d at hh
        simpa only [hEr] using hh.symm
      have hbig := phase8_five_high_fourth_lower
        f c e k d hlower hc hk hFr' rfl hd
      omega

end PhaseTenTwelveOneElevenTwelveExclusion

/-- Exclude the actual B12 phase7 second11/third12 arm. The earlier
lower bound is applied to the identical F from the complete late trace. -/
theorem returning_phase10_twelve_one_eleven_twelve_rejected
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (R : List Nat) (z : Nat) (hz : z=5 ∨ z=14)
    (hrow10 : Q 10=R++[z,14])
    (V B : List Nat) (htrace : PhaseTenTwelveOneTwoFourTrace Q V B)
    (hs : (Q 7).tail.headD 0=11)
    (hv : (Q 7).tail.tail.headD 0=12) : False := by
  obtain ⟨hold,h8,h9,hmap8,hmap9,h9f,h9r,r,s,A,T,D,
      hA,hAne,hR,hT,hTne,hTf,hTr,hTi,h11,h12,hstates,hD,hDne,hDid,hfront9,
      p,b,a,x,E,k,U,u,v,F,l,h9word,hE,hEne,h8word,hk,hfront8,hfull,hneutral,
      hU,hUne,h7word,hUr,hUf,h8fromU,h8f,
      hF,hFne,hUword,hl,hfirst,hsecond,hFf,hEfull,hl1,hjoint,hfour⟩ :=
    returning_phase10_twelve_one_phase7_four_fronts
      Q h R z hz hrow10 V B htrace
  have hu11 : u=11 := by
    simpa only [h7word,hUword,List.tail_cons,List.headD_cons] using hs
  have hv12 : v=12 := by
    simpa only [h7word,hUword,List.tail_cons,List.headD_cons] using hv
  have hports : p=11 ∧ b=8 ∧ x=5 ∧ k=0 ∧ l=1 ∧
      exitCarry F.reverse 0=0 := by
    have hrows := hfour
    simp only [PhaseSevenNextFronts.FourB12Fronts] at hrows
    omega
  obtain ⟨hp11,hb8,hx5,hk0,hlone,hFr0⟩ := hports
  have hDr0 : exitCarry D.reverse 1=0 := by
    rcases hfront9 with hh|hh|hh
    · have he := congrArg (fun W : List Nat => W.tail.headD 0)
        (h9word.symm.trans hh.2.2.1)
      have hb3 : b=3 := by
        simpa only [List.tail_cons,List.headD_cons] using he
      omega
    · exact hh.2.2.2.2.1
    · have he := congrArg (fun W : List Nat => W.headD 0)
        (h9word.symm.trans hh.2.2.1)
      have hp15 : p=15 := by
        simpa only [List.headD_cons] using he
      omega
  have hrow7' : Q 7=8::11::12::F := by
    simpa only [hUword,hu11,hv12] using h7word
  obtain ⟨a6,m6,n6,K6,h6word,ha6,hm6,hn6,hK6,hres6,hbound,hsmall⟩ :=
    returning_phase7_eleven_complete_fourth_lower
      Q h 8 (by decide) (by decide) F hFne hrow7'
  have hlower : 7≤F.headD 0 := by omega
  have hEfull1 : E=N152CarrySeparation.NeutralRunInverse.aligned F 1 0++[8] := by
    simpa only [hlone] using hEfull
  have hfull5 : phase8Residual E 0 5=D++[16] := by
    simpa only [hx5,hk0] using hfull
  exact PhaseTenTwelveOneElevenTwelveExclusion.aligned_one_phase8_five_high_fourth_impossible
    F E D hF hFne hlower hE hDne hFr0 hDr0 hEfull1 hfull5

#print axioms PhaseTenTwelveOneElevenTwelveExclusion.aligned_one_phase8_five_high_fourth_impossible
#print axioms returning_phase10_twelve_one_eleven_twelve_rejected
end UniformCapLeftTailDynamics
