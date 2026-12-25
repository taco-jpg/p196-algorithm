import P196.UniformCapLeftTailDynamics.RootEightPhaseSevenNextFronts
import P196.UniformCapLeftTailDynamics.RootEightNeutralSixteenEarlierExclusion
import Lean.PrivateName

/-! The nonneutral B12 phase7 pair11/9 forces the actual phase9 third
coefficient to be9 or10. Both are incompatible with the same retained
phase10 residual and phase13 third-cell state. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseTenNineElevenSource PhaseTwelvePrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseTenTwelveOneElevenNineExclusion

macro "ffba_eleven_nine_third12" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseTenTwoFourPrefix
    `UniformCapLeftTailDynamics.PhaseTenTwoFourPrefix.third12))

/-- The full phase9 image beginning10 has a first output at most1.
Its same phase10 residual and actual reverse inlet1 force the complete
phase12 image to have third coefficient4. -/
theorem phase9_ten_phase13_third_four
    (A T C : List Nat) (z : Nat) (hz : z=5 ∨ z=14)
    (hA : bounded A) (hAne : A≠[]) (hT : bounded T) (hC : bounded C)
    (hW : bounded (N152CarrySeparation.NeutralRunInverse.aligned T 1 1))
    (hTr : exitCarry T.reverse 1=1)
    (hAword : A++[z,14]=
      N152CarrySeparation.NeutralRunInverse.aligned (10::C) 0 1)
    (hTword : T=residualImage A 8 z) :
    (phase12Prefix
      (0::4::N152CarrySeparation.NeutralRunInverse.aligned T 1 1)).tail.tail.headD 0=4 := by
  have hk : (z+1)/10≤1 := by
    rcases hz with rfl|rfl <;> decide
  have hc : exitCarry C.reverse 1≤1 := exit_bound C.reverse 1 (by decide)
    (fun x hx => hC x (List.mem_reverse.mp hx))
  cases A with
  | nil => exact False.elim (hAne rfl)
  | cons a F =>
    have haeq : a=(10+exitCarry C.reverse 1)%10 := by
      have he := congrArg (fun L : List Nat => L.headD 0) hAword
      simpa only [aligned_cons,Nat.add_zero,Nat.reduceMod,Nat.zero_add,
        List.cons_append,List.headD_cons] using he
    have ha : a≤1 := by omega
    have hF : bounded F := by
      intro x hx
      exact hA x (List.mem_cons_of_mem a hx)
    have hFr : exitCarry F.reverse ((z+1)/10)≤1 :=
      exit_bound F.reverse ((z+1)/10) hk
        (fun x hx => hF x (List.mem_reverse.mp hx))
    have hAr : exitCarry (a::F).reverse ((z+1)/10)=0 := by
      have hq : (a+exitCarry F.reverse ((z+1)/10))/10=0 := by omega
      simpa only [List.reverse_cons,exit_append,exitCarry] using hq
    have hamod : a%10=a := Nat.mod_eq_of_lt (by omega)
    have hThead : T.headD 0=a+8 := by
      have he := congrArg (fun L : List Nat => L.headD 0) hTword
      change T.headD 0=a%10+(8+exitCarry (a::F).reverse ((z+1)/10))%10 at he
      simpa only [hAr,hamod,Nat.add_zero,Nat.reduceMod] using he
    cases T with
    | nil =>
      change (0 : Nat)=a+8 at hThead
      omega
    | cons t N =>
      have hN : bounded N := by
        intro x hx
        exact hT x (List.mem_cons_of_mem t hx)
      have hNr : exitCarry N.reverse 1≤1 := exit_bound N.reverse 1 (by decide)
        (fun x hx => hN x (List.mem_reverse.mp hx))
      have hrev : (t+exitCarry N.reverse 1)/10=1 := by
        simpa only [List.reverse_cons,exit_append,exitCarry] using hTr
      have ht : t=9 := by
        change t=a+8 at hThead
        omega
      subst t
      have hNr1 : exitCarry N.reverse 1=1 := by omega
      let K := N152CarrySeparation.NeutralRunInverse.aligned N 1 1
      have hWword :
          N152CarrySeparation.NeutralRunInverse.aligned (9::N) 1 1=0::K := by
        simp only [aligned_cons,hNr1,Nat.reduceAdd,Nat.reduceDiv,
          Nat.reduceMod,Nat.add_zero,K]
      have hK : bounded K := by
        intro x hx
        apply hW x
        rw [hWword]
        exact List.mem_cons_of_mem 0 hx
      have hKr : exitCarry K.reverse 0≤1 := exit_bound K.reverse 0 (by decide)
        (fun x hx => hK x (List.mem_reverse.mp hx))
      have hzero : exitCarry (0::K).reverse 0=0 := by
        have hq : (0+exitCarry K.reverse 0)/10=0 := by omega
        simpa only [List.reverse_cons,exit_append,exitCarry] using hq
      rw [hWword]
      simpa only [Nat.reduceDiv,Nat.add_zero,Nat.zero_add,hzero,
        Nat.reduceMod] using (ffba_eleven_nine_third12 0 4 0 K)

end PhaseTenTwelveOneElevenNineExclusion

namespace PhaseTenTwelveOneElevenNineExclusion

private theorem zero_phase8_head_upper
    (E D : List Nat) (hE : bounded E) (hEne : E≠[]) (hDne : D≠[])
    (hfull : PhaseSevenTwelveOneSource.phase8Residual E 0 0=D++[16]) :
    D.headD 0≤10 := by
  cases E with
  | nil => exact False.elim (hEne rfl)
  | cons e J =>
    have hc : exitCarry (e::J).reverse 0≤1 :=
      exit_bound (e::J).reverse 0 (by decide)
        (fun x hx => hE x (List.mem_reverse.mp hx))
    have hm : exitCarry (e::J).reverse 0%10=exitCarry (e::J).reverse 0 :=
      Nat.mod_eq_of_lt (by omega)
    have he : e%10<10 := Nat.mod_lt _ (by decide)
    cases D with
    | nil => exact False.elim (hDne rfl)
    | cons d C =>
      have hhead := congrArg (fun L : List Nat => L.headD 0) hfull
      change e%10+(0+exitCarry (e::J).reverse 0)%10=d at hhead
      simp only [Nat.zero_add] at hhead
      rw [hm] at hhead
      change d≤10
      omega

end PhaseTenTwelveOneElevenNineExclusion

/-- The same B12 phase7 pair11/9 has the complete phase8 residual with
both low inlet and preceding coefficient zero. Its original D reverse
inlet1 forces a phase9 third9 or10; both contradict the retained late state. -/
theorem returning_phase10_twelve_one_eleven_nine_rejected
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (R : List Nat) (z : Nat) (hz : z=5 ∨ z=14)
    (hrow10 : Q 10=R++[z,14])
    (V B : List Nat) (htrace : PhaseTenTwelveOneTwoFourTrace Q V B)
    (hs : (Q 7).tail.headD 0=11)
    (hv : (Q 7).tail.tail.headD 0=9) : False := by
  obtain ⟨hold,h8,h9,hmap8,hmap9,h9f,h9r,r,s,A,T,D,
      hA,hAne,hR,hT,hTne,hTf,hTr,hTi,h11,h12,hstates,hD,hDne,hDid,hfront9,
      p,b,a,x,E,k,U,u,v,F,l,h9word,hE,hEne,h8word,hk,hfront8,hfull,hneutral,
      hU,hUne,h7word,hUr,hUf,h8fromU,h8f,
      hF,hFne,hUword,hl,hfirst,hsecond,hFf,hEfull,hl1,hjoint,hfour⟩ :=
    returning_phase10_twelve_one_phase7_four_fronts
      Q h R z hz hrow10 V B htrace
  have hu11 : u=11 := by
    simpa only [h7word,hUword,List.tail_cons,List.headD_cons] using hs
  have hv9 : v=9 := by
    simpa only [h7word,hUword,List.tail_cons,List.headD_cons] using hv
  have hfixed : p=11 ∧ b=3 ∧ a=3 ∧ x=0 ∧ k=0 := by
    rcases hfour with ⟨hp,hb,hh⟩|hh|hh
    · rcases hh with ⟨ha,hx,hk,he,hu,hv,hc,hd,hl⟩|
        ⟨ha,hx,hk,he,hu,hv,hc,hd,hl⟩
      · exact ⟨hp,hb,ha,hx,hk⟩
      · exact False.elim ((by decide : (11 : Nat)≠16) (hu11.symm.trans hu))
    · rcases hh with ⟨hp,hb,ha,hu,hc,hl,hx,hk,he,hv,hd⟩
      exact False.elim ((by decide : (9 : Nat)≠12) (hv9.symm.trans hv))
    · rcases hh with ⟨hp,hb,ha,hu,hc,hl,hx,hk,he,hv,hd⟩
      exact False.elim ((by decide : (11 : Nat)≠13) (hu11.symm.trans hu))
  rcases hfixed with ⟨rfl,rfl,rfl,rfl,rfl⟩
  have hports : r=3 ∧ s=8 ∧ exitCarry D 0=1 ∧
      exitCarry D.reverse 1=1 ∧
      A++[z,14]=N152CarrySeparation.NeutralRunInverse.aligned D 0 1 := by
    rcases hfront9 with hh|hh|hh
    · exact ⟨hh.1,hh.2.1,hh.2.2.2.1,hh.2.2.2.2.1,hh.2.2.2.2.2⟩
    · have he := congrArg (fun W : List Nat => W.tail.headD 0)
        (h9word.symm.trans hh.2.2.1)
      have hbad : (3 : Nat)=8 := by
        simpa only [List.tail_cons,List.headD_cons] using he
      exact False.elim ((by decide : (3 : Nat)≠8) hbad)
    · have he := congrArg (fun W : List Nat => W.headD 0)
        (h9word.symm.trans hh.2.2.1)
      have hbad : (11 : Nat)=15 := by
        simpa only [List.headD_cons] using he
      exact False.elim ((by decide : (11 : Nat)≠15) hbad)
  rcases hports with ⟨rfl,rfl,hDf,hDr,hDimage⟩
  let W := N152CarrySeparation.NeutralRunInverse.aligned T 1 1
  have hrow12' : Q 12=(0::4::W)++[2] := h12
  obtain ⟨hU12,h13,h13bound,h13f,h13r,h14⟩ :=
    returning_phase12_two_fourteen_prefix Q h (0::4::W) hrow12'
  have hW : bounded W := by
    intro x hx
    exact hU12 x (List.mem_cons_of_mem 0 (List.mem_cons_of_mem 4 hx))
  have hupper := PhaseTenTwelveOneElevenNineExclusion.zero_phase8_head_upper
    E D hE hEne hDne hfull
  cases D with
  | nil => exact False.elim (hDne rfl)
  | cons d C =>
    have hC : bounded C := by
      intro x hx
      exact hD x (List.mem_cons_of_mem d hx)
    have hc : exitCarry C.reverse 1≤1 := exit_bound C.reverse 1 (by decide)
      (fun x hx => hC x (List.mem_reverse.mp hx))
    have hrev : (d+exitCarry C.reverse 1)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hDr
    have hd : d=9 ∨ d=10 := by
      change d≤10 at hupper
      omega
    rcases hd with rfl|rfl
    · have hc1 : exitCarry C.reverse 1=1 := by omega
      have hlow := NeutralSixteenEarlierExclusion.phase9_nine_phase13_third_lower
        A T C z hz hA hAne hT hW hc1 hDimage hTi
      have hthird : 9≤(Q 13).tail.tail.headD 0 := by
        simpa only [h13,W] using hlow
      rcases hstates with h0|h1|h2|h3 <;> omega
    · have hfour := PhaseTenTwelveOneElevenNineExclusion.phase9_ten_phase13_third_four
        A T C z hz hA hAne hT hC hW hTr hDimage hTi
      have hthird : (Q 13).tail.tail.headD 0=4 := by
        simpa only [h13,W] using hfour
      rcases hstates with h0|h1|h2|h3 <;> omega

#print axioms PhaseTenTwelveOneElevenNineExclusion.phase9_ten_phase13_third_four
#print axioms returning_phase10_twelve_one_eleven_nine_rejected
end UniformCapLeftTailDynamics
