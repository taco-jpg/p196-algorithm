import P196.UniformCapLeftTailDynamics.RootEightNeutralSixteenEarlierFront
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwelvePhysical
import Lean.PrivateName

/-! The same neutral earlier front contradicts the retained phase13 third
cell. The phase9 image keeps its original terminal pair, and the phase10
residual keeps z. No shorter word or independent carry replaces them. -/
namespace UniformCapLeftTailDynamics
open N76UniformCapAccounting N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseTenNineElevenSource PhaseTwelvePrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace NeutralSixteenEarlierExclusion

macro "ffba_neutral16_late_third12" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseTenTwoFourPrefix
    `UniformCapLeftTailDynamics.PhaseTenTwoFourPrefix.third12))

/-- The original phase9 suffix beginning9 forces the same phase10 residual
to begin17 or18. Its actual aligned image forces the phase13 third cell
to be at least9. Both full terminal equations are retained. -/
theorem phase9_nine_phase13_third_lower
    (A T G : List Nat) (z : Nat) (hz : z=5 ∨ z=14)
    (hA : bounded A) (hAne : A≠[]) (hT : bounded T)
    (hW : bounded (N152CarrySeparation.NeutralRunInverse.aligned T 1 1))
    (hGr : exitCarry G.reverse 1=1)
    (hAword : A++[z,14]=
      N152CarrySeparation.NeutralRunInverse.aligned (9::G) 0 1)
    (hTword : T=residualImage A 8 z) :
    9≤(phase12Prefix
      (0::4::N152CarrySeparation.NeutralRunInverse.aligned T 1 1)).tail.tail.headD 0 := by
  have hk : (z+1)/10≤1 := by
    rcases hz with rfl|rfl <;> decide
  cases A with
  | nil => exact False.elim (hAne rfl)
  | cons a F =>
    have ha9 : a=9 := by
      have he := congrArg (fun L : List Nat => L.headD 0) hAword
      simpa only [aligned_cons,hGr,Nat.add_zero,Nat.reduceAdd,
        Nat.reduceDiv,Nat.reduceMod,List.cons_append,List.headD_cons] using he
    subst a
    let c := exitCarry (9::F).reverse ((z+1)/10)
    have hc : c≤1 := exit_bound (9::F).reverse ((z+1)/10) hk
      (fun x hx => hA x (List.mem_reverse.mp hx))
    have hmod : (8+c)%10=8+c := Nat.mod_eq_of_lt (by omega)
    have hThead : T.headD 0=17+c := by
      have he := congrArg (fun L : List Nat => L.headD 0) hTword
      change T.headD 0=9+(8+c)%10 at he
      rw [hmod] at he
      omega
    cases T with
    | nil =>
      change (0 : Nat)=17+c at hThead
      omega
    | cons t N =>
      have ht : 17≤t ∧ t≤18 := by
        change t=17+c at hThead
        omega
      have hN : bounded N := by
        intro x hx
        exact hT x (List.mem_cons_of_mem t hx)
      let d := exitCarry N.reverse 1
      have hd : d≤1 := exit_bound N.reverse 1 (by decide)
        (fun x hx => hN x (List.mem_reverse.mp hx))
      let W := N152CarrySeparation.NeutralRunInverse.aligned (t::N) 1 1
      let w := (t+1)%10+(t+d)%10
      let K := N152CarrySeparation.NeutralRunInverse.aligned N ((t+1)/10) 1
      have hWword : W=w::K := by
        simp only [W,aligned_cons,w,K,d]
      have hrem1 : (t+1)%10+10=t+1 := by omega
      have hrem2 : (t+d)%10+10=t+d := by omega
      have hw : 15≤w ∧ w≤18 := by
        dsimp only [w]
        omega
      have hq : exitCarry W.reverse 0≤1 := exit_bound W.reverse 0 (by decide)
        (fun x hx => hW x (List.mem_reverse.mp hx))
      have hmod4 : (4+exitCarry W.reverse 0)%10=
          4+exitCarry W.reverse 0 := Nat.mod_eq_of_lt (by omega)
      have hthird :
          (phase12Prefix (0::4::W)).tail.tail.headD 0=
            w%10+(4+exitCarry W.reverse 0)%10 := by
        rw [hWword]
        simpa only [Nat.reduceDiv,Nat.add_zero,Nat.zero_add] using
          (ffba_neutral16_late_third12 0 4 w K)
      have hwmod : 5≤w%10 := by omega
      change 9≤(phase12Prefix (0::4::W)).tail.tail.headD 0
      rw [hthird,hmod4]
      omega

end NeutralSixteenEarlierExclusion

/-- The neutral U.head16 row of the original B12 trace is impossible.
The same A/T/D witnesses are used before and after the earlier-front
pullback; the existing phase13 third-cell state supplies the upper bound. -/
theorem returning_phase10_twelve_one_neutral_rejected
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (R : List Nat) (z : Nat) (hz : z=5 ∨ z=14)
    (hrow10 : Q 10=R++[z,14])
    (V B : List Nat)
    (htrace : PhaseTenTwelveOneTwoFourTrace Q V B)
    (hs : (Q 7).tail.headD 0=16) : False := by
  obtain ⟨hold,h8,h9,hmap8,hmap9,h9f,h9r,A,T,D,
      hA,hAne,hRword,hT,hTne,hTf,hTr,hTi,h11,h12,hstates,
      hD,hDne,hDid,hDf,hDr,hDimage,hfront⟩ :=
    returning_phase10_twelve_one_neutral_earlier_front
      Q h R z hz hrow10 V B htrace hs
  obtain ⟨v,m,n,L,S,Y,G,u,w,H,hL,hS,hY,hG,hH,
      h3,hfront3,h4,hn,hmap3,h3f,h3r,hHimage,hHf,
      h5,h6,h7,h8word,h9word,hDword,
      hmap4,hres4,hmap6,hres6,hmap8',hres8,
      hSr,hSf,hYr,hYf,hGr,hGf,hSne,hYne,hGne,hHne⟩ := hfront
  let W := N152CarrySeparation.NeutralRunInverse.aligned T 1 1
  have hrow12' : Q 12=(0::4::W)++[2] := h12
  obtain ⟨hU,h13,h13bound,h13f,h13r,h14⟩ :=
    returning_phase12_two_fourteen_prefix Q h (0::4::W) hrow12'
  have hW : bounded W := by
    intro x hx
    exact hU x (List.mem_cons_of_mem 0 (List.mem_cons_of_mem 4 hx))
  have hAword : A++[z,14]=
      N152CarrySeparation.NeutralRunInverse.aligned (9::G) 0 1 := by
    simpa only [hDword] using hDimage
  have hlow := NeutralSixteenEarlierExclusion.phase9_nine_phase13_third_lower
    A T G z hz hA hAne hT hW hGr hAword hTi
  have hthird : 9≤(Q 13).tail.tail.headD 0 := by
    simpa only [h13,W] using hlow
  rcases hstates with hs0|hs1|hs2|hs3 <;> omega

#print axioms NeutralSixteenEarlierExclusion.phase9_nine_phase13_third_lower
#print axioms returning_phase10_twelve_one_neutral_rejected
end UniformCapLeftTailDynamics
