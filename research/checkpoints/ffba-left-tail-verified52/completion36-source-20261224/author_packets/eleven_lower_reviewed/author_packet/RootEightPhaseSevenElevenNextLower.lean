import P196.UniformCapLeftTailDynamics.RootEightPhaseSevenNextHeadBounds

/-! Pull back the actual phase7 third coefficient after second11.
The complete phase6 residual, including terminal4, is retained. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseSevenElevenNextLower
open PhaseSixSevenComplete

private theorem residual_small_pad_lower
    (K : List Nat) (n d : Nat) (hK : bounded K)
    (hd : 1≤d) (hd8 : d≤8) (hn : n=d ∨ n=d+9) :
    d≤(phase6Residual K n).headD 0+1 ∧
      (n=d → d≤(phase6Residual K n).headD 0) := by
  cases K with
  | nil =>
    simp only [phase6Residual,digits,exitCarry,List.reverse_nil,
      List.nil_append,List.zipWith_cons_cons,List.zipWith_nil_left,
      List.headD_cons,Nat.add_zero]
    rcases hn with rfl|rfl <;> omega
  | cons r L =>
    have hc : exitCarry (r::L).reverse 0≤1 :=
      exit_bound (r::L).reverse 0 (by decide)
        (fun x hx => hK x (List.mem_reverse.mp hx))
    have hp : d≤(n+exitCarry (r::L).reverse 0)%10+1 := by
      rcases hn with rfl|rfl <;> omega
    constructor
    · change d≤(r+n/10)%10+(n+exitCarry (r::L).reverse 0)%10+1
      omega
    · intro he
      subst n
      change d≤(r+d/10)%10+(d+exitCarry (r::L).reverse 0)%10
      omega

/-- Both preimages preserve the true quotient, so the accepted cons
identity peels the whole residual rather than just its first cell. -/
theorem four_thirteen_complete_next_lower
    (G F : List Nat) (m d : Nat) (hG : bounded G) (hFne : F≠[])
    (hd : 1≤d) (hd8 : d≤8) (hm : m=4 ∨ m=13)
    (hfull : phase6Residual G m=((d+4)::F)++[4]) :
    ∃ n K, bounded K ∧ G=n::K ∧ (n=d ∨ n=d+9) ∧
      (n+m/10)/10=n/10 ∧
      phase6Residual K n=F++[4] ∧
      d≤F.headD 0+1 ∧ (n=d → d≤F.headD 0) := by
  cases G with
  | nil =>
    have hlen := congrArg List.length hfull
    simp only [phase6Residual,digits,exitCarry,List.reverse_nil,
      List.nil_append,List.zipWith_cons_cons,List.zipWith_nil_left,
      List.length_cons,List.length_nil,List.length_append] at hlen
    omega
  | cons n K =>
    have hn18 : n≤18 := hG n List.mem_cons_self
    have hK : bounded K := by
      intro x hx
      exact hG x (List.mem_cons_of_mem n hx)
    let c := exitCarry K.reverse 0
    have hc : c≤1 := exit_bound K.reverse 0 (by decide)
      (fun x hx => hK x (List.mem_reverse.mp hx))
    have hrev : exitCarry (n::K).reverse 0=(n+c)/10 := by
      simp only [List.reverse_cons,exit_append,exitCarry,c]
    have hcell : (n+m/10)%10+(m+(n+c)/10)%10=d+4 := by
      have he := congrArg (fun W : List Nat => W.headD 0) hfull
      have he' : (phase6Residual (n::K) m).headD 0=d+4 := by
        simpa only [List.cons_append,List.headD_cons] using he
      change (n+m/10)%10+(m+exitCarry (n::K).reverse 0)%10=d+4 at he'
      simpa only [hrev] using he'
    have hq : (n+c)/10≤1 := by omega
    have hn : n=d ∨ n=d+9 := by
      apply ffba_phase6_digit_preimage n c d hn18 hc hd8
      rcases hm with rfl|rfl
      · left
        simp only [Nat.reduceDiv,Nat.add_zero] at hcell
        omega
      · right
        simp only [Nat.reduceDiv] at hcell
        omega
    have hk : (n+m/10)/10=n/10 := by
      rcases hm with rfl|rfl <;> rcases hn with rfl|rfl <;> omega
    have hraw := ffba_next_head_residual_cons K n m hk
    have htail : phase6Residual K n=F++[4] := by
      have he := congrArg List.tail hfull
      simpa only [hraw,List.cons_append,List.tail_cons] using he
    have hb := residual_small_pad_lower K n d hK hd hd8 hn
    have hFb : d≤F.headD 0+1 ∧ (n=d → d≤F.headD 0) := by
      rw [htail] at hb
      cases F with
      | nil => exact False.elim (hFne rfl)
      | cons f H =>
        simpa only [List.cons_append,List.headD_cons] using hb
    exact ⟨n,K,hK,rfl,hn,hk,htail,hFb.1,hFb.2⟩

end PhaseSevenElevenNextLower

/-- The source cells belong to the original Q6 and the same displayed
Q7 suffix. No new carry or independent residual witness is chosen. -/
theorem returning_phase7_eleven_complete_fourth_lower
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (d : Nat) (hd : 1≤d) (hd8 : d≤8)
    (F : List Nat) (hFne : F≠[]) (hrow7 : Q 7=8::11::(d+4)::F) :
    ∃ a m n K, Q 6=a::m::n::K ∧
      (a=7 ∨ a=16) ∧ (m=4 ∨ m=13) ∧ (n=d ∨ n=d+9) ∧
      bounded K ∧ PhaseSixSevenComplete.phase6Residual K n=F++[4] ∧
      d≤F.headD 0+1 ∧ (n=d → d≤F.headD 0) := by
  have hs : (Q 7).tail.headD 0=4+7 := by
    simp only [hrow7,List.tail_cons,List.headD_cons]
  obtain ⟨U,a,A,hU,hUne,h7,hUr,hUf,h8,h8f,hA,hAne,h6word,ha,
      hmap6,hfull6,h6f,h6r,m,G,hG,hAword,hm,hpeel,hphysical⟩ :=
    returning_phase7_complete_next_head_bound Q h 4 (by decide) (by decide) hs
  have hUword : U=11::(d+4)::F :=
    (List.cons.inj (h7.symm.trans hrow7)).2
  have hfull : PhaseSixSevenComplete.phase6Residual G m=((d+4)::F)++[4] := by
    simpa only [hUword,List.tail_cons] using hpeel
  obtain ⟨n,K,hK,hGword,hn,hquot,hnext,hlower,hsmall⟩ :=
    PhaseSevenElevenNextLower.four_thirteen_complete_next_lower
      G F m d hG hFne hd hd8 hm hfull
  have h6new : Q 6=a::m::n::K := by
    simpa only [hAword,hGword] using h6word
  exact ⟨a,m,n,K,h6new,ha,hm,hn,hK,hnext,hlower,hsmall⟩

#print axioms PhaseSevenElevenNextLower.four_thirteen_complete_next_lower
#print axioms returning_phase7_eleven_complete_fourth_lower
end UniformCapLeftTailDynamics
