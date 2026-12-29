import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtySixCommonInverseSources
import P196.UniformCapLeftTailDynamics.RootEightPhaseFourteenThirtySmallOnePrefixInverse
import Lean.PrivateName

/-! The shared seventh output10/15 keeps the SAME complete terminal4 scan.
Only carry-bit case splits are used; there is no scalar search or census.
SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
macro "seven_next_odd_choices" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseThirtySixCommonInverseSources
    `UniformCapLeftTailDynamics.PhaseThirtySixCommonInverseSources.odd_source_state_choices))
namespace PhaseTwentyFourSevenNextTenFifteenSources

theorem even_source_state_choices
    (a i r b : Nat) (ha : a≤18) (hi : i≤1) (hr : r≤1)
    (hb : b=2 ∨ b=4 ∨ b=6 ∨ b=8)
    (hstate : (a+r)%10+(a+i)/10=b+r) :
    (a=b ∨ a=b+9) ∧ (a+i)/10=a/10 := by
  have hbLo : 1≤b := by omega
  have hbHi : b≤8 := by omega
  have hiBit : (a+i)/10=0 ∨ (a+i)/10=1 := by omega
  have hrBit : (a+r)/10=0 ∨ (a+r)/10=1 := by omega
  rcases hiBit with hiBit|hiBit <;>
    rcases hrBit with hrBit|hrBit <;>
    constructor <;> omega

theorem phase24_seventh_image_sources
    (F V : List Nat) (i y : Nat) (hF : bounded F) (hi : i≤1)
    (hy : y=10 ∨ y=15)
    (hscan : (y::V)++[4]=paddedScan F i 0 (7-i+exitCarry F.reverse 0) 2) :
    (y::V)++[4]=paddedScan F i 0 (7-i+exitCarry F.reverse 0) 2 ∧
      ∃ f H, F=f::H ∧ bounded H ∧ f≤18 ∧
        V++[4]=paddedScan H ((f+i)/10) 0 ((f+exitCarry H.reverse 0)%10) 2 ∧
        ((y=10 ∧ (f=3 ∨ f=12) ∧ (f+exitCarry H.reverse 0)/10=f/10) ∨
         (y=15 ∧ (f=8 ∨ f=17) ∧ (f+exitCarry H.reverse 0)/10=f/10)) := by
  have hFne : F≠[] := by
    intro hn
    have hh : y=(2+i)+(7-i) := by
      simpa only [hn,paddedScan,digits,exitCarry,List.reverse_nil,
        List.nil_append,List.zipWith_cons_cons,List.zipWith_nil_left,
        List.cons_append,List.headD_cons,Nat.add_zero] using
        congrArg (fun X : List Nat => X.headD 0) hscan
    rcases hy with h10|h15 <;> omega
  obtain ⟨f,H,hFshape⟩ : ∃ f H, F=f::H := by
    cases F with
    | nil => exact False.elim (hFne rfl)
    | cons f H => exact ⟨f,H,rfl⟩
  have hf : f≤18 := hF f (by rw [hFshape]; exact List.mem_cons_self)
  have hH : bounded H := by
    intro x hx
    apply hF x
    rw [hFshape]
    exact List.mem_cons_of_mem f hx
  let r := exitCarry H.reverse 0
  have hr : r≤1 := exit_bound H.reverse 0 (by decide)
    (fun x hx => hH x (List.mem_reverse.mp hx))
  have hcells : y::(V++[4])=
      ((f+i)%10+(7-i+(f+r)/10))::
        paddedScan H ((f+i)/10) 0 ((f+r)%10) 2 := by
    have hh := hscan
    rw [hFshape,padded_scan_cons] at hh
    simpa only [List.cons_append,List.reverse_cons,exit_append,exitCarry,r] using hh
  have hhead : y=(f+i)%10+(7-i+(f+r)/10) := (List.cons.inj hcells).1
  have hcut : V++[4]=paddedScan H ((f+i)/10) 0 ((f+r)%10) 2 :=
    (List.cons.inj hcells).2
  rcases hy with hy10|hy15
  · have hs : (f+i)%10+(f+r)/10=3+i := by omega
    have hc := seven_next_odd_choices f r i 3 hf hr hi
      (Or.inr (Or.inl rfl)) hs
    have hrows : (f=3 ∨ f=12) ∧ (f+r)/10=f/10 := by
      simpa only [Nat.reduceAdd] using hc
    exact ⟨hscan,f,H,hFshape,hH,hf,hcut,Or.inl ⟨hy10,hrows⟩⟩
  · have hs : (f+i)%10+(f+r)/10=8+i := by omega
    have hc := even_source_state_choices f r i 8 hf hr hi
      (Or.inr (Or.inr (Or.inr rfl))) hs
    have hrows : (f=8 ∨ f=17) ∧ (f+r)/10=f/10 := by
      simpa only [Nat.reduceAdd] using hc
    exact ⟨hscan,f,H,hFshape,hH,hf,hcut,Or.inr ⟨hy15,hrows⟩⟩

#print axioms even_source_state_choices
#print axioms phase24_seventh_image_sources
end PhaseTwentyFourSevenNextTenFifteenSources
end UniformCapLeftTailDynamics
