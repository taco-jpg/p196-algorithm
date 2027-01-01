import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortySixFiftyComplete
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.DomainCertificate

/-! Remove the terminal14 collar from the complete actual phase46 word.
The same-U outlet1 is reused from the accepted all-phase last-cell domain. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFortyHeadExclusion PhaseFortyOneFortyFiveComplete
open PhaseFortySixFiftyComplete
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFortySixInnerWord

/-- Exact complete-word factor, including the empty V case. -/
theorem phase46_fourteen_factor
    (V : List Nat) (hV : bounded V) :
    phase46Prefix (V++[14])=phase46Prefix V++[10] := by
  have hv : exitCarry V 1≤1 := exit_bound V 1 (by decide) hV
  have hq : (14+exitCarry V 1)/10=1 := by omega
  have hm : (14+exitCarry V 1)%10=4+exitCarry V 1 := by omega
  have hlo : digits (V++[14]) 1=digits V 1++[4+exitCarry V 1] := by
    simp [digits_append,digits,hm]
  have hex : exitCarry (V++[14]) 1=1 := by
    simp [exit_append,exitCarry,hq]
  have hhi : (digits (V++[14]).reverse 1).reverse=
      (digits V.reverse 1).reverse++[5] := by
    simp [List.reverse_append,digits]
  have hxr : exitCarry (V++[14]).reverse 1=exitCarry V.reverse 1 := by
    simp [List.reverse_append,exitCarry]
  have hlen : (digits V 1++[4+exitCarry V 1]).length=
      ((6+exitCarry V.reverse 1)::(digits V.reverse 1).reverse).length := by
    simp [digits_length]
  have hj := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁' := [5]) (l₂' := [5]) hlen
  unfold phase46Prefix
  rw [hlo,hex,hhi,hxr]
  simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil,
    List.zipWith_cons_cons,List.zipWith_nil_left,Nat.reduceAdd] using hj

abbrev FortySixInnerTrace (Q : Nat → List Nat) : Prop :=
  ∃ U : List Nat,
    Q 45=8::U ∧ bounded U ∧ U≠[] ∧
    exitCarry U.reverse 1=0 ∧ exitCarry U 0=1 ∧
    Q 46=N152CarrySeparation.NeutralRunInverse.aligned U 0 1++[14] ∧
    Q 47=phase46Prefix (N152CarrySeparation.NeutralRunInverse.aligned U 0 1)

theorem returning_phase46_inner_word
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) :
    PhaseThirtyOneThirtyEightTrace Q ∧
      PhaseThirtySevenFortyTerminalTrace Q ∧ FortyHeadTrace Q ∧
      FortyOneFortyFiveTrace Q ∧ FortySixFiftyTrace Q ∧
      FortySixInnerTrace Q := by
  have hprior := returning_phase46_fifty_complete Q h
  have hsave := hprior.2.2.2.2
  obtain ⟨hEdges,U,h45,hU,hUne,hUr,h45r,h46,hb46,hb47,hb48,hb49,hb50,
    hmap46,h47f,h47r,h48,hmap48,h49f,h49r,h50,hmap50⟩ := hsave
  have hdomain := UniformCapLeftTailDomains.returning_left_domain
    (⟨0,by decide⟩ : Fin 2) Q h (⟨46,by decide⟩ : Fin 228)
  change (Q 46).getLastD 0∈[14] at hdomain
  have hlast : (Q 46).getLastD 0=14 := by
    simpa only [List.mem_singleton] using hdomain
  have hUf : exitCarry U 0=1 := by
    rw [h46,List.getLastD_concat] at hlast
    omega
  have h46exact : Q 46=N152CarrySeparation.NeutralRunInverse.aligned U 0 1++[14] := by
    simpa only [hUf,Nat.reduceAdd] using h46
  have hV : bounded (N152CarrySeparation.NeutralRunInverse.aligned U 0 1) := by
    intro x hx
    have hx46 : x∈Q 46 := by
      rw [h46exact]
      exact List.mem_append_left _ hx
    exact hb46 x hx46
  have hp := phase46_fourteen_factor
    (N152CarrySeparation.NeutralRunInverse.aligned U 0 1) hV
  have hcancel : phase46Prefix
      (N152CarrySeparation.NeutralRunInverse.aligned U 0 1)++[10]=Q 47++[10] :=
    hp.symm.trans (by simpa only [h46exact] using hmap46)
  have h47exact : Q 47=phase46Prefix
      (N152CarrySeparation.NeutralRunInverse.aligned U 0 1) :=
    (List.append_cancel_right hcancel).symm
  have hnew : FortySixInnerTrace Q :=
    ⟨U,h45,hU,hUne,hUr,hUf,h46exact,h47exact⟩
  exact ⟨hprior.1,hprior.2.1,hprior.2.2.1,hprior.2.2.2.1,
    hprior.2.2.2.2,hnew⟩

#print axioms phase46_fourteen_factor
#print axioms returning_phase46_inner_word
end PhaseFortySixInnerWord
end UniformCapLeftTailDynamics
