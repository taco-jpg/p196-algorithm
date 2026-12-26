import Lean.PrivateName
import P196.NeutralNineCap.EightBulkFifteenFiveFiveExclusion

/-! The original [7,5,5,1,4] branch has predecessor at least6.
Both closing prefixes are from the same returned family. The two
private list identities are reused from FifteenFiveFiveExclusion. -/
namespace NeutralNineCap.EightBulkSevenFiveFivePredecessors
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkFiveFiveClosing

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "existingSevenFiveFivePaddedWindow" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFifteenFiveFiveExclusion
    `NeutralNineCap.EightBulkFifteenFiveFiveExclusion.padded_window_append))
macro "existingSevenFiveFiveAlignedReset" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFifteenFiveFiveExclusion
    `NeutralNineCap.EightBulkFifteenFiveFiveExclusion.aligned_zero_reset_last))

private theorem seven_closing_values (a q n : Nat)
    (h : ClosingOptions 7 a q n) : a=13 ∧ n=0 := by
  rcases h with h5|h6|h7|h9a|h9b|h14|h15|h16|h18 <;> omega

private theorem thirteen_mod (q : Nat) (hq : q≤1) :
    (13+q)%10=3+q := by omega

private theorem positive_extended_length (p u v : Nat)
    (hv : v=u+1) (hp : v=1+(p+1)) : 0<u := by omega

private theorem doubled_three_lower (q m e : Nat) :
    6≤2*(3+q+m)+e := by omega

/-- The root predecessor is read from the same actual final aligned
prefix; no independently selected carry or shorter return is used. -/
theorem returning_full_seven_five_five_predecessor_lower
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (u : Nat)
    (hroot : word 0++R 0=P++[u,7,5,5,1,4]) : 6≤u := by
  have hs : word 0++R 0=(P++[u])++[7,5,5,1,4] := by
    simpa only [List.append_assoc,List.singleton_append] using hroot
  obtain ⟨U,V,a,hX,_,_,_,hV,hprefix,hopts⟩ :=
    returning_full_five_five_extended_closing k R hk h (P++[u]) 7 hs
  obtain ⟨ha13,hn0⟩ :=
    seven_closing_values a (exitCarry U 1) (exitCarry V 0) hopts
  subst a
  obtain ⟨hXb,_,_,_,_⟩ := existingClosingActualWindows k R hk h
  have hUb : bounded U := fun z hz => hXb z (by
    rw [hX]
    exact List.mem_append_left _ hz)
  let q := exitCarry U 1
  have hq : q≤1 := exit_bound U 1 (by decide) hUb
  change V=window U 1 1 [(13+q)%10] [highA 302] [] at hV
  rw [thirteen_mod q hq] at hV
  have hprefix' : aligned V 0 0=[9]++(P++[u]) := by
    simpa only [Nat.reduceMod,Nat.reduceAdd,Nat.reduceDiv] using hprefix
  have hVlen : V.length=U.length+1 := by
    rw [hV]
    simp [window,digits_length,Nat.add_comm]
  have hVPlen : V.length=1+(P.length+1) := by
    have hh := congrArg List.length hprefix'
    simpa [NeutralRunInverse.aligned,digits_length,
      Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hh
  have hUpos : 0<U.length :=
    positive_extended_length P.length U.length V.length hVlen hVPlen
  have hUne : U≠[] := by
    intro hz
    simp only [hz,List.length_nil] at hUpos
    exact (by decide : ¬(0<0)) hUpos
  rcases List.eq_nil_or_concat U with hz|⟨S,t,hU⟩
  · exact False.elim (hUne hz)
  · rw [List.concat_eq_append] at hU
    let T := window S 1 ((t+1)/10)
      [(t+exitCarry S 1)%10] [highA 302] []
    let D := 3+q+(t+1)%10
    have hVT : V=T++[D] := by
      calc
        V=window U 1 1 [3+q] [highA 302] [] := hV
        _=window (S++[t]) 1 1 [3+q] [highA 302] [] := by rw [hU]
        _=T++[D] := existingSevenFiveFivePaddedWindow S t 1 (3+q) (highA 302)
    have hreset : (D+exitCarry T 0)/10=0 := by
      have hh := hn0
      rw [hVT,exit_append] at hh
      simpa only [exitCarry] using hh
    have heq : aligned T 0 0++[2*D+exitCarry T 0]=([9]++P)++[u] := by
      calc
        aligned T 0 0++[2*D+exitCarry T 0] =
            aligned (T++[D]) 0 0 :=
          (existingSevenFiveFiveAlignedReset T D hreset).symm
        _=aligned V 0 0 := by rw [hVT]
        _=[9]++(P++[u]) := hprefix'
        _=([9]++P)++[u] := by rw [List.append_assoc]
    have hu : 2*D+exitCarry T 0=u := by
      have hh := congrArg (fun L : List Nat => L.getLastD 0) heq
      simpa only [List.getLastD_concat] using hh
    rw [←hu]
    exact doubled_three_lower q ((t+1)%10) (exitCarry T 0)

theorem returning_cap_seven_five_five_predecessor_lower
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (u : Nat)
    (hroot : R 0=P++[u,7,5,5,1,4]) : 6≤u := by
  apply returning_full_seven_five_five_predecessor_lower k R hk h (word 0++P) u
  simp only [hroot,List.append_assoc]

theorem no_returning_full_zero_seven_five_five
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : word 0++R 0=P++[0,7,5,5,1,4]) : False := by
  have hu := returning_full_seven_five_five_predecessor_lower k R hk h P 0 hroot
  exact (by decide : ¬(6≤0)) hu

theorem no_returning_cap_zero_seven_five_five
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : R 0=P++[0,7,5,5,1,4]) : False := by
  apply no_returning_full_zero_seven_five_five k R hk h (word 0++P)
  simp only [hroot,List.append_assoc]

#print axioms returning_full_seven_five_five_predecessor_lower
#print axioms returning_cap_seven_five_five_predecessor_lower
#print axioms no_returning_full_zero_seven_five_five
#print axioms no_returning_cap_zero_seven_five_five
end NeutralNineCap.EightBulkSevenFiveFivePredecessors
