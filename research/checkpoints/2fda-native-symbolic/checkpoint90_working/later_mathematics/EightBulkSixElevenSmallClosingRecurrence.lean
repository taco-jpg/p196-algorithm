import P196.NeutralNineCap.EightBulkClosingSmallPairPredecessors
import P196.NeutralNineCap.EightBulkSixElevenSmallPairIntersection

/-! The four surviving genuine original pairs retain a same-length inner
closing recurrence, including the distinct T9 and T14 reverse inlets. -/
namespace NeutralNineCap.EightBulkSixElevenSmallClosingRecurrence
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkSixElevenTenThreeFivesClosing

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def RootProfile (k : Nat) (R : Nat → List Nat) (P : List Nat) : Prop :=
  ∃ Q W L : List Nat, ∃ v u t : Nat,
    P=Q++[v,u] ∧
    EightBulkSixElevenSmallPairIntersection.PairOptions v u (exitCarry Q 1) ∧
    (t=2 ∨ t=11) ∧
    word (304*k-2)++R (304*k-2)=W++[9,3,t,12,9,2,9,10] ∧
    exitCarry W 1=1 ∧
    word (304*k-1)++R (304*k-1)=L++[13,5,5,2,12,12,0] ∧
    exitCarry L 0=0 ∧
    L=window W 1 0 [0] [highA 302] [] ∧
    aligned L 0 1=[9]++P ∧ W.length=P.length ∧
    EightBulkClosingSmallPairPredecessors.PrefixProfile Q W L v u (highA 302)

private theorem tail_choice (v u c : Nat)
    (h : EightBulkSixElevenSmallPairIntersection.PairOptions v u c) :
    EightBulkClosingSmallPairPredecessors.TailChoice v u := by
  rcases h with ⟨hu,hv⟩|⟨hu,hv⟩
  · exact Or.inl ⟨hu,hv⟩
  · rcases hv with hv|⟨hv,_hc⟩
    · exact Or.inr ⟨hu,Or.inl hv⟩
    · exact Or.inr ⟨hu,Or.inr hv⟩

theorem returning_full_six_eleven_small_closing_recurrence
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : word 0++R 0=P++[6,11,10,5,5,5,1,4]) :
    RootProfile k R P := by
  obtain ⟨Q,v,u,hPQ,hoptions⟩ :=
    EightBulkSixElevenSmallPairIntersection.returning_full_six_eleven_small_pair_exists
      k R hk h P hroot
  obtain ⟨W,L,t,ht,hW,hW1,hL,hL0,hwindow,hprefix,hlen⟩ :=
    returning_full_six_eleven_closing k R hk h P hroot
  obtain ⟨hXb,hYb,_,_,_⟩ := existingOddTenActualClosingWindows k R hk h
  have hWb : bounded W := fun a ha => hXb a (by
    rw [hW]
    exact List.mem_append_left _ ha)
  have hLb : bounded L := fun a ha => hYb a (by
    rw [hL]
    exact List.mem_append_left _ ha)
  have hlen2 : W.length=Q.length+2 := by
    simpa only [hPQ,List.length_append,List.length_cons,List.length_nil,Nat.reduceAdd] using hlen
  have hprefix' : aligned L 0 1=([9]++Q)++[v,u] := by
    simpa only [hPQ,List.append_assoc] using hprefix
  have hrec := EightBulkClosingSmallPairPredecessors.closing_small_pair_predecessors
    Q W L v u (highA 302) (tail_choice v u (exitCarry Q 1) hoptions)
    hWb hLb hlen2 hW1 hL0 hwindow hprefix'
  exact ⟨Q,W,L,v,u,t,hPQ,hoptions,ht,hW,hW1,hL,hL0,hwindow,hprefix,hlen,hrec⟩

theorem returning_cap_six_eleven_small_closing_recurrence
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : R 0=P++[6,11,10,5,5,5,1,4]) :
    RootProfile k R (word 0++P) := by
  have hfull : word 0++R 0=(word 0++P)++[6,11,10,5,5,5,1,4] := by
    rw [hroot,List.append_assoc]
  exact returning_full_six_eleven_small_closing_recurrence k R hk h (word 0++P) hfull

#print axioms returning_full_six_eleven_small_closing_recurrence
#print axioms returning_cap_six_eleven_small_closing_recurrence
end NeutralNineCap.EightBulkSixElevenSmallClosingRecurrence
