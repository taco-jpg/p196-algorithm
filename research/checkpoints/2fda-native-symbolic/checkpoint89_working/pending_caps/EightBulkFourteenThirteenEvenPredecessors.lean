import P196.NeutralNineCap.EightBulkEvenClosingPredecessor
import P196.NeutralNineCap.EightBulkClosingSmallPairPredecessors
import P196.NeutralNineCap.EightBulkSixElevenTenThreeFivesClosing

/-! The uniform closing predecessor bound transported to the same
original return before(14,13). No opening-prefix carry is substituted. -/
namespace NeutralNineCap.EightBulkFourteenThirteenEvenPredecessors
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
open NeutralNineCap.EightBulkSixElevenTenThreeFivesClosing

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private theorem fourteen_inner (z c T d : Nat)
    (h : EightBulkClosingSmallPairPredecessors.InnerOptions z c T d 14 13) :
    T=7 ∧ d=0 ∧ (z=0 ∨ (z=9 ∧ c=1)) := by
  rcases h with h13|h0|h9|h14
  · exact ⟨h13.2.2.1,by omega,h13.2.2.2.2⟩
  · exact False.elim ((by decide : (13:Nat)≠18) h0.1)
  · exact False.elim ((by decide : (13:Nat)≠18) h9.1)
  · exact False.elim ((by decide : (13:Nat)≠18) h14.1)

theorem returning_full_fourteen_thirteen_even_predecessor
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (Q : List Nat) (q b : Nat) (hb1 : 1≤b) (hb9 : b≤9)
    (hroot : word 0++R 0=Q++[q,2*b,14,13,6,11,10,5,5,5,1,4]) :
    2*b≤q+1 := by
  let P := Q++[q,2*b]
  have hroot6 : word 0++R 0=(P++[14,13])++[6,11,10,5,5,5,1,4] := by
    simpa only [P,List.append_assoc,List.cons_append,List.nil_append] using hroot
  obtain ⟨W,L,_t,_ht,hWrow,hWone,hLrow,hLzero,hwindow,haligned,hlen⟩ :=
    returning_full_six_eleven_closing k R hk h (P++[14,13]) hroot6
  obtain ⟨hXb,hYb,_,_,_⟩ := existingOddTenActualClosingWindows k R hk h
  have hWb : bounded W := fun a ha => hXb a (by
    rw [hWrow]
    exact List.mem_append_left _ ha)
  have hLb : bounded L := fun a ha => hYb a (by
    rw [hLrow]
    exact List.mem_append_left _ ha)
  have hlen2 : W.length=P.length+2 := by
    simpa only [List.length_append,List.length_cons,List.length_nil,Nat.reduceAdd] using hlen
  have haligned2 : aligned L 0 1=([9]++P)++[14,13] := by
    simpa only [List.append_assoc] using haligned
  have hchoice : EightBulkClosingSmallPairPredecessors.TailChoice 14 13 :=
    Or.inl ⟨rfl,Or.inl rfl⟩
  have hclosing := EightBulkClosingSmallPairPredecessors.closing_small_pair_predecessors
    P W L 14 13 (highA 302) hchoice hWb hLb hlen2 hWone hLzero hwindow haligned2
  obtain ⟨Z,M,z,_w,A,_t2,_hW2,_hL2,hMwindow,hZlen,hZb,hMb,hA,_hwt,hopt⟩ := hclosing
  have hselect := fourteen_inner z (exitCarry Z 1) A (exitCarry M 0) hopt
  have hZlen2 : Z.length=Q.length+2 := by
    simpa only [P,List.length_append,List.length_cons,List.length_nil,Nat.reduceAdd] using hZlen
  have hAeven : aligned M 0 0=([9]++Q)++[q,2*b] := by
    simpa only [hselect.1,Nat.reduceDiv,P,List.append_assoc] using hA
  exact EightBulkEvenClosingPredecessor.closing_even_predecessor_lower
    Z M Q z q b (highA 302) hb1 hb9 hZb hMb hZlen2 hMwindow
    hselect.2.1 hselect.2.2 hAeven

theorem returning_cap_fourteen_thirteen_even_predecessor
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (Q : List Nat) (q b : Nat) (hb1 : 1≤b) (hb9 : b≤9)
    (hroot : R 0=Q++[q,2*b,14,13,6,11,10,5,5,5,1,4]) :
    2*b≤q+1 := by
  have hfull : word 0++R 0=(word 0++Q)++[q,2*b,14,13,6,11,10,5,5,5,1,4] := by
    rw [hroot,List.append_assoc]
  exact returning_full_fourteen_thirteen_even_predecessor
    k R hk h (word 0++Q) q b hb1 hb9 hfull

#print axioms returning_full_fourteen_thirteen_even_predecessor
#print axioms returning_cap_fourteen_thirteen_even_predecessor
end NeutralNineCap.EightBulkFourteenThirteenEvenPredecessors
