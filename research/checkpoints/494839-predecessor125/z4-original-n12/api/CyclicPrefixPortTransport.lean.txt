import P196.W20ScalarT240.CyclicPrefixPhysical
import P196.W20ScalarT240.PrefixTransport
import P196.W20ScalarT240.Terminal53ResidualFirstLeaf

/-! Reuse of identical exterior-port checkers over the bounded 16/20-edge
windows. Unknown rows and their actual inward carries are not identified
between laps. The explicit time bound prevents a physical seam crossing. -/
namespace W20ScalarT240.CyclicPrefixPortTransport
open ExceptionalPrefix CyclicPrefixPhysical OuterThird51 Outer53ResidualCover
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

theorem headDomain_add80 (t : Nat) :
    headDomain (t+80)=headDomain t := by
  have h80 : (t+80)%80=t%80 := by omega
  have h8 : (t+80)%8=t%8 := by omega
  have hc : cut (t+80)%20=cut t%20 := by
    unfold cut
    omega
  simp only [headDomain,h80,leftRow,h8,hc]

theorem prefixNext_add80 (t : Nat) (src : List Nat) (c : Nat) :
    prefixNext (t+80) src c=prefixNext t src c := by
  have h4 : (t+80)%4=t%4 := by omega
  simp only [prefixNext,advance,h4,partialRaw_add80]

theorem cyclicPrefixChainB_add80 (n t : Nat) (src : List Nat)
    (ht : t+n<160) :
    cyclicPrefixChainB n (t+80) src=cyclicPrefixChainB n t src := by
  induction n generalizing t src with
  | zero => rfl
  | succ n ih =>
    simp only [cyclicPrefixChainB]
    apply congrArg (fun f : Nat → Bool => ([0,1] : List Nat).any f)
    funext c
    dsimp only
    rw [prefixNext_add80]
    have hnext80 : (t+80+1)%240=t+1+80 := by omega
    have hnext0 : (t+1)%240=t+1 := by omega
    rw [hnext80,hnext0,headDomain_add80]
    rw [partialEdgeB_add80 t src (prefixNext t src c) c (by omega)]
    rw [ih (t+1) (prefixNext t src c) (by omega)]

theorem cyclicPrefixChainB_add160 (n t : Nat) (src : List Nat)
    (ht : t+n<80) :
    cyclicPrefixChainB n (t+160) src=cyclicPrefixChainB n t src := by
  have h1 := cyclicPrefixChainB_add80 n (t+80) src (by omega)
  have h0 := cyclicPrefixChainB_add80 n t src (by omega)
  have he : t+80+80=t+160 := by omega
  rw [he] at h1
  exact h1.trans h0

theorem coverB_add80 (t y z x w : Nat) (ht : t+20<160) :
    coverB (t+80) y z x w=coverB t y z x w := by
  have h16 (src : List Nat) :=
    cyclicPrefixChainB_add80 16 t src (by omega)
  have h20 (src : List Nat) :=
    cyclicPrefixChainB_add80 20 t src ht
  simp only [coverB,h16,h20]

theorem coverB_133_eq_53 (y z x w : Nat) :
    coverB 133 y z x w=coverB 53 y z x w := by
  exact coverB_add80 53 y z x w (by decide)

theorem coverB_213_eq_53 (y z x w : Nat) :
    coverB 213 y z x w=coverB 53 y z x w := by
  have h1 := coverB_add80 133 y z x w (by decide)
  have h0 := coverB_add80 53 y z x w (by decide)
  exact h1.trans h0

#print axioms headDomain_add80
#print axioms prefixNext_add80
#print axioms cyclicPrefixChainB_add80
#print axioms cyclicPrefixChainB_add160
#print axioms coverB_add80
#print axioms coverB_133_eq_53
#print axioms coverB_213_eq_53
end W20ScalarT240.CyclicPrefixPortTransport
