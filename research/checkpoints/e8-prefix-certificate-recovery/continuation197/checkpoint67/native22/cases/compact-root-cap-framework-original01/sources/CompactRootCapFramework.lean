import CompactFreeOddRootBridge
import CompactVariableRoot
import CompactRootZeroLayer
import CompactRootTurnMerge
namespace Rec0Rotation.CompactRootCapFramework
open W20Spatial
open Rec0Rotation.CompactRootPredecessor
open Rec0Rotation.CompactFreeOddRootBridge
set_option autoImplicit false
set_option Elab.async false

inductive Core : (Time80 → Port) → Prop
  | root (f : Block → Bit) : Core (CompactVariableRoot.rootFamily f)
  | branchZero : Core CompactRootZeroLayer.branchZeroInner
  | branchOne : Core CompactRootSecondLayer.branchOneInner
  | fourth (v : Block → Bit) : Core (CompactRootOneThirdLayer.fourthProfile v)
  | turn (f : Block → Bit) : Core (CompactRootOneFourthLayer.turnProfile f)
  | merge : Core CompactRootTurnMerge.mergeProfile

def Path (n : Nat) (P : Nat → Time80 → Port) (X : Nat → Time80 → Nat) : Prop :=
  ∀ i, i<n → Link (liftEighty (P (i+1))) (liftEighty (X i)) (liftEighty (P i))
def Safe (p : Time80 → Port) (n : Nat) : Prop :=
  ∀ (P : Nat → Time80 → Port) (X : Nat → Time80 → Nat),
    P 0=p → Path n P X → liftEighty (P n)≠zeroDonorProfile
def ShorterSafe (n : Nat) : Prop :=
  ∀ k, k<n → ∀ p, Core p → Safe p k

theorem terminal_ne_of_shorter (n k : Nat)
    (P : Nat → Time80 → Port) (X : Nat → Time80 → Nat)
    (hs : ShorterSafe n) (hk : 0<k) (hkn : k≤n)
    (hc : Core (P k)) (hp : Path n P X) :
    liftEighty (P n)≠zeroDonorProfile := by
  have hsafe := hs (n-k) (by omega) (P k) hc
  have hshift : Path (n-k) (fun i => P (k+i)) (fun i => X (k+i)) := by
    intro i hi
    simpa only [Nat.add_assoc] using hp (k+i) (by omega)
  have hout := hsafe (fun i => P (k+i)) (fun i => X (k+i))
    (by simp only [Nat.add_zero]) hshift
  have he : k+(n-k)=n := by omega
  simpa only [he] using hout

theorem core_safe_from_step
    (hstep : ∀ n, ShorterSafe n → ∀ p, Core p → Safe p n) :
    ∀ n p, Core p → Safe p n := by
  have bounded : ∀ N, ∀ n, n≤N → ∀ p, Core p → Safe p n := by
    intro N
    induction N with
    | zero =>
      intro n hn p hc
      have hz : n=0 := by omega
      subst n
      exact hstep 0 (by intro k hk q hq; omega) p hc
    | succ N ih =>
      intro n hn p hc
      apply hstep n ?_ p hc
      intro k hk q hq
      exact ih k (by omega) q hq
  intro n p hc
  exact bounded n n (Nat.le_refl n) p hc

#print axioms terminal_ne_of_shorter
#print axioms core_safe_from_step
end Rec0Rotation.CompactRootCapFramework
