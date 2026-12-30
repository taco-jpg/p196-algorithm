import P196.N76LiteralBridge.EightCells

/-! Margins for a backward dependency interval in coordinates adjusted
by the cumulative left crop. The right margin is scaled by seven. -/
namespace N76LiteralBridge.FlatComplete
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge.IntegerRows N76LiteralBridge.FrozenVector
open N76LiteralBridge.FlatValuation N228Construction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

def marginL (t x : Nat) := (t%2+x%8)%2

def marginR (t x : Nat) :=
  (if t%2 = 0 then [3,4,5,6,7,8,9,3] else [0,0,1,2,3,4,5,6]).getD (x%8) 0

theorem margin_bounds (t x : Nat) :
    marginL t x ≤ 1 ∧ marginR t x ≤ 9 := by
  have h : ∀ p : Fin 2, ∀ r : Fin 8, marginR p.val r.val ≤ 9 := by decide +kernel
  refine ⟨by unfold marginL; omega, ?_⟩
  have e := h ⟨t%2,by omega⟩ ⟨x%8,by omega⟩
  simpa only [marginR,Nat.mod_mod] using e

theorem margin_step (t x z : Nat) (hl : 2 ≤ z + reachL t x)
    (hr : z ≤ 2 + reachR t x) :
    2 + marginL t (x+6+z) ≤ 1 + marginL (t+1) x + z ∧
      7*z + marginR t (x+6+z) ≤ 18 + marginR (t+1) x := by
  have h : ∀ p : Fin 2, ∀ r : Fin 8, ∀ w : Fin 4,
      2 ≤ w.val + reachL p.val r.val → w.val ≤ 2 + reachR p.val r.val →
      2 + marginL p.val (r.val+6+w.val) ≤ 1 + marginL (p.val+1) r.val + w.val ∧
      7*w.val + marginR p.val (r.val+6+w.val) ≤ 18 + marginR (p.val+1) r.val := by
    decide +kernel
  have hz : z < 4 := by unfold reachR at hr; split at hr <;> omega
  have e := h ⟨t%2,by omega⟩ ⟨x%8,by omega⟩ ⟨z,hz⟩
    (by simpa only [reachL,Nat.mod_mod] using hl)
    (by simpa only [reachR,Nat.mod_mod] using hr)
  simpa only [marginL,marginR,Nat.mod_mod,show (x%8+6+z)%8=(x+6+z)%8 by omega,
    show (t%2+1)%2=(t+1)%2 by omega] using e

theorem margin_parent (t x y j p : Nat) (hxy : x+p = y+j)
    (hl : j ≤ p + reachL t x) (hr : p ≤ j + reachR t x) :
    j + marginL t y ≤ 1 + marginL (t+1) x + p ∧
    7*p + marginR t y ≤ 4 + marginR (t+1) x + 7*j := by
  have hL : reachL t x ≤ 2 := by unfold reachL; split <;> omega
  let z := p+2-j
  have hzp : z+j = p+2 := by dsimp [z]; omega
  obtain ⟨a,b⟩ := margin_step t x z (by omega) (by omega)
  have he : (x+6+z)%8 = y%8 := by omega
  have h1 : marginL t (x+6+z) = marginL t y := by unfold marginL; rw [he]
  have h2 : marginR t (x+6+z) = marginR t y := by unfold marginR; rw [he]
  rw [h1] at a
  rw [h2] at b
  omega

#print axioms margin_bounds
#print axioms margin_step
#print axioms margin_parent
end N76LiteralBridge.FlatComplete
