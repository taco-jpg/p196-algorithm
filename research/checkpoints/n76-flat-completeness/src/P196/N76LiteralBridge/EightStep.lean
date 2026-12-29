import P196.N76LiteralBridge.InteriorMotion
import P196.N76LiteralBridge.EightCells

/-! Local propagation at a single protected target coefficient.
Both entering bits come from the actual accepted source word. -/
namespace N76LiteralBridge.FlatComplete
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge.IntegerRows N76LiteralBridge.FrozenVector
open N76LiteralBridge.FlatValuation N228Construction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

theorem eight_step (Q : Nat → List Nat) (h : First228 Q) (s i j r : Nat)
    (hj : j + cropCount s = i + cropCount (s+1))
    (hl : reachL s (j+r) ≤ j)
    (hp : ∀ p, j ≤ p + reachL s (j+r) → p ≤ j + reachR s (j+r) →
      p < (row Q s).length ∧ (row Q s).getD p 0 = cell8 s (p+r)) :
    i < (row Q (s+1)).length ∧
    (row Q (s+1)).getD i 0 = cell8 (s+1) (j+r) := by
  have hL : 1 ≤ reachL s (j+r) := by unfold reachL; split <;> omega
  have hR : s%2 ≤ reachR s (j+r) := by unfold reachR; split <;> omega
  let k := j-(1-s%2)
  have hk : k + (1-s%2) = j := by dsimp [k]; omega
  obtain ⟨len,ek1⟩ := hp (k+1) (by omega) (by omega)
  have ek := (hp k (by omega) (by omega)).2
  have ej := (hp j (by omega) (by omega)).2
  have ej1 := (hp (j-1) (by omega) (by omega)).2
  obtain ⟨a,b,ha,hb,rA,rB,he⟩ := literal_interior Q h s i j k hj hk (by omega) len
  have za : s%2=0 → (j+r)%8=0 → a=1 := by
    intro ht hx
    have e : reachL s (j+r) = 2 := by simp [reachL,ht,hx]
    have x := (hp (j-2) (by omega) (by omega)).2
    have h14 : cell8 s (j-2+r) = 14 := by
      unfold cell8
      rw [ht,show (j-2+r)%8=6 by omega]
      rfl
    exact (rA (by omega)).2 (by rw [x,h14]; decide)
  have zb : s%2=0 → (j+r)%8=7 → b=0 := by
    intro ht hx
    have e : reachR s (j+r) = 1 := by simp [reachR,ht,hx]
    obtain ⟨len',x⟩ := hp (k+2) (by omega) (by omega)
    have h0 : cell8 s (k+2+r) = 0 := by
      unfold cell8
      rw [ht,show (k+2+r)%8=0 by omega]
      rfl
    exact (rB len').1 (by rw [x,h0]; decide)
  refine ⟨?_,?_⟩
  · have hi := (literal_motion s).1
    rw [row_width Q h s]
    omega
  · rw [he,ej1,ej,ek1,ek,
        cell8_congr s s (j-1+r) (j+r+7) rfl (by omega),
        cell8_congr s s (k+1+r) (j+r+s%2) rfl (by omega),
        cell8_congr s s (k+r) (j+r+7+s%2) rfl (by omega)]
    exact cell8_update s (j+r) a b ha hb za zb

#print axioms eight_step
end N76LiteralBridge.FlatComplete
