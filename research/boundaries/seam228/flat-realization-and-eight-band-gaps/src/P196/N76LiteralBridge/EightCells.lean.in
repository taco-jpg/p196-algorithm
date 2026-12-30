import P196.N76LiteralBridge.ScanReset

/-! The two literal coefficient lists of FrontierZeroCycle, allowing
any starting column. A two-cell reach is used only at a transparent nine. -/
namespace N76LiteralBridge.FlatComplete
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge.IntegerRows N76LiteralBridge.FrozenVector
open N76LiteralBridge.FlatValuation N228Construction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

def tile8 (p r : Nat) : Nat :=
  (if p = 0 then [0,16,5,8,3,11,14,9] else [10,7,12,13,11,5,7,4]).getD r 0

def cell8 (t x : Nat) := tile8 (t%2) (x%8)

def reachL (t x : Nat) : Nat := if t%2 = 0 ∧ x%8 = 0 then 2 else 1
def reachR (t x : Nat) : Nat := if t%2 = 0 ∧ x%8 ≠ 7 then 0 else 1

theorem cell8_congr (s t x y : Nat) (ht : s%2=t%2) (hx : x%8=y%8) :
    cell8 s x = cell8 t y := by
  unfold cell8
  rw [ht,hx]

theorem cell8_update (t x a b : Nat) (ha : a ≤ 1) (hb : b ≤ 1)
    (hl : t%2=0 → x%8=0 → a=1) (hr : t%2=0 → x%8=7 → b=0) :
    normTwo (cell8 t (x+7)) (cell8 t x) a +
      normTwo (cell8 t (x+t%2)) (cell8 t (x+7+t%2)) b = cell8 (t+1) x := by
  have h : ∀ p : Fin 2, ∀ r : Fin 8, ∀ u v : Fin 2,
      (p.val=0 → r.val=0 → u.val=1) → (p.val=0 → r.val=7 → v.val=0) →
      normTwo (cell8 p.val (r.val+7)) (cell8 p.val r.val) u.val +
      normTwo (cell8 p.val (r.val+p.val)) (cell8 p.val (r.val+7+p.val)) v.val =
        cell8 (p.val+1) r.val := by decide +kernel
  have e := h ⟨t%2,by omega⟩ ⟨x%8,by omega⟩ ⟨a,by omega⟩ ⟨b,by omega⟩ hl hr
  dsimp only at e
  rw [cell8_congr (t%2) t (x%8+7) (x+7) (by omega) (by omega),
      cell8_congr (t%2) t (x%8) x (by omega) (by omega),
      cell8_congr (t%2) t (x%8+t%2) (x+t%2) (by omega) (by omega),
      cell8_congr (t%2) t (x%8+7+t%2) (x+7+t%2) (by omega) (by omega),
      cell8_congr (t%2+1) (t+1) (x%8) x (by omega) (by omega)] at e
  exact e

theorem cell8_no_six (s x : Nat) :
    cell8 (s+228) (x+30) ≠ cell8 s x := by
  have h : ∀ p : Fin 2, ∀ r : Fin 8,
      tile8 p.val ((r.val+6)%8) ≠ tile8 p.val r.val := by decide +kernel
  unfold cell8
  rw [show (s+228)%2=s%2 by omega,show (x+30)%8=(x%8+6)%8 by omega]
  exact h ⟨s%2,by omega⟩ ⟨x%8,by omega⟩

#print axioms cell8_congr
#print axioms cell8_update
#print axioms cell8_no_six
end N76LiteralBridge.FlatComplete
