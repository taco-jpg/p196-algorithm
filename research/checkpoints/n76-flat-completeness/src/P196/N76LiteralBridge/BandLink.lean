import P196.N76LiteralBridge.BandObstruction

/-! Two protected coefficients determine an unknown E8 rotation,
even on odd rows where one coefficient value is repeated. -/
namespace N76LiteralBridge.FlatComplete
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge.IntegerRows N76LiteralBridge.FrozenVector
open N76LiteralBridge.FlatValuation N228Construction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

def AtCut (Q : Nat → List Nat) (cut : Nat → Nat) (W s k : Nat) :=
  EightBand (row Q s) s (cut s) W (cropCount s+k)

def Observed (Q : Nat → List Nat) (cut : Nat → Nat) (W s : Nat) :=
  ∃ r, EightBand (row Q s) s (cut s) W r

/-- The two protected physical coefficients must lie in the next observation. -/
def Overlap (cut : Nat → Nat) (W D : Nat) :=
  ∀ s n, n ≤ D →
    cut (s+n) + cropCount (s+n) ≤ cut s + cropCount s + n + 1 ∧
    cut s + cropCount s + n + 2 < cut (s+n) + cropCount (s+n) + W

private theorem phase_pair (t x y : Nat)
    (h : cell8 t x = cell8 t y) (h' : cell8 t (x+1) = cell8 t (y+1)) :
    x%8 = y%8 := by
  have u : ∀ p : Fin 2, ∀ i j : Fin 8,
      tile8 p.val i.val = tile8 p.val j.val →
      tile8 p.val ((i.val+1)%8) = tile8 p.val ((j.val+1)%8) →
      i.val = j.val := by decide +kernel
  exact u ⟨t%2,by omega⟩ ⟨x%8,by omega⟩ ⟨y%8,by omega⟩ h
    (by change tile8 (t%2) ((x%8+1)%8) = tile8 (t%2) ((y%8+1)%8)
        rw [Nat.mod_add_mod,Nat.mod_add_mod]
        exact h')

private theorem phase_translate (i j A B : Nat) (he : (i+A)%8=(i+B)%8) :
    (j+A)%8=(j+B)%8 := by
  have lift (a : Nat) : ((i+a)%8+(j+8-i%8))%8 = (j+a)%8 := by
    rw [Nat.mod_add_mod,show i+a+(j+8-i%8)=j+a+8*(i/8+1) by omega,Nat.add_mul_mod_self_left]
  exact (lift A).symm.trans (by rw [he,lift])

theorem observed_iff (Q : Nat → List Nat) (cut : Nat → Nat) (W s : Nat) :
    Observed Q cut W s ↔ ∃ k, AtCut Q cut W s k := by
  constructor
  · rintro ⟨r,len,h⟩
    refine ⟨8-cropCount s%8+r,len,?_⟩
    intro i hi hi'
    exact (h i hi hi').trans (cell8_congr _ _ _ _ rfl (by omega))
  · rintro ⟨k,h⟩
    exact ⟨cropCount s+k,h⟩

theorem visible_link (Q : Nat → List Nat) (h : First228 Q)
    (cut : Nat → Nat) (W D : Nat) (hc : Overlap cut W D) (hw : 11*D+23 < 7*W)
    (s n k : Nat) (hn : n ≤ D) (hs : AtCut Q cut W s k) (hz : Observed Q cut W (s+n)) :
    AtCut Q cut W (s+n) k := by
  obtain ⟨r,len,hz'⟩ := hz
  obtain ⟨a,b⟩ := hc s n hn
  let i := cut s + cropCount s + n + 1 - cropCount (s+n)
  let q := cropCount (s+n)+k
  have ei : i + cropCount (s+n) = cut s + cropCount s + n + 1 := by dsimp [i]; omega
  have pair (p : Nat) (hp : i ≤ p) (hp' : p ≤ i+1) :
      cell8 (s+n) (p+r) = cell8 (s+n) (p+q) := by
    obtain ⟨hl,hr⟩ := margin_bounds (s+n) (p+(cropCount (s+n)+k))
    rw [← hz' p (by omega) (by omega)]
    exact (band_propagates Q h s (cut s) W k hs n p (by omega) (by omega)).2
  have e := phase_pair (s+n) (i+r) (i+q) (pair i (by omega) (by omega))
    (by rw [show i+r+1=i+1+r by omega,show i+q+1=i+1+q by omega]
        exact pair (i+1) (by omega) (by omega))
  refine ⟨len,?_⟩
  intro j hj hj'
  exact (hz' j hj hj').trans (cell8_congr _ _ _ _ rfl (phase_translate i j r q e))

#print axioms observed_iff
#print axioms visible_link
end N76LiteralBridge.FlatComplete
