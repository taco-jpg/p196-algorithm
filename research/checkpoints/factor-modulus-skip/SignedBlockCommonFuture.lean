import SignedBlockOracle
import P196.Foundations.SafeComponent

namespace Fusion196.SignedBlockCommonFuture
open Lychrel196 Fusion196.SignedBlockOracle
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem out_signature (x y u : Nat) (hu:u≤1) (hxy:x=0 ∨ y=0) :
    out x y u=if x=0 then (if y=0 then u else 1) else 0 := by
  unfold out
  by_cases hx:x=0
  · subst x
    by_cases hy:y=0
    · subst y
      rcases (show u=0 ∨ u=1 by omega) with h|h <;> subst u <;> decide
    · have h:0<y+u := by omega
      simp [hy,h]
  · have hy:y=0:=hxy.resolve_left hx
    subst y
    have h:¬x<u := by omega
    simp [hx,h]

theorem debt_same_sign (k z : Nat) (x y x' y' : Nat → Nat) (u d : Nat)
    (hu:u≤1) (h:Valid k x y d) (h':Valid k x' y' d)
    (hsx:∀ i,i≤d → (x i=0 ↔ x' i=0))
    (hsy:∀ i,i≤d → (y i=0 ↔ y' i=0)) :
    debt (rad k z) x y u d=debt (rad k z) x' y' u d := by
  induction d generalizing x y x' y' u with
  | zero => rfl
  | succ d ih =>
    have hxy: x 0=0 ∨ y 0=0 := (h 0 (by omega)).2.2
    have hxy':x' 0=0 ∨ y' 0=0 := (h' 0 (by omega)).2.2
    have he : out (x 0) (y 0) u=out (x' 0) (y' 0) u := by
      rw [out_signature _ _ _ hu hxy,out_signature _ _ _ hu hxy']
      by_cases hx:x 0=0
      · have hx':x' 0=0 := (hsx 0 (by omega)).mp hx
        rw [if_pos hx,if_pos hx']
        by_cases hy:y 0=0
        · have hy':y' 0=0 := (hsy 0 (by omega)).mp hy
          rw [if_pos hy,if_pos hy']
        · have hy':y' 0≠0 := fun hg=>hy ((hsy 0 (by omega)).mpr hg)
          rw [if_neg hy,if_neg hy']
      · have hx':x' 0≠0 := fun hg=>hx ((hsx 0 (by omega)).mpr hg)
        rw [if_neg hx,if_neg hx']
    have ht:=ih (tail x) (tail y) (tail x') (tail y') (out (x' 0) (y' 0) u)
      (out_le _ _ _) (valid_tail k x y d h) (valid_tail k x' y' d h')
      (fun i hi=>hsx (i+1) (by omega)) (fun i hi=>hsy (i+1) (by omega))
    simp only [debt,he,ht]

theorem anti_common_future (k z : Nat) (x y x' y' : Nat → Nat) (d : Nat)
    (h:Valid k x y d) (h':Valid k x' y' d) (ht:0<x d) (ht':0<x' d)
    (ha:∀ i,i≤d → x i=y (d-i)) (hb:∀ i,i≤d → y i=x (d-i))
    (ha':∀ i,i≤d → x' i=y' (d-i)) (hb':∀ i,i≤d → y' i=x' (d-i))
    (hsx:∀ i,i≤d → (x i=0 ↔ x' i=0))
    (hsy:∀ i,i≤d → (y i=0 ↔ y' i=0)) :
    step (N k z x y d)=step (N k z x' y' d) := by
  rw [anti_oracle k z x y d h ht ha hb,
    anti_oracle k z x' y' d h' ht' ha' hb',
    debt_same_sign k z x y x' y' 0 d (by decide) h h' hsx hsy]

theorem connected_of_same_future (n m : Nat)
    (h:step n=step m) (hn:¬Palindrome n) (hm:¬Palindrome m) :
    SafeComponent.Connected step Palindrome n m := by
  apply SafeComponent.Connected.backward
  · rw [←h]
    exact SafeComponent.Connected.forward SafeComponent.Connected.refl hn
  · exact hm

#print axioms out_signature
#print axioms debt_same_sign
#print axioms anti_common_future
#print axioms connected_of_same_future
end Fusion196.SignedBlockCommonFuture
