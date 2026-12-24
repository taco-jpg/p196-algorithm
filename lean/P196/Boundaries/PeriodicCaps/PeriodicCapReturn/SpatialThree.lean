import P196.Boundaries.PeriodicCaps.PeriodicCapReturn.Caps
import P196.Boundaries.Seam228.SpatialThreeBulk.Mass
import P196.Boundaries.Seam228.SpatialThreeBulk.MassForecast

/-! The checked spatial-three mass translation determines the admissible
number of 228-step laps. The old finite certificates are imported, not
recomputed. A three-lap cap certificate is connected to the ordinary
all-time theorem through the new open fixture blocks. No cap is asserted.
-/
namespace N228SpatialThreeLongReturn
open N228SpatialThreeBulk N76CycleLift Agent120.Neutral
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Reuse the six checked 38-step blocks to expose the complete affine
translation, retaining an arbitrary initial mass residue. -/
theorem mass_advance_228 (x : Int) (s : Fin 3) :
    massAdvance x s.val 0 228 = (x+3)%9 := by
  have hf : ∀ j, j≤6 →
      massAdvance x s.val 0 (38*j)=massBlockModel (x%9) s.val j := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      have hjlt : j<6 := by omega
      have hm := ih (by omega)
      have he : 38*(j+1)=38*j+38 := by omega
      rw [he, massAdvance_add, Nat.zero_add,
        mass_block_advance (massAdvance x s.val 0 (38*j)) ⟨j,hjlt⟩ s, hm]
      rfl
  have hn0 : 0≤x%9 := Int.emod_nonneg _ (by decide)
  have hn9 : x%9<9 := Int.emod_lt_of_pos _ (by decide)
  have hnat : (x%9).toNat<9 := by omega
  have he := mass_block_return6 s ⟨(x%9).toNat,hnat⟩
  have hc : ((x%9).toNat:Int)=x%9 := by omega
  rw [hc] at he
  have hh := hf 6 (by decide)
  rw [show (38:Nat)*6=228 from rfl] at hh
  rw [hh, he]
  omega

theorem mass_translation_228 (s : Fin 3) (M : Nat → Int)
    (hstep : ∀ t, t<228 → M (t+1)%9=(2*M t+rightMassOffset t s.val)%9) :
    M 228%9=(M 0+3)%9 := by
  have he := massAdvance_actual M s.val 0 228 (by
    intro t ht
    simpa only [Nat.zero_add] using hstep t ht)
  rw [Nat.zero_add, mass_advance_228] at he
  omega

theorem rightMassOffset_laps (t j s : Nat) :
    rightMassOffset (228*j+t) s=rightMassOffset t s := by
  have h76 : (228*j+t)%76=t%76 := by omega
  have h114 : (228*j+t)%114=t%114 := by omega
  have hn114 : (228*j+t+1)%114=(t+1)%114 := by omega
  simp only [rightMassOffset, lowIn, highIn, highDigit, cell, h76, h114, hn114]

/-- Exact mass residues at every completed lap, usable without a return
assumption. In a three-lap search the roots are r, r+3, r+6 modulo nine. -/
theorem mass_translation_laps (n : Nat) (s : Fin 3) (M : Nat → Int)
    (hstep : ∀ t, t<228*n →
      M (t+1)%9=(2*M t+rightMassOffset t s.val)%9) :
    ∀ j, j≤n → M (228*j)%9=(M 0+3*(j:Int))%9 := by
    intro j
    induction j with
    | zero => intro _; simp only [Nat.mul_zero, Int.ofNat_zero, Int.mul_zero, Int.add_zero]
    | succ j ih =>
      intro hj
      have hm := ih (by omega)
      have he := mass_translation_228 s (fun t=>M (228*j+t)) (by
        intro t ht
        have hs := hstep (228*j+t) (by omega)
        simpa only [Nat.add_assoc, rightMassOffset_laps] using hs)
      have hi : 228*(j+1)=228*j+228 := by omega
      simp only [Nat.add_zero] at he
      rw [hi]
      have hjcast : ((j+1:Nat):Int)=(j:Int)+1 := by omega
      rw [hjcast]
      omega

theorem returning_right_mass_laps (n : Nat) (R : Nat → List Nat) (s : Fin 3)
    (h : PeriodicCapReturn.RightCaps (228*n) (fun t=>tile t s.val) R) :
    ∀ j, j≤n → ((R ((228*j)%(228*n))).sum:Int)%9=
      ((R 0).sum+3*(j:Int))%9 := by
  let M : Nat → Int := fun t => ((R (t%(228*n))).sum:Int)
  have hstep : ∀ t, t<228*n →
      M (t+1)%9=(2*M t+rightMassOffset t s.val)%9 := by
    intro t ht
    have he := right_mass_mod9 t s.val (R t) (R ((t+1)%(228*n))) (h t ht)
    simpa only [M, Nat.mod_eq_of_lt ht] using he
  simpa only [M, Nat.zero_mod] using mass_translation_laps n s M hstep

/-- A genuine return over n independent 228-step laps forces 3 to divide n.
No cap width, repeated short word stream or supplied carry trace is assumed. -/
theorem returning_right_laps_multiple_three (n : Nat) (R : Nat → List Nat) (s : Fin 3)
    (h : PeriodicCapReturn.RightCaps (228*n) (fun t=>tile t s.val) R) : 3 ∣ n := by
  have he := returning_right_mass_laps n R s h n (Nat.le_refl n)
  simp only [Nat.mod_self] at he
  apply Nat.dvd_of_mod_eq_zero
  omega

theorem word_mod_laps (t n s : Nat) : word (t%(228*n)) s=word t s := by
  have hm : (t%(228*n))%228=t%228 :=
    Nat.mod_mod_of_dvd t (Nat.dvd_mul_right 228 n)
  calc
    word (t%(228*n)) s = word ((t%(228*n))%228) s := (word_mod228 _ s).symm
    _ = word (t%228) s := congrArg (fun u=>word u s) hm
    _ = word t s := word_mod228 t s

/-- The first positive lap count compatible with the checked mass law is
three. A full 684-row cap pair now directly yields the original ordinary
Lychrel conclusion; the actual 683-to-0 checks remain required. -/
theorem lychrel_of_caps684 (P R : Nat → List Nat) (s : Nat)
    (hL : PeriodicCapReturn.LeftCaps 684 (fun t=>tile t s) P)
    (hR : PeriodicCapReturn.RightCaps 684 (fun t=>tile t s) R)
    (a k : Nat) (ha : 2≤a) (hk : 2≤k) :
    0 < seed (PeriodicCapReturn.seam (fun t=>tile t s) P R) a k ∧
      Lychrel 10 (seed (PeriodicCapReturn.seam (fun t=>tile t s) P R) a k) := by
  exact PeriodicCapReturn.lychrel_of_caps 684 (by decide) (by decide)
    (fun t=>tile t s) (fun t=>word_mod_laps t 3 s) P R hL hR a k ha hk

theorem lychrel_of_checked684 (s : Nat) (left right : List (List Nat))
    (h : PeriodicCapReturn.capsB 684 (fun t=>tile t s) left right=true)
    (a k : Nat) (ha : 2≤a) (hk : 2≤k) :
    0 < seed (PeriodicCapReturn.seam (fun t=>tile t s)
      (fun t=>left.getD t []) (fun t=>right.getD t [])) a k ∧
      Lychrel 10 (seed (PeriodicCapReturn.seam (fun t=>tile t s)
        (fun t=>left.getD t []) (fun t=>right.getD t [])) a k) := by
  exact PeriodicCapReturn.lychrel_of_checked 684 (by decide) (by decide)
    (fun t=>tile t s) (fun t=>word_mod_laps t 3 s) left right h a k ha hk

#print axioms mass_advance_228
#print axioms mass_translation_228
#print axioms rightMassOffset_laps
#print axioms mass_translation_laps
#print axioms returning_right_mass_laps
#print axioms returning_right_laps_multiple_three
#print axioms word_mod_laps
#print axioms lychrel_of_caps684
#print axioms lychrel_of_checked684
end N228SpatialThreeLongReturn
