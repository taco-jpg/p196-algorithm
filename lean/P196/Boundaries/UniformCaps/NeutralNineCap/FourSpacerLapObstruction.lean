import P196.Boundaries.UniformCaps.NeutralNineCap.CompatibleFourSpacerObstruction

/-!
Apply the accepted spacer obstruction at each of the three independent lap
roots. The full 228-row cycle is rotated, not shortened. Its actual carry
stream is rotated with it; no equality between rows 0, 76 and 152 is assumed.
-/
namespace NeutralNineCap.FourSpacerLapObstruction

open NeutralNineLeftCharge NeutralNineRightWidthSevenConstruction

set_option autoImplicit false
set_option Elab.async false

/-- Reindex all original edges, including the physical closing edge, from
a phase-zero lap boundary. The actual carry is reindexed with the rows. -/
theorem returning_lap_rotation (C : Nat → Nat) (Q : Nat → List Nat)
    (h : ReturningNeutralRightCap C Q) (k : Nat) :
    ReturningNeutralRightCap
      (fun t => C ((76*k+t)%228)) (fun t => Q ((76*k+t)%228)) := by
  intro t ht
  have hx := h ((76*k+t)%228) (Nat.mod_lt _ (by decide))
  have hp : ((76*k+t)%228)%76=t%76 := by
    rw [Nat.mod_mod_of_dvd _ (by decide : 76∣228)]
    rw [Nat.add_mod,Nat.mul_mod_right,Nat.zero_add,Nat.mod_mod]
  have hn : ((76*k+t)%228+1)%228=(76*k+(t+1)%228)%228 := by
    rw [Nat.mod_add_mod,Nat.add_mod_mod,Nat.add_assoc]
  simpa only [hp,hn] using hx

/-- The selected carry stream is invariant under this 76-step reindexing.
This is a statement about the prescribed carry, never about the RIGHT rows. -/
theorem fixed_zero_lap_rotation (Q : Nat → List Nat)
    (h : ReturningNeutralRightCap (fixedCarry 0) Q) (k : Nat) :
    ReturningNeutralRightCap (fixedCarry 0) (fun t => Q ((76*k+t)%228)) := by
  have hr := returning_lap_rotation (fixedCarry 0) Q h k
  have hc : ∀ t, fixedCarry 0 ((76*k+t)%228)=fixedCarry 0 t := by
    intro t
    unfold fixedCarry
    have hmul : (76*k)%4=0 := by
      rw [Nat.mul_mod]
      change (0*(k%4))%4=0
      simp only [Nat.zero_mul,Nat.zero_mod]
    have hm : (((76*k+t)%228)+0)%4=(t+0)%4 := by
      rw [Nat.add_zero,Nat.add_zero,Nat.mod_mod_of_dvd _ (by decide : 4∣228)]
      rw [Nat.add_mod,hmul,Nat.zero_add,Nat.mod_mod]
    rw [hm]
  simpa only [hc] using hr

/-- None of the independently indexed roots0/76/152 can have the spacer
form. The original LEFT caps supply the suffix restrictions at that same
root, and the fixed carry matches the actual LEFT carry at every edge. -/
theorem compatible_fixed_zero_no_four_spacer_at_lap
    (P R : Nat → List Nat) (hL : LeftCaps228 P)
    (hR : ReturningNeutralRightCap (fun t => leftCarry (P t) t) R)
    (hcarry : ∀ t, t<228 → leftCarry (P t) t=fixedCarry 0 t)
    (k : Fin 3) (m d u : Nat) :
    R (76*k.val)≠4::(List.replicate m 9++[d,u,4]) := by
  intro hroot
  have hchoices := FourSpacerReturn.compatible_four_spacer_root_choices
    P R hL hR k m d u hroot
  have hu : u=1 ∨ u=10 := by
    rcases hchoices.2 with hh|hh|hh|hh <;> omega
  have hd : d=1 ∨ d=3 ∨ d=5 ∨ d=10 ∨ d=12 ∨ d=14 := by
    rcases hchoices.2 with hh|hh|hh|hh <;> omega
  have hR0 : ReturningNeutralRightCap (fixedCarry 0) R := by
    intro t ht
    simpa only [hcarry t ht] using hR t ht
  have hk : 76*k.val<228 := by omega
  have hrootk : (fun t => R ((76*k.val+t)%228)) 0=
      4::(List.replicate m 9++[d,u,4]) := by
    simpa only [Nat.add_zero,Nat.mod_eq_of_lt hk] using hroot
  exact FixedCarryFourSpacerTerminal.fixed_zero_four_spacer_no_returning
    (fun t => R ((76*k.val+t)%228)) m d u hu hd hrootk
    (fixed_zero_lap_rotation R hR0 k.val)

#print axioms returning_lap_rotation
#print axioms fixed_zero_lap_rotation
#print axioms compatible_fixed_zero_no_four_spacer_at_lap

end NeutralNineCap.FourSpacerLapObstruction
