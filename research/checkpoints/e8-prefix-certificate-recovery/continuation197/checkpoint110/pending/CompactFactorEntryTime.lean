import P196.P8UniversalPump.Actual
import P196.Foundations.LychrelDigitSums

/-!
A necessary actual196 entry-time bound for the width66 phase0 family.
The premise is the SAME ordinary orbit meeting used by the goal bridge.
No meeting, earlier-prefix safety, Lychrel196 conclusion, or DFA is supplied.
The two public results use only existing original providers.
-/
namespace Rec0Rotation.CompactFactorEntryTime
open Agent120.Neutral LatticeBand P8UniversalPump
set_option autoImplicit false
set_option Elab.async false

private theorem decimal_value_lt_pow (d : Nat → Nat) :
    ∀ L : Nat, (∀ i, i < L → d i ≤ 9) →
      DecimalDigits.value d L < 10 ^ L := by
  intro L
  induction L with
  | zero =>
    intro _
    exact Nat.zero_lt_succ 0
  | succ L ih =>
    intro hd
    have hprev := ih (fun i hi => hd i (by omega))
    have hlast := hd L (by omega)
    have hmul := Nat.mul_le_mul_right (10 ^ L) hlast
    change DecimalDigits.value d L + d L * 10 ^ L < 10 ^ (L + 1)
    rw [Nat.pow_succ]
    omega

private theorem seed_le_orbit (N n : Nat) :
    N ≤ Lychrel196.orbit N n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    change N ≤ Lychrel196.orbit N n +
      Lychrel196.reverse10 (Lychrel196.orbit N n)
    omega

private theorem phase0_template_lower (C : List Nat) (q : Nat)
    (hC : C.length = 66) :
    10 ^ (144 + 40*q) ≤
      Agent120.Neutral.val 10 (P8UniversalPump.template 0 q C) := by
  have hcap : cap (0 : Fin 8) = 17 :: (cap (0 : Fin 8)).tail := rfl
  have hreverse : (cap (0 : Fin 8)).reverse =
      (cap (0 : Fin 8)).tail.reverse ++ [17] := by
    simpa only [List.reverse_cons] using congrArg List.reverse hcap
  have hcapLen := (phase_bounds (0 : Fin 8)).1
  have htileLen := (phase_bounds (0 : Fin 8)).2.1
  have htail : (cap (0 : Fin 8)).tail.length = 38 := by
    have he := congrArg List.length hcap
    simp only [List.length_cons] at he
    omega
  let P : List Nat :=
    cap (0 : Fin 8) ++ rp (tile (0 : Fin 8)) q ++ C ++
      rp (tile (0 : Fin 8)).reverse q ++ (cap (0 : Fin 8)).tail.reverse
  have hplen : P.length = 143 + 40*q := by
    dsimp only [P]
    simp only [List.length_append, List.length_reverse, length_rp,
      hcapLen, htileLen, hC, htail]
    omega
  have hword : P8UniversalPump.template 0 q C = P ++ [17] := by
    simp only [P8UniversalPump.template, hreverse, P, List.append_assoc]
  rw [hword, Agent120.Neutral.val_append]
  change 10 ^ (144 + 40*q) ≤
    Agent120.Neutral.val 10 P + 10 ^ P.length * 17
  rw [hplen, show 144 + 40*q = (143 + 40*q) + 1 by omega,
    Nat.pow_succ]
  omega

/-- Every SAME ordinary orbit meeting from this width66 phase0 seed obeys
the quantitative actual196 time bound. No entry or prefix safety is inferred. -/
theorem factor32_orbit_join_time (C : List Nat) (q n t : Nat)
    (hC : C.length = 66)
    (hjoin : Lychrel196.orbit
        (Agent120.Neutral.val 10 (P8UniversalPump.template 0 q C)) n =
      Lychrel196.orbit 196 t) :
    283 + 80*q ≤ t := by
  obtain ⟨e, W, hcanon, _, hupper⟩ :=
    DecimalWidthGrowth.numeric196_width_bounds t
  have hvalue : Lychrel196.orbit 196 t < 10 ^ W := by
    rw [← hcanon.2.2.2]
    exact decimal_value_lt_pow e W hcanon.2.1
  have hlower : 10 ^ (144 + 40*q) ≤ Lychrel196.orbit 196 t := by
    rw [← hjoin]
    exact Nat.le_trans (phase0_template_lower C q hC) (seed_le_orbit _ n)
  have hpower : 10 ^ (144 + 40*q) < 10 ^ W :=
    Nat.lt_of_le_of_lt hlower hvalue
  have hwidth : 144 + 40*q < W :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 10)).mp hpower
  omega

/-- The selected renderer's reserve guard forces actual196 time at least19483.
The actual meeting remains an explicit premise. -/
theorem factor32_rendered_join_time (C : List Nat) (q n t : Nat)
    (hC : C.length = 66) (hq : 240 ≤ q)
    (hjoin : Lychrel196.orbit
        (Agent120.Neutral.val 10 (P8UniversalPump.template 0 q C)) n =
      Lychrel196.orbit 196 t) :
    19483 ≤ t := by
  have h := factor32_orbit_join_time C q n t hC hjoin
  omega

#print axioms factor32_orbit_join_time
#print axioms factor32_rendered_join_time
end Rec0Rotation.CompactFactorEntryTime
