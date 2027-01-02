import P196.OriginalMotifScalarSingleStockDigits
import P196.OriginalMotifDecimalWidth

/-!
Exact ordinary caps at a scalar-core one-stock growth seam.
The overflow bit determines the CURRENT numeric width through DecimalWidth.
The cap digits come from SingleStockDigits at that same complete Word.
Both imported adapters are source-only pending native qualification.
All right/center data remain inside the supplied complete MotifEdge.
No all-S cap-cycle search or next-numeric-step growth identification is used.
-/
namespace P196.OriginalMotifScalarSingleStockCaps

open DecimalDigits FoldedDecimal DecimalQuantitativeMass
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalMotifCertificate
open P196.OriginalArithmeticGuard (V)
open P196.OriginalMotifScalarCoreProjection
open P196.OriginalMotifScalarSingleStockDigits
open P196.OriginalMotifDecimalWidth

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem two_digits_residue (z a b : Nat)
    (h0 : z % 10 = a) (h1 : (z / 10) % 10 = b) :
    z % 100 = a + 10 * b := by
  omega

private theorem two_digits_at (n i a b : Nat)
    (h0 : (n / 10^i) % 10 = a)
    (h1 : (n / 10^(i+1)) % 10 = b) :
    (n / 10^i) % 100 = a + 10 * b := by
  have hd : n / 10^i / 10 = n / 10^(i+1) := by
    rw [Nat.div_div_eq_div_mul, Nat.pow_succ]
  exact two_digits_residue (n / 10^i) a b h0 (by rw [hd]; exact h1)

private theorem truncated_cap_pair (n B : Nat) (hB : 0 < B) :
    (n % (100 * B)) / B = (n / B) % 100 := by
  have hpos : 0 < 100 * B := by omega
  have hx : n % (100 * B) < 100 * B := Nat.mod_lt _ hpos
  have hsmall : (n % (100 * B)) / B < 100 :=
    (Nat.div_lt_iff_lt_mul hB).mpr hx
  have hv : n = n % (100 * B) + B * (100 * (n / (100 * B))) := by
    simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using
      (Nat.mod_add_div n (100 * B)).symm
  have hd : n / B = (n % (100 * B)) / B + 100 * (n / (100 * B)) := by
    calc
      n / B = (n % (100 * B) + B * (100 * (n / (100 * B)))) / B :=
        congrArg (fun v : Nat => v / B) hv
      _ = _ := Nat.add_mul_div_left _ _ hB
  rw [hd, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsmall]

private theorem cap_power (S : Nat) (hS : 2 ≤ S) :
    10^S = 100 * 10^(S-2) := by
  have hs : S = (S-2)+2 := by omega
  calc
    10^S = 10^((S-2)+2) := congrArg (fun j : Nat => 10^j) hs
    _ = 10^(S-2) * 10^2 := Nat.pow_add _ _ _
    _ = 100 * 10^(S-2) := by
      rw [show 10^2 = (100 : Nat) from by decide, Nat.mul_comm]

private theorem cap67_bounds (B x : Nat) (hB : 0 < B) (hx : x / B = 67) :
    6 * (100 * B) < 9 * x ∧
    3 * B ≤ 9 * x - 6 * (100 * B) ∧
    9 * x - 6 * (100 * B) < 12 * B := by
  have hlo : 67 * B ≤ x :=
    (Nat.le_div_iff_mul_le hB).mp (by simpa only [hx] using Nat.le_refl 67)
  have hhi : x < 68 * B :=
    (Nat.div_lt_iff_lt_mul hB).mp (by simpa only [hx] using (by decide : 67 < 68))
  omega

private theorem cap32_bounds (B x : Nat) (hB : 0 < B) (hx : x / B = 32) :
    9 * x < 3 * (100 * B) ∧
    3 * B < 3 * (100 * B) - 9 * x ∧
    3 * (100 * B) - 9 * x ≤ 12 * B := by
  have hlo : 32 * B ≤ x :=
    (Nat.le_div_iff_mul_le hB).mp (by simpa only [hx] using Nat.le_refl 32)
  have hhi : x < 33 * B :=
    (Nat.div_lt_iff_lt_mul hB).mp (by simpa only [hx] using (by decide : 32 < 33))
  omega

/-- Both caps refer to the current normalized scalar-core value. -/
theorem scalar_core_single_stock_growth_caps
    (f b : Frame) (e : MotifEdge (scalarCore f) b)
    (A : List Nat) (r q k : Nat)
    (hcase : (r = 15 ∧ q = 6) ∨ (r = 3 ∧ q = 12))
    (hleft : f.left = (A ++ [r]) ++ [q]) (hm : f.motif = [q])
    (hoverflow : e.overflow = 1) :
    let w := (scalarCore f).word k
    let n := V w
    let W := decimalLength n
    let S := A.length + 3
    W = width w + 1 ∧ S ≤ W ∧
      ((q = 6 ∧ (n % 10^S) / 10^(S-2) = 67 ∧
          (n / 10^(W-S)) % 100 = 56) ∨
       (q = 12 ∧ (n % 10^S) / 10^(S-2) = 32 ∧
          (n / 10^(W-S)) % 100 = 43)) := by
  let w := (scalarCore f).word k
  let n := V w
  let N := width w
  let W := decimalLength n
  let S := A.length + 3
  change W = N+1 ∧ S ≤ W ∧
    ((q = 6 ∧ (n % 10^S) / 10^(S-2) = 67 ∧
        (n / 10^(W-S)) % 100 = 56) ∨
     (q = 12 ∧ (n % 10^S) / 10^(S-2) = 32 ∧
        (n / 10^(W-S)) % 100 = 43))
  have hW : W = N+1 := by
    simpa only [hoverflow] using motif_edge_value_decimalLength e k
  have hroom : S ≤ N+1 := by
    dsimp only [S, N, w, width, fullCoefficients, Frame.word, scalarCore]
    rw [hleft]
    simp only [List.length_append, List.length_reverse, List.length_cons,
      List.length_nil, Nat.add_zero]
    omega
  have hS : 2 ≤ S := by dsimp only [S]; omega
  have hlow : S-2 = A.length+1 := by dsimp only [S]; omega
  have hhigh : W-S = N-A.length-2 := by dsimp only [S] at *; omega
  have hhighNext : (W-S)+1 = N-A.length-1 := by
    dsimp only [S] at *
    omega
  have hp : 10^S = 100 * 10^(S-2) := cap_power S hS
  have hB : 0 < 10^(S-2) := Nat.pow_pos (by decide : 0 < (10 : Nat))
  have hlift : ∀ d : Nat, (n / 10^(A.length+1)) % 100 = d →
      (n % 10^S) / 10^(S-2) = d := by
    intro d hd
    rw [hp, truncated_cap_pair n (10^(S-2)) hB, hlow]
    exact hd
  obtain ⟨h0, h1, h2, h3⟩ := scalar_core_single_stock_boundary_digits
    f A r q k hcase hleft hm (motif_edge_sound e k).1
  refine ⟨hW, by omega, ?_⟩
  rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · left
    refine ⟨rfl, hlift 67 ?_, ?_⟩
    · exact two_digits_at n (A.length+1) 7 6 h0
        (by simpa only [Nat.add_assoc] using h1)
    · exact two_digits_at n (W-S) 6 5
        (by simpa only [hhigh] using h2)
        (by simpa only [hhighNext] using h3)
  · right
    refine ⟨rfl, hlift 32 ?_, ?_⟩
    · exact two_digits_at n (A.length+1) 2 3 h0
        (by simpa only [Nat.add_assoc] using h1)
    · exact two_digits_at n (W-S) 3 4
        (by simpa only [hhigh] using h2)
        (by simpa only [hhighNext] using h3)

/-- Quantitative signed distance of the low cap from its scalar reference. -/
theorem scalar_core_single_stock_growth_cap_sign_bounds
    (f b : Frame) (e : MotifEdge (scalarCore f) b)
    (A : List Nat) (r q k : Nat)
    (hcase : (r = 15 ∧ q = 6) ∨ (r = 3 ∧ q = 12))
    (hleft : f.left = (A ++ [r]) ++ [q]) (hm : f.motif = [q])
    (hoverflow : e.overflow = 1) :
    let n := V ((scalarCore f).word k)
    let S := A.length + 3
    let H := 10^S
    let B := 10^(S-2)
    let x := n % H
    (q = 6 ∧ 6 * H < 9 * x ∧
        3 * B ≤ 9 * x - 6 * H ∧ 9 * x - 6 * H < 12 * B) ∨
      (q = 12 ∧ 9 * x < 3 * H ∧
        3 * B < 3 * H - 9 * x ∧ 3 * H - 9 * x ≤ 12 * B) := by
  let n := V ((scalarCore f).word k)
  let S := A.length + 3
  let H := 10^S
  let B := 10^(S-2)
  let x := n % H
  change (q = 6 ∧ 6 * H < 9 * x ∧
      3 * B ≤ 9 * x - 6 * H ∧ 9 * x - 6 * H < 12 * B) ∨
    (q = 12 ∧ 9 * x < 3 * H ∧
      3 * B < 3 * H - 9 * x ∧ 3 * H - 9 * x ≤ 12 * B)
  have hS : 2 ≤ S := by dsimp only [S]; omega
  have hp : H = 100 * B := cap_power S hS
  have hB : 0 < B := Nat.pow_pos (by decide : 0 < (10 : Nat))
  obtain ⟨_, _, hcap⟩ := scalar_core_single_stock_growth_caps
    f b e A r q k hcase hleft hm hoverflow
  rcases hcap with ⟨hq, hx, _⟩ | ⟨hq, hx, _⟩
  · left
    refine ⟨hq, ?_⟩
    simpa only [hp] using cap67_bounds B x hB hx
  · right
    refine ⟨hq, ?_⟩
    simpa only [hp] using cap32_bounds B x hB hx

end P196.OriginalMotifScalarSingleStockCaps

#print axioms P196.OriginalMotifScalarSingleStockCaps.scalar_core_single_stock_growth_caps
#print axioms P196.OriginalMotifScalarSingleStockCaps.scalar_core_single_stock_growth_cap_sign_bounds
