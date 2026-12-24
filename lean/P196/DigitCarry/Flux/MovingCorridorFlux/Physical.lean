import P196.Bands.Lattice.Pairs
import P196.DigitCarry.Flux.MovingCorridorFlux.Core

/-!
# Ordinary-digit bridge for interval carry identities

The carries below are the actual carries of `norm`, not independently chosen bits.
All lists are least-significant first. The final theorems connect interior column
identities with canonical ordinary reverse-and-add.
-/

namespace MovingCorridorFlux

open Agent120.Neutral LatticeBand

/-- The carry entering column `i` after normalizing its actual prefix. -/
def carryAt (b : Nat) (P : List Nat) (incoming i : Nat) : Nat :=
  (norm b (P.take i) incoming).2

theorem norm_digit_balance (b : Nat) :
    ∀ (P : List Nat) (incoming i : Nat), i < P.length →
    gv (norm b P incoming).1 i + b * carryAt b P incoming (i + 1) =
      gv P i + carryAt b P incoming i := by
  intro P
  induction P with
  | nil => intro incoming i hi; simp at hi
  | cons v P ih =>
      intro incoming i hi
      cases i with
      | zero =>
          simpa [gv, carryAt, norm] using Nat.mod_add_div (v + incoming) b
      | succ i =>
          have hi' : i < P.length := by simpa using hi
          simpa [gv, carryAt, norm] using ih ((v + incoming) / b) i hi'

theorem norm_digit_balance_int (b : Nat) (P : List Nat) (incoming i : Nat)
    (hi : i < P.length) :
    (gv (norm b P incoming).1 i : Int) =
      (gv P i : Int) + (carryAt b P incoming i : Int) -
        (b : Int) * (carryAt b P incoming (i + 1) : Int) := by
  have h := congrArg (fun n : Nat => (n : Int)) (norm_digit_balance b P incoming i hi)
  simp only [Int.natCast_add, Int.natCast_mul] at h
  omega

/-- Normalized output, with the genuine leading overflow digit when present. -/
def normalizedDigits (b : Nat) (P : List Nat) : List Nat :=
  let r := norm b P 0
  if r.2 = 0 then r.1 else r.1 ++ [1]

def coeffField (P : List Nat) (i : Nat) : Int := gv P i

def lowCarryField (b : Nat) (P : List Nat) (i : Nat) : Int := carryAt b P 0 i

def highCarryField (b : Nat) (P : List Nat) (i : Nat) : Int :=
  carryAt b P 0 (P.length - i)

def nextCoeffField (b : Nat) (P : List Nat) (i : Nat) : Int :=
  gv (pairs (normalizedDigits b P)) i

theorem normalizedDigits_length (b : Nat) (P : List Nat)
    (hg : (norm b P 0).2 ≤ 1) :
    (normalizedDigits b P).length = P.length + (norm b P 0).2 := by
  dsimp only [normalizedDigits]
  split <;> simp_all [norm_length]
  omega

theorem normalizedDigits_get (b : Nat) (P : List Nat) (i : Nat)
    (hi : i < P.length) :
    gv (normalizedDigits b P) i = gv (norm b P 0).1 i := by
  dsimp only [normalizedDigits]
  split
  · rfl
  · exact gv_append_left _ _ _ (by simpa [norm_length] using hi)

/-- Exact folded-column equation on a symmetric coefficient list. -/
theorem physical_column (b : Nat) (P : List Nat)
    (hsym : P.reverse = P) (hg : (norm b P 0).2 ≤ 1)
    (c : Nat) (hc : c + (norm b P 0).2 < P.length) :
    nextCoeffField b P (c + (norm b P 0).2) =
      coeffField P (c + (norm b P 0).2) + coeffField P c +
      lowCarryField b P (c + (norm b P 0).2) -
      (b : Int) * lowCarryField b P (c + (norm b P 0).2 + 1) +
      highCarryField b P (c + 1) - (b : Int) * highCarryField b P c := by
  have hc0 : c < P.length := by omega
  have hm : P.length - 1 - c < P.length := by omega
  have hpair := getElem?_pairs_gv (normalizedDigits b P)
    (c + (norm b P 0).2) (by rw [normalizedDigits_length b P hg]; omega)
  have hmirror : (normalizedDigits b P).length - 1 - (c + (norm b P 0).2) =
      P.length - 1 - c := by rw [normalizedDigits_length b P hg]; omega
  have hsymc : gv P (P.length - 1 - c) = gv P c := by
    have h := gv_reverse P c hc0
    rw [hsym] at h
    exact h.symm
  have hlo := norm_digit_balance_int b P 0 (c + (norm b P 0).2) hc
  have hhi := norm_digit_balance_int b P 0 (P.length - 1 - c) hm
  rw [hsymc] at hhi
  have hm1 : P.length - 1 - c = P.length - (c + 1) := by omega
  have hm2 : P.length - 1 - c + 1 = P.length - c := by omega
  rw [hm2, hm1] at hhi
  unfold nextCoeffField coeffField lowCarryField highCarryField
  unfold gv at hpair ⊢
  rw [hpair]
  simp only [Option.getD_some, Int.natCast_add]
  change (gv (normalizedDigits b P) (c + (norm b P 0).2) : Int) +
    (gv (normalizedDigits b P) ((normalizedDigits b P).length - 1 - (c + (norm b P 0).2)) : Int) = _
  rw [hmirror, normalizedDigits_get b P _ hc, normalizedDigits_get b P _ hm, hlo, hm1, hhi]
  simp only [gv] at *
  omega


private theorem zip_add_bound (b : Nat) :
    ∀ (U V : List Nat), (∀ u ∈ U, u < b) → (∀ v ∈ V, v < b) →
      ∀ z ∈ List.zipWith (· + ·) U V, z ≤ 2 * (b - 1) := by
  intro U
  induction U with
  | nil => simp
  | cons u U ih =>
      intro V hu hv
      cases V with
      | nil => simp
      | cons v V =>
          intro z hz
          simp only [List.zipWith_cons_cons, List.mem_cons] at hz
          rcases hz with rfl | hz
          · have hu0 := hu u List.mem_cons_self
            have hv0 := hv v List.mem_cons_self
            omega
          · exact ih V (fun x hx => hu x (List.mem_cons_of_mem u hx))
              (fun x hx => hv x (List.mem_cons_of_mem v hx)) z hz

theorem pair_carry_le_one (b : Nat) (hb : 2 ≤ b) (D : List Nat)
    (hD : Canonical b D) : (norm b (pairs D) 0).2 ≤ 1 := by
  apply norm_carry_le_one b (by omega) (pairs D) 0
  · exact zip_add_bound b D D.reverse hD.1
      (fun x hx => hD.1 x (List.mem_reverse.mp hx))
  · omega

/-- Normalizing the actual pair word gives precisely the ordinary next digits. -/
theorem normalized_pair_digits (b : Nat) (hb : 2 ≤ b) (D : List Nat)
    (hne : D ≠ []) (hD : Canonical b D) :
    digits b (step b (val b D)) = normalizedDigits b (pairs D) := by
  have hn : 0 < D.length := List.length_pos_iff.mpr hne
  have hlast : 0 < gv D (D.length - 1) := by
    have hneLast : gv D (D.length - 1) ≠ 0 := by
      intro hz
      apply hD.2
      rw [List.getLast?_eq_getElem?, getElem?_eq_some_gv D _ (by omega), hz]
    omega
  have hlastP : (pairs D).getLast? =
      some (gv D (D.length - 1) + gv D 0) := by
    rw [List.getLast?_eq_getElem?, length_pairs, getElem?_pairs_gv D _ (by omega)]
    simp only [Nat.sub_self]
  have hcanonicalOutput : (norm b (pairs D) 0).2 = 0 →
      (norm b (pairs D) 0).1.getLast? ≠ some 0 := by
    intro hg hz
    obtain ⟨d, hd, hge⟩ := norm_getLast?_ge b (by omega) (pairs D) 0
      (gv D (D.length - 1) + gv D 0) hlastP hg
    rw [hz] at hd
    simp only [Option.some.injEq] at hd
    omega
  rw [step_eq_val_pairs b hb, digits_val b hb D hD]
  exact digits_of_norm b hb (pairs D) (norm b (pairs D) 0).1
    (norm b (pairs D) 0).2 rfl (pair_carry_le_one b hb D hD) hcanonicalOutput

/-- A genuine reverse-and-add row satisfies the bounded two-carry relation. -/
theorem ordinary_pair_columns (b : Nat) (hb : 2 ≤ b) (D : List Nat)
    (hne : D ≠ []) (hD : Canonical b D) (L R : Nat)
    (hR : R + (norm b (pairs D) 0).2 ≤ D.length) :
    PairColumnOn (b : Int) (norm b (pairs D) 0).2
      (coeffField (pairs D)) (lowCarryField b (pairs D))
      (highCarryField b (pairs D))
      (coeffField (pairs (digits b (step b (val b D))))) L R := by
  intro c _ hc
  rw [normalized_pair_digits b hb D hne hD]
  exact physical_column b (pairs D) (pairs_reverse D)
    (pair_carry_le_one b hb D hD) c (by rw [length_pairs]; omega)

/-- Mod-(b-1) conservation on both independently moving cuts of an ordinary step. -/
theorem ordinary_moving_window_mod (b : Nat) (hb : 2 ≤ b) (D : List Nat)
    (hne : D ≠ []) (hD : Canonical b D) (L R L' R' : Nat)
    (hLR : L ≤ R) (hR : R + (norm b (pairs D) 0).2 ≤ D.length) :
    let g := (norm b (pairs D) 0).2
    let P := coeffField (pairs D)
    let A := lowCarryField b (pairs D)
    let B := highCarryField b (pairs D)
    let Q := coeffField (pairs (digits b (step b (val b D))))
    window Q L' R' % ((b : Int) - 1) =
      (window P (L+g) (R+g) + window P L R +
       A (L+g) - A (R+g) + B R - B L +
       window Q (R+g) R' - window Q (L+g) L') % ((b : Int) - 1) := by
  exact moving_window_mod_on (b : Int) (norm b (pairs D) 0).2
    (coeffField (pairs D)) (lowCarryField b (pairs D))
    (highCarryField b (pairs D))
    (coeffField (pairs (digits b (step b (val b D))))) L R L' R' hLR
    (ordinary_pair_columns b hb D hne hD L R hR)

end MovingCorridorFlux

#print axioms MovingCorridorFlux.physical_column

#print axioms MovingCorridorFlux.ordinary_pair_columns
#print axioms MovingCorridorFlux.ordinary_moving_window_mod
