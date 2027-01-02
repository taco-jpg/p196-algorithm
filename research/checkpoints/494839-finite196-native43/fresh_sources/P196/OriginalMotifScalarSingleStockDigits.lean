import P196.OriginalMotifScalarCoreMiddlePacket

/-!
Exact ordinary decimal boundary digits at the reduced one-stock growth seam.
The left cap is A ++ [15,6] or A ++ [3,12]. All four positions refer to the
SAME scalarCore value, with N the original full-coefficient width. Ready
is retained explicitly. No actual-decimal-width identification, packet
cycle exclusion, safe return existence or actual196 attachment is asserted.

Nine private normalization/list adapters are literal from Middle9e7bf.
That source is pending native qualification; no compiler credit is inherited.
The original definitions and checker are unchanged. SOURCE_ONLY_UNCOMPILED.
-/
namespace P196.OriginalMotifScalarSingleStockDigits
open DecimalDigits
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalMotifCertificate
open P196.OriginalArithmeticGuard (V)
open P196.OriginalMotifScalarCoreProjection
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem power_length (B : List Nat) (n : Nat) :
    (motifPower B n).length = B.length * n := by
  induction n with
  | zero => simp only [motifPower, List.length_nil, Nat.mul_zero]
  | succ n ih =>
      simp only [motifPower, List.length_append, ih, Nat.mul_succ]
      exact Nat.add_comm _ _

private theorem power_commute (B : List Nat) (n : Nat) :
    motifPower B n ++ B = B ++ motifPower B n := by
  induction n with
  | zero => simp only [motifPower, List.nil_append, List.append_nil]
  | succ n ih =>
      change (B ++ motifPower B n) ++ B = B ++ (B ++ motifPower B n)
      rw [List.append_assoc, ih]

private theorem power_append (B : List Nat) (n m : Nat) :
    motifPower B n ++ motifPower B m = motifPower B (n+m) := by
  induction n with
  | zero => simp only [motifPower, List.nil_append, Nat.zero_add]
  | succ n ih =>
      simp only [Nat.succ_add, motifPower, List.append_assoc, ih]

private theorem singleton_power_reverse (q n : Nat) :
    (motifPower [q] n).reverse = motifPower [q] n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change (q :: motifPower [q] n).reverse = q :: motifPower [q] n
      rw [List.reverse_cons, ih]
      exact power_commute [q] n

private theorem getD_append_shift (A B : List Nat) (i : Nat) :
    (A++B).getD (A.length+i) 0 = B.getD i 0 := by
  induction A with
  | nil => simp only [List.nil_append, List.length_nil, Nat.zero_add]
  | cons a A ih =>
      simpa only [List.cons_append, List.length_cons, Nat.succ_add,
        List.getD_cons_succ] using ih

private theorem singleton_power_getD (q n : Nat) (R : List Nat)
    (i : Nat) (hi : i < n) :
    (motifPower [q] n ++ R).getD i 0 = q := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
      cases i with
      | zero => rfl
      | succ i =>
          change (motifPower [q] n ++ R).getD i 0 = q
          exact ih i (by omega)

private theorem column_of_band_shape (w : Word) (A : List Nat)
    (q N i : Nat)
    (hs : fullCoefficients w = A ++ motifPower [q] N ++ A.reverse)
    (hlo : A.length ≤ i) (hhi : i < width w - A.length) :
    columns w i = q := by
  have hw : width w = A.length + N + A.length := by
    unfold width
    rw [hs]
    simp only [List.length_append, power_length, List.length_cons,
      List.length_nil, Nat.zero_add, Nat.one_mul, List.length_reverse]
  have hin : i-A.length < N := by omega
  have hi : i = A.length + (i-A.length) := by omega
  unfold columns
  rw [hs, List.append_assoc, hi, getD_append_shift]
  exact singleton_power_getD q N A.reverse (i-A.length) hin

private theorem bounded_value_digit (d : Nat → Nat) (L i : Nat)
    (hd : ∀ j, j < L → d j ≤ 9) (hi : i < L) :
    (value d L / 10^i) % 10 = d i := by
  induction L generalizing d i with
  | zero => omega
  | succ L ih =>
      have hd0 := hd 0 (by omega)
      rw [value_shift]
      cases i with
      | zero =>
          simp only [Nat.pow_zero, Nat.div_one]
          omega
      | succ i =>
          have hs : (d 0 + 10 * value (fun j => d (j+1)) L) / 10 =
              value (fun j => d (j+1)) L := by
            have h := Nat.add_mul_div_left (d 0)
              (value (fun j => d (j+1)) L) (by decide : 0 < 10)
            have hz : d 0 / 10 = 0 := Nat.div_eq_of_lt (by omega)
            simpa only [hz, Nat.zero_add] using h
          have hp : 10^(i+1) = 10 * 10^i := by
            rw [Nat.pow_succ, Nat.mul_comm]
          rw [hp, ← Nat.div_div_eq_div_mul, hs]
          exact ih (fun j => d (j+1)) i (fun j hj => hd (j+1) (by omega))
            (by omega)

private theorem normalized_value_digit (q : Nat → Nat) (L i : Nat)
    (hq : ∀ j, j < L → q j ≤ 18) (hi : i < L) :
    (value q L / 10^i) % 10 = output q i := by
  have hc := carry_bounded q L hq
  have he : ∀ j, j < L+1 → extended q L j ≤ 9 := by
    intro j hj
    by_cases hlt : j < L
    · simpa only [extended, if_pos hlt] using output_bounded q j
    · have h := Nat.le_trans (hc L (Nat.le_refl L)) (by decide : 1 ≤ 9)
      simpa only [extended, if_neg hlt] using h
  have hv : value (extended q L) (L+1) = value q L := by
    rw [value_extended, value_output]
  have h := bounded_value_digit (extended q L) (L+1) i he (by omega)
  rw [hv] at h
  simpa only [extended, if_pos hi] using h

private theorem digit_from_previous_columns
    (w : Word) (i a b d : Nat) (hReady : Ready w)
    (hpos : 0 < i) (hi : i < width w)
    (hprev : columns w (i-1) = a) (hnow : columns w i = b)
    (hcalc : ∀ c : Nat, c ≤ 1 → (b + (a+c)/10)%10 = d) :
    (V w / 10^i)%10 = d := by
  have hbound : ∀ j, j < width w → columns w j ≤ 18 := by
    intro j hj
    exact hReady.2.2.1 ⟨j, hj⟩
  have hb := carry_bounded (columns w) (width w) hbound (i-1) (by omega)
  have he : i-1+1 = i := by omega
  have hc : carry (columns w) i =
      (a + carry (columns w) (i-1))/10 := by
    calc
      carry (columns w) i = carry (columns w) ((i-1)+1) :=
        congrArg (carry (columns w)) he.symm
      _ = (columns w (i-1) + carry (columns w) (i-1))/10 := rfl
      _ = (a + carry (columns w) (i-1))/10 := by rw [hprev]
  change (value (columns w) (width w) / 10^i)%10 = d
  rw [normalized_value_digit (columns w) (width w) i hbound hi]
  unfold output
  rw [hnow, hc]
  exact hcalc (carry (columns w) (i-1)) hb

private theorem aliased_band_boundary
    (w : Word) (A : List Nat) (r q n : Nat)
    (hcase : (r = 15 ∧ q = 6) ∨ (r = 3 ∧ q = 12))
    (hn : 2 ≤ n)
    (hs : fullCoefficients w =
      A ++ [r] ++ motifPower [q] n ++ [r] ++ A.reverse)
    (hReady : Ready w) :
    (V w / 10^(A.length+1))%10 = (if q = 6 then 7 else 2) ∧
    (V w / 10^(A.length+2))%10 = (if q = 6 then 6 else 3) ∧
    (V w / 10^(width w-A.length-2))%10 = (if q = 6 then 6 else 3) ∧
    (V w / 10^(width w-A.length-1))%10 = (if q = 6 then 5 else 4) := by
  have hw : width w = A.length + 1 + n + 1 + A.length := by
    unfold width
    rw [hs]
    simp only [List.length_append, List.length_cons, List.length_nil,
      power_length, Nat.zero_add, Nat.one_mul, List.length_reverse]
  have hsL : fullCoefficients w =
      A ++ ([r] ++ motifPower [q] n ++ [r] ++ A.reverse) := by
    simpa only [List.append_assoc] using hs
  have hLow : columns w A.length = r := by
    unfold columns
    rw [hsL]
    simpa only [Nat.add_zero] using
      getD_append_shift A ([r] ++ motifPower [q] n ++ [r] ++ A.reverse) 0
  have hsR : fullCoefficients w =
      (A ++ [r] ++ motifPower [q] n) ++ ([r] ++ A.reverse) := by
    simpa only [List.append_assoc] using hs
  have hRight : columns w (width w-A.length-1) = r := by
    have he : width w-A.length-1 =
        (A ++ [r] ++ motifPower [q] n).length + 0 := by
      simp only [List.length_append, List.length_cons, List.length_nil,
        power_length, Nat.zero_add, Nat.one_mul]
      omega
    unfold columns
    rw [hsR, he, getD_append_shift] <;> rfl
  have hsBand : fullCoefficients w =
      (A ++ [r]) ++ motifPower [q] n ++ (A ++ [r]).reverse := by
    simpa only [List.reverse_append, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.append_assoc] using hs
  have hBand : ∀ i, A.length+1 ≤ i → i < width w-A.length-1 →
      columns w i = q := by
    intro i hlo hhi
    apply column_of_band_shape w (A ++ [r]) q n i hsBand
    · simp only [List.length_append, List.length_cons, List.length_nil,
        Nat.zero_add]
      omega
    · simp only [List.length_append, List.length_cons, List.length_nil,
        Nat.zero_add]
      omega
  have hFirst : ∀ c : Nat, c ≤ 1 →
      (q + (r+c)/10)%10 = (if q = 6 then 7 else 2) := by
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · intro c hc
      change (6 + (15+c)/10)%10 = 7
      omega
    · intro c hc
      change (12 + (3+c)/10)%10 = 2
      omega
  have hBulk : ∀ c : Nat, c ≤ 1 →
      (q + (q+c)/10)%10 = (if q = 6 then 6 else 3) := by
    rcases hcase with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · intro c hc
      change (6 + (6+c)/10)%10 = 6
      omega
    · intro c hc
      change (12 + (12+c)/10)%10 = 3
      omega
  have hLast : ∀ c : Nat, c ≤ 1 →
      (r + (q+c)/10)%10 = (if q = 6 then 5 else 4) := by
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · intro c hc
      change (15 + (6+c)/10)%10 = 5
      omega
    · intro c hc
      change (3 + (12+c)/10)%10 = 4
      omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply digit_from_previous_columns w (A.length+1) r q
      (if q = 6 then 7 else 2) hReady (by omega) (by omega)
    · have he : A.length+1-1 = A.length := by omega
      simpa only [he] using hLow
    · exact hBand _ (by omega) (by omega)
    · exact hFirst
  · apply digit_from_previous_columns w (A.length+2) q q
      (if q = 6 then 6 else 3) hReady (by omega) (by omega)
    · exact hBand _ (by omega) (by omega)
    · exact hBand _ (by omega) (by omega)
    · exact hBulk
  · apply digit_from_previous_columns w (width w-A.length-2) q q
      (if q = 6 then 6 else 3) hReady (by omega) (by omega)
    · exact hBand _ (by omega) (by omega)
    · exact hBand _ (by omega) (by omega)
    · exact hBulk
  · apply digit_from_previous_columns w (width w-A.length-1) q r
      (if q = 6 then 5 else 4) hReady (by omega) (by omega)
    · exact hBand _ (by omega) (by omega)
    · exact hRight
    · exact hLast

private theorem scalar_core_aliased_shape
    (f : Frame) (A : List Nat) (r q k : Nat)
    (hleft : f.left = (A ++ [r]) ++ [q]) (hm : f.motif = [q]) :
    ∃ n : Nat, 2 ≤ n ∧ fullCoefficients ((scalarCore f).word k) =
      A ++ [r] ++ motifPower [q] n ++ [r] ++ A.reverse := by
  let w : Word := (scalarCore f).word k
  have hp : w.pairs = (A ++ [r]) ++ motifPower [q] (k+2) := by
    change (f.left ++ motifPower f.motif (k+1)) ++ [] = _
    rw [hleft, hm, List.append_nil, List.append_assoc]
    rfl
  have hc : w.center = none ∨ w.center = some q := by
    cases hf : f.center with
    | none =>
      left
      change (scalarCore f).center = none
      unfold scalarCore
      rw [hf] <;> rfl
    | some c =>
      right
      change (scalarCore f).center = some q
      unfold scalarCore
      rw [hm, hf] <;> rfl
  have hs : ∃ n : Nat, 2 ≤ n ∧
      fullCoefficients w =
        (A ++ [r]) ++ motifPower [q] n ++ (A ++ [r]).reverse := by
    rcases hc with hc | hc
    · refine ⟨(k+2)+(k+2), by omega, ?_⟩
      calc
        fullCoefficients w =
            (A ++ [r]) ++
              (motifPower [q] (k+2) ++ motifPower [q] (k+2)) ++
                (A ++ [r]).reverse := by
          simp only [fullCoefficients, hp, hc, Option.toList_none,
            List.append_nil, List.reverse_append, singleton_power_reverse,
            List.append_assoc]
        _ = (A ++ [r]) ++ motifPower [q] ((k+2)+(k+2)) ++
              (A ++ [r]).reverse := by rw [power_append]
    · refine ⟨((k+2)+1)+(k+2), by omega, ?_⟩
      have hmid : motifPower [q] (k+2) ++ [q] =
          motifPower [q] ((k+2)+1) := power_commute [q] (k+2)
      calc
        fullCoefficients w =
            (A ++ [r]) ++
              ((motifPower [q] (k+2) ++ [q]) ++ motifPower [q] (k+2)) ++
                (A ++ [r]).reverse := by
          simp only [fullCoefficients, hp, hc, Option.toList_some,
            List.reverse_append, singleton_power_reverse, List.append_assoc]
        _ = (A ++ [r]) ++ motifPower [q] (((k+2)+1)+(k+2)) ++
              (A ++ [r]).reverse := by rw [hmid, power_append]
  obtain ⟨n, hn, hs⟩ := hs
  refine ⟨n, hn, ?_⟩
  simpa only [List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.append_assoc] using hs

/-- Exact normalized boundary digits for the scalar-core one-stock seam.
N is the full-coefficient width, not an assumed canonical decimal width. -/
theorem scalar_core_single_stock_boundary_digits
    (f : Frame) (A : List Nat) (r q k : Nat)
    (hcase : (r = 15 ∧ q = 6) ∨ (r = 3 ∧ q = 12))
    (hleft : f.left = (A ++ [r]) ++ [q]) (hm : f.motif = [q])
    (hReady : Ready ((scalarCore f).word k)) :
    (V ((scalarCore f).word k) / 10^(A.length+1))%10 =
      (if q = 6 then 7 else 2) ∧
    (V ((scalarCore f).word k) / 10^(A.length+2))%10 =
      (if q = 6 then 6 else 3) ∧
    (V ((scalarCore f).word k) /
      10^(width ((scalarCore f).word k)-A.length-2))%10 =
      (if q = 6 then 6 else 3) ∧
    (V ((scalarCore f).word k) /
      10^(width ((scalarCore f).word k)-A.length-1))%10 =
      (if q = 6 then 5 else 4) := by
  obtain ⟨n, hn, hs⟩ := scalar_core_aliased_shape f A r q k hleft hm
  exact aliased_band_boundary ((scalarCore f).word k) A r q n hcase hn hs hReady

end P196.OriginalMotifScalarSingleStockDigits

#print axioms P196.OriginalMotifScalarSingleStockDigits.scalar_core_single_stock_boundary_digits
