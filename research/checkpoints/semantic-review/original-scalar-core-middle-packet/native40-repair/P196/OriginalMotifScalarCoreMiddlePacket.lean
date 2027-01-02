import P196.OriginalMotifScalarCoreProjection

/-!
Ordinary decimal middle-packet cancellation for the same scalar-core value.
The original coefficient row is first normalized by DecimalDigits.carry/output.
The true canonical width is retained for n, and that SAME width is retained for
the padded digit reversal. This is not an identification of centralDefect with
the packet coefficient, and it does not preserve an entry before scalarCore.

middlePacket is the literal expansion of the public centerCoefficient and
leadingCoefficient definitions supplied in fea92ab / 61542af. No packet
dynamics or reconstruction result is imported or reproved here.
power_length and power_commute are literal adapters from qualified
OriginalMotifGeometricValue 6a039101006590557ca5d80bf482deac4719b377.
SOURCE_ONLY_UNCOMPILED.
-/
namespace P196.OriginalMotifScalarCoreMiddlePacket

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

/-- The exact ordinary packet coefficient, with the supplied width kept literal. -/
def middlePacket (m S K W n : Nat) : Int :=
  (↑(((10^m-1)*n+n%10^(S+m))/10^K) : Int) -
    ↑((10^(W-S)*(n/10^(W-(S+m))-n/10^(W-S))+
      10^m*(n%10^S))/10^K)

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

private theorem band_columns (w : Word) (A : List Nat) (q n i : Nat)
    (hp : w.pairs = A ++ motifPower [q] n)
    (hc : w.center = none ∨ w.center = some q)
    (hlo : A.length ≤ i) (hhi : i < width w - A.length) :
    columns w i = q := by
  have hs : ∃ N, fullCoefficients w = A ++ motifPower [q] N ++ A.reverse := by
    rcases hc with hc | hc
    · refine ⟨n+n, ?_⟩
      calc
        fullCoefficients w =
            A ++ (motifPower [q] n ++ motifPower [q] n) ++ A.reverse := by
          simp only [fullCoefficients, hp, hc, Option.toList_none,
            List.append_nil, List.reverse_append, singleton_power_reverse,
            List.append_assoc]
        _ = A ++ motifPower [q] (n+n) ++ A.reverse := by rw [power_append]
    · refine ⟨(n+1)+n, ?_⟩
      have hmid : motifPower [q] n ++ [q] = motifPower [q] (n+1) :=
        power_commute [q] n
      calc
        fullCoefficients w =
            A ++ ((motifPower [q] n ++ [q]) ++ motifPower [q] n) ++
              A.reverse := by
          simp only [fullCoefficients, hp, hc, Option.toList_some,
            List.reverse_append, singleton_power_reverse, List.append_assoc]
        _ = A ++ motifPower [q] ((n+1)+n) ++ A.reverse := by
          rw [hmid, power_append]
  rcases hs with ⟨N, hs⟩
  exact column_of_band_shape w A q N i hs hlo hhi

private theorem scalar_core_columns (f : Frame) (q k i : Nat)
    (hm : f.motif = [q]) (hlo : f.left.length ≤ i)
    (hhi : i < width ((scalarCore f).word k) - f.left.length) :
    columns ((scalarCore f).word k) i = q := by
  have hp : ((scalarCore f).word k).pairs =
      f.left ++ motifPower [q] (k+1) := by
    change (f.left ++ motifPower f.motif (k+1)) ++ [] =
      f.left ++ motifPower [q] (k+1)
    rw [hm, List.append_nil]
  have hc : ((scalarCore f).word k).center = none ∨
      ((scalarCore f).word k).center = some q := by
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
  exact band_columns ((scalarCore f).word k) f.left q (k+1) i hp hc hlo hhi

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

/-- One actual carry reset inside the scalar bulk gives its ordinary decimal digit. -/
theorem scalar_core_decimal_digit
    (f : Frame) (q k i : Nat) (hq : q = 6 ∨ q = 12)
    (hm : f.motif = [q]) (hReady : Ready ((scalarCore f).word k))
    (hlo : f.left.length + 1 ≤ i)
    (hhi : i < width ((scalarCore f).word k) - f.left.length) :
    (V ((scalarCore f).word k) / 10^i) % 10 =
      (if q = 6 then 6 else 3) := by
  let w : Word := (scalarCore f).word k
  have hbound : ∀ j, j < width w → columns w j ≤ 18 := by
    intro j hj
    exact hReady.2.2.1 ⟨j, hj⟩
  have hi : i < width w := by
    change i < width ((scalarCore f).word k)
    omega
  have hip : i-1+1 = i := by omega
  have hprev : columns w (i-1) = q :=
    scalar_core_columns f q k (i-1) hm (by omega) (by omega)
  have hnow : columns w i = q :=
    scalar_core_columns f q k i hm (by omega) hhi
  have hb := carry_bounded (columns w) (width w) hbound (i-1) (by omega)
  have hc : carry (columns w) i = (if q = 6 then 0 else 1) := by
    rw [← hip, carry, hprev]
    rcases hq with rfl | rfl
    · change (6 + carry (columns w) (i-1)) / 10 = 0
      omega
    · change (12 + carry (columns w) (i-1)) / 10 = 1
      omega
  change (value (columns w) (width w) / 10^i) % 10 = _
  rw [normalized_value_digit (columns w) (width w) i hbound hi]
  unfold output
  rw [hnow, hc]
  rcases hq with rfl | rfl <;> decide

private theorem remainder_step (n j : Nat) :
    n % 10^(j+1) =
      n % 10^j + 10^j * ((n / 10^j) % 10) := by
  have h0 := Nat.mod_add_div n (10^j)
  have h1 := Nat.mod_add_div (n / 10^j) 10
  have h2 := Nat.mod_add_div n (10^(j+1))
  have hd : n / 10^j / 10 = n / 10^(j+1) := by
    rw [Nat.div_div_eq_div_mul, Nat.pow_succ]
  have hs := congrArg (fun x => 10^j * x) h1
  simp only [Nat.mul_add] at hs
  have hm : 10^j * (10 * (n / 10^j / 10)) =
      10^(j+1) * (n / 10^(j+1)) := by
    rw [hd, Nat.pow_succ, Nat.mul_assoc]
  rw [hm] at hs
  omega

private theorem correction_step (n m j : Nat)
    (hd : (n / 10^(j+m)) % 10 = (n / 10^j) % 10) :
    10^m * (n % 10^j) + n % 10^(j+1+m) =
      10^m * (n % 10^(j+1)) + n % 10^(j+m) := by
  have h0 := remainder_step n j
  have h1 := remainder_step n (j+m)
  have hi : j+m+1 = j+1+m := by omega
  rw [hi] at h1
  have hs := congrArg (fun x => 10^m * x) h0
  simp only [Nat.mul_add] at hs
  have hm : 10^m * (10^j * ((n / 10^j) % 10)) =
      10^(j+m) * ((n / 10^(j+m)) % 10) := by
    rw [hd, Nat.pow_add]
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  rw [hm] at hs
  omega

private theorem correction_transport (n m S T : Nat) (hST : S ≤ T)
    (hp : ∀ j, S ≤ j → j < T →
      (n / 10^(j+m)) % 10 = (n / 10^j) % 10) :
    10^m * (n % 10^S) + n % 10^(T+m) =
      10^m * (n % 10^T) + n % 10^(S+m) := by
  have aux : ∀ r, S+r ≤ T →
      10^m * (n % 10^S) + n % 10^(S+r+m) =
        10^m * (n % 10^(S+r)) + n % 10^(S+m) := by
    intro r
    induction r with
    | zero => intro _; rfl
    | succ r ih =>
        intro hrt
        have hprev := ih (by omega)
        have hstep := correction_step n m (S+r)
          (hp (S+r) (by omega) (by omega))
        have hi : S+Nat.succ r = S+r+1 := by omega
        rw [hi]
        omega
  have h := aux (T-S) (by omega)
  have hi : S+(T-S) = T := by omega
  simpa only [hi] using h

private theorem no_middle_numerator (n m S H : Nat) (hcut : S+m ≤ H)
    (hp : ∀ j, S ≤ j → j < H-m →
      (n / 10^(j+m)) % 10 = (n / 10^j) % 10) :
    (10^m-1)*n+n%10^(S+m) =
      10^H*(n/10^(H-m)-n/10^H)+10^m*(n%10^S) := by
  have ht : H-m+m = H := by omega
  have htransport := correction_transport n m S (H-m) (by omega) hp
  rw [ht] at htransport
  have hd : n / 10^(H-m) / 10^m = n / 10^H := by
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, ht]
  have hle : n / 10^H ≤ n / 10^(H-m) := by
    rw [← hd]
    exact Nat.div_le_self _ _
  have hsub := congrArg (fun x => 10^H * x) (Nat.sub_add_cancel hle)
  simp only [Nat.mul_add] at hsub
  have h0 := Nat.mod_add_div n (10^(H-m))
  have h1 := Nat.mod_add_div n (10^H)
  have hscale := congrArg (fun x => 10^m * x) h0
  simp only [Nat.mul_add] at hscale
  have hpow : 10^m * 10^(H-m) = 10^H := by
    rw [← Nat.pow_add]
    congr 1
    omega
  rw [← Nat.mul_assoc, hpow] at hscale
  have hpos : 0 < 10^m := Nat.pow_pos (by decide)
  have hone : (10^m-1)+1 = 10^m := by omega
  have hleft := congrArg (fun x => x*n) hone
  simp only [Nat.add_mul, Nat.one_mul] at hleft
  omega

private theorem middlePacket_zero_of_period (n m S K W : Nat)
    (hcut : S+m ≤ W-S)
    (hp : ∀ j, S ≤ j → j < W-S-m →
      (n / 10^(j+m)) % 10 = (n / 10^j) % 10) :
    middlePacket m S K W n = 0 := by
  have h := no_middle_numerator n m S (W-S) hcut hp
  have hi : W-S-m = W-(S+m) := by omega
  rw [hi] at h
  unfold middlePacket
  rw [h, Int.sub_self]

/-- Both exact ordinary middle coefficients vanish when both cuts lie in the
actual normalized scalar bulk. The reverse uses the same supplied width W. -/
theorem scalar_core_middle_packets_zero
    (f : Frame) (q k n m S K W : Nat) (d : Nat → Nat)
    (hq : q = 6 ∨ q = 12) (hm : f.motif = [q])
    (hReady : Ready ((scalarCore f).word k))
    (hvalue : V ((scalarCore f).word k) = n)
    (hcanonical : Canonical n d W)
    (hlo : f.left.length + 1 ≤ S)
    (hcut : S+m ≤ W-S)
    (hhi : W-S ≤ width ((scalarCore f).word k) - f.left.length) :
    middlePacket m S K W n = 0 ∧
      middlePacket m S K W (Lychrel196.reverse10 n) = 0 := by
  rcases hcanonical with ⟨hW, hd, hlead, hdvalue⟩
  have hconstant : ∀ i, S ≤ i → i < W-S →
      (n / 10^i) % 10 = (if q = 6 then 6 else 3) := by
    intro i hSi hi
    have h := scalar_core_decimal_digit f q k i hq hm hReady
      (by omega) (by omega)
    rw [hvalue] at h
    exact h
  have hnd : ∀ i, i < W → (n / 10^i) % 10 = d i := by
    intro i hi
    rw [← hdvalue]
    exact bounded_value_digit d W i hd hi
  have hconstantD : ∀ i, S ≤ i → i < W-S →
      d i = (if q = 6 then 6 else 3) := by
    intro i hSi hi
    rw [← hnd i (by omega)]
    exact hconstant i hSi hi
  have href : Lychrel196.reverse10 n = value (reflected d W) W := by
    rw [← hdvalue]
    exact reverse10_value d W hd (Or.inr hlead)
  have hrbound : ∀ i, i < W → reflected d W i ≤ 9 := by
    intro i hi
    unfold reflected
    exact hd _ (by omega)
  have hrd : ∀ i, i < W →
      (Lychrel196.reverse10 n / 10^i) % 10 = d (W-1-i) := by
    intro i hi
    rw [href]
    exact bounded_value_digit (reflected d W) W i hrbound hi
  have hrconstant : ∀ i, S ≤ i → i < W-S →
      (Lychrel196.reverse10 n / 10^i) % 10 =
        (if q = 6 then 6 else 3) := by
    intro i hSi hi
    rw [hrd i (by omega)]
    exact hconstantD (W-1-i) (by omega) (by omega)
  constructor
  · apply middlePacket_zero_of_period n m S K W hcut
    intro j hSj hj
    rw [hconstant (j+m) (by omega) (by omega),
      hconstant j hSj (by omega)]
  · apply middlePacket_zero_of_period (Lychrel196.reverse10 n) m S K W hcut
    intro j hSj hj
    rw [hrconstant (j+m) (by omega) (by omega),
      hrconstant j hSj (by omega)]

end P196.OriginalMotifScalarCoreMiddlePacket

#print axioms P196.OriginalMotifScalarCoreMiddlePacket.middlePacket
#print axioms P196.OriginalMotifScalarCoreMiddlePacket.scalar_core_decimal_digit
#print axioms P196.OriginalMotifScalarCoreMiddlePacket.scalar_core_middle_packets_zero
