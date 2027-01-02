import P196.OriginalMotifScalarCoreProjection
import P196.OriginalMotifDecimalWidth

/-!
Fixed ordinary caps of the SAME original scalarCore value.
The public geometric quadratic supplies the coefficient value; the public
original-edge decimal-width theorem selects the CURRENT canonical width.
Packing holds for either binary h, while actual quotient caps use e.overflow.
coefficientValue_nil/cons, int_pow_add and power_length are literal adapters
from qualified GeometricValue 6a039101. scalar_core_width is literal from
UniformCuts 9119e592, using only original definitions and power_length.
No imported private name or donor native credit is used.
No converse LegalLift, all-S search, actual196 ancestry, safety transfer,
or identification with next numeric growth is asserted.
SOURCE_ONLY_UNCOMPILED.
-/
namespace P196.OriginalMotifScalarCoreFixedCaps
open DecimalDigits FoldedDecimal DecimalQuantitativeMass
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalMotifCertificate P196.OriginalMotifGeometricValue
open P196.OriginalMotifZeroDefectCommutation
open P196.OriginalMotifScalarCoreProjection P196.OriginalMotifDecimalWidth
open P196.OriginalArithmeticGuard (V)
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem coefficientValue_nil : coefficientValue [] = 0 := rfl

private theorem coefficientValue_cons (q : Nat) (xs : List Nat) :
    coefficientValue (q :: xs) = (q : Int) + 10 * coefficientValue xs := by
  have h := value_shift (fun i => (q :: xs).getD i 0) xs.length
  simpa only [coefficientValue, List.length_cons, List.getD_cons_zero,
    List.getD_cons_succ, Int.ofNat_add, Int.ofNat_mul] using congrArg Int.ofNat h

private theorem int_pow_add (a : Int) (m n : Nat) :
    a ^ (m + n) = a ^ m * a ^ n := by
  induction n with
  | zero => simp only [Nat.add_zero, Int.pow_zero, Int.mul_one]
  | succ n ih =>
      rw [Nat.add_succ, Int.pow_succ, ih, Int.pow_succ, Int.mul_assoc]

private theorem power_length (B : List Nat) (n : Nat) :
    (motifPower B n).length = B.length * n := by
  induction n with
  | zero => simp only [motifPower, List.length_nil, Nat.mul_zero]
  | succ n ih =>
      simp only [motifPower, List.length_append, ih, Nat.mul_succ]
      exact Nat.add_comm _ _

private theorem scalar_core_width (f : Frame) (q k : Nat)
    (hm : f.motif = [q]) :
    width ((scalarCore f).word k) =
      2 * (f.left.length + (k+1)) + (scalarCore f).center.toList.length := by
  unfold width fullCoefficients Frame.word scalarCore
  simp only [List.length_append, List.length_reverse, List.length_nil,
    List.length_cons, power_length, hm, Nat.add_zero, Nat.one_mul]
  omega

private theorem cast_ten_pow (n : Nat) :
    ((10^n : Nat) : Int) = (10 : Int)^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Nat.pow_succ, Int.ofNat_mul, ih, Int.pow_succ] <;> rfl

private theorem core_center (f : Frame) (q : Nat)
    (hm : f.motif = [q]) :
    (scalarCore f).center = f.center.map (fun _ => q) := by
  unfold scalarCore
  rw [hm] <;> rfl

private theorem core_nine_value {f g : Frame}
    (e : MotifEdge (scalarCore f) g) (q k : Nat)
    (hm : f.motif = [q]) :
    9 * V ((scalarCore f).word k) + 10^f.left.length * q =
      9 * value (fun i => f.left.getD i 0) f.left.length +
        10^f.left.length *
          10^(2*k + (scalarCore f).center.toList.length + 2) *
          (q + 9 * value (fun i => f.left.reverse.getD i 0)
            f.left.reverse.length) := by
  have hz : centralDefect (scalarCore f) = 0 := by
    apply (motif_edge_zero_defect_iff_commutation e).mpr
    change f.motif ++
        fullCoefficients (⟨[], (scalarCore f).center⟩ : Word) =
      fullCoefficients (⟨[], (scalarCore f).center⟩ : Word) ++
        f.motif.reverse
    rw [hm, core_center f q hm]
    cases f.center <;> rfl
  have hlen : (scalarCore f).motif.length = 1 := by
    change f.motif.length = 1
    rw [hm] <;> rfl
  have hval : coefficientValue (scalarCore f).motif = (q : Int) := by
    change coefficientValue f.motif = (q : Int)
    rw [hm, coefficientValue_cons, coefficientValue_nil] <;>
      simp only [Int.mul_zero, Int.add_zero]
  have hrev : coefficientValue (scalarCore f).motif.reverse = (q : Int) := by
    change coefficientValue f.motif.reverse = (q : Int)
    rw [hm]
    change coefficientValue [q] = (q : Int)
    rw [coefficientValue_cons, coefficientValue_nil] <;>
      simp only [Int.mul_zero, Int.add_zero]
  have hw : width (⟨(scalarCore f).right, (scalarCore f).center⟩ : Word) =
      (scalarCore f).center.toList.length := by
    change width (⟨[], (scalarCore f).center⟩ : Word) = _
    simp only [width, fullCoefficients, List.nil_append, List.reverse_nil,
      List.append_nil]
  have hg := frame_value_quadratic (scalarCore f) k
  dsimp only at hg
  rw [hlen, (show (10 : Int)^1 = 10 from rfl), hval, hrev, hz, hw] at hg
  simp only [Int.mul_zero, Int.zero_mul, Int.add_zero] at hg
  have hg' :
      9 * (V ((scalarCore f).word k) : Int) =
        9 * coefficientValue f.left - (10 : Int)^f.left.length * q +
        (10 : Int)^f.left.length *
          ((10 : Int)^(scalarCore f).center.toList.length *
            ((10 : Int)^(k+1) * (10 : Int)^(k+1))) *
          (q + 9 * coefficientValue f.left.reverse) := by
    simpa only [scalarCore, (show (10 : Int) - 1 = 9 from rfl),
      Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] using hg
  have hp :
      (10 : Int)^(scalarCore f).center.toList.length *
        ((10 : Int)^(k+1) * (10 : Int)^(k+1)) =
      (10 : Int)^(2*k + (scalarCore f).center.toList.length + 2) := by
    rw [← int_pow_add (10 : Int) (k+1) (k+1),
      ← int_pow_add (10 : Int) (scalarCore f).center.toList.length
        ((k+1)+(k+1))]
    congr 1
    omega
  rw [hp] at hg'
  apply Int.ofNat_inj.mp
  simp only [Int.ofNat_add, Int.ofNat_mul, cast_ten_pow]
  change 9 * (V ((scalarCore f).word k) : Int) +
      (10 : Int)^f.left.length * q =
    9 * coefficientValue f.left +
      (10 : Int)^f.left.length *
        (10 : Int)^(2*k + (scalarCore f).center.toList.length + 2) *
        (q + 9 * coefficientValue f.left.reverse)
  omega

private def ones : Nat → Nat
  | 0 => 0
  | n+1 => 1 + 10 * ones n

private theorem ones_closed (n : Nat) : 9 * ones n + 1 = 10^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [ones, Nat.pow_succ]
      omega

private theorem ones_quotient (n : Nat) :
    ones n = (10^n-1)/9 := by
  have h := ones_closed n
  omega

private theorem ones_succ_right (n : Nat) :
    ones (n+1) = ones n + 10^n := by
  have h := ones_closed n
  simp only [ones]
  omega

private theorem packed_tail
    (N T R A n q : Nat) (hq : q = 6 ∨ q = 12)
    (h : 9*N + A*q = 9*T + A*10^(n+1)*(q+9*R)) :
    N = T + (q-10*(q/10))*A +
      10*A*((q-9*(q/10))*ones n + 10^n*(R+q/10)) := by
  have hshuffle (u v w z : Nat) :
      (u*v)*(w*z) = (u*w)*(v*z) := by
    rw [Nat.mul_assoc u v (w*z), Nat.mul_left_comm v w z,
      ← Nat.mul_assoc u w (v*z)]
  have hs : 9*(A*ones n)+A = A*10^n := by
    calc
      9*(A*ones n)+A = A*(9*ones n+1) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm A 9 (ones n)]
      _ = A*10^n := congrArg (fun z : Nat => A*z) (ones_closed n)
  have hnorm :
      A*10^(n+1)*(q+9*R) =
        (10*q)*(A*10^n)+90*((A*10^n)*R) := by
    rw [Nat.pow_succ, ← Nat.mul_assoc A (10^n) 10,
      Nat.mul_comm (A*10^n) 10, Nat.mul_add,
      hshuffle 10 (A*10^n) 9 R,
      Nat.mul_assoc 10 (A*10^n) q, Nat.mul_comm (A*10^n) q,
      ← Nat.mul_assoc 10 q (A*10^n)]
  rw [hnorm] at h
  rcases hq with rfl | rfl
  · change N = T + 6*A + 10*A*(6*ones n + 10^n*R)
    rw [Nat.mul_add, hshuffle 10 A 6 (ones n),
      Nat.mul_assoc 10 A (10^n*R), ← Nat.mul_assoc A (10^n) R]
    omega
  · change N = T + 2*A + 10*A*(3*ones n + 10^n*(R+1))
    rw [Nat.mul_add (10^n) R 1, Nat.mul_one,
      Nat.mul_add (10*A) (3*ones n) (10^n*R+10^n),
      Nat.mul_add (10*A) (10^n*R) (10^n),
      hshuffle 10 A 3 (ones n), Nat.mul_assoc 10 A (10^n*R),
      ← Nat.mul_assoc A (10^n) R, Nat.mul_assoc 10 A (10^n)]
    omega

/-- Exact packing for either binary cut convention. The original edge is
retained; its own overflow is selected only by the next theorem's width claim. -/
theorem scalar_core_cap_packing
    {f g : Frame} (e : MotifEdge (scalarCore f) g)
    (q h : Nat) (hq : q = 6 ∨ q = 12)
    (hm : f.motif = [q]) (hh : h ≤ 1) :
    let L := f.left.length
    let c := (scalarCore f).center.toList.length
    let b := q/10
    let d := q-9*b
    let T := value (fun i => f.left.getD i 0) L
    let R := value (fun i => f.left.reverse.getD i 0) f.left.reverse.length
    let H := 10^(L+1)
    let x := T + (q-10*b)*10^L
    let y := if h = 0 then 10*(R+b)+d else R+b
    ∀ k : Nat,
      V ((scalarCore f).word k) =
        x + H * (d*((10^(2*k+c+h)-1)/9) + 10^(2*k+c+h)*y) := by
  dsimp only
  intro k
  have hn := core_nine_value e q k hm
  have hn' :
      9 * V ((scalarCore f).word k) + 10^f.left.length*q =
        9 * value (fun i => f.left.getD i 0) f.left.length +
          10^f.left.length *
            10^((2*k+(scalarCore f).center.toList.length+1)+1) *
            (q+9*value (fun i => f.left.reverse.getD i 0)
              f.left.reverse.length) := by
    simpa only [Nat.add_assoc] using hn
  have hp := packed_tail (V ((scalarCore f).word k))
    (value (fun i => f.left.getD i 0) f.left.length)
    (value (fun i => f.left.reverse.getD i 0) f.left.reverse.length)
    (10^f.left.length) (2*k+(scalarCore f).center.toList.length+1)
    q hq hn'
  have hH : 10^(f.left.length+1) = 10*10^f.left.length := by
    rw [Nat.pow_succ, Nat.mul_comm]
  have hcases : h = 0 ∨ h = 1 := by omega
  rcases hcases with rfl | rfl
  · simp only [if_pos (show (0 : Nat) = 0 from rfl), ite_true, Nat.add_zero]
    rw [hH, ← ones_quotient]
    rw [hp, ones_succ_right, Nat.pow_succ]
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc,
      Nat.mul_left_comm, Nat.mul_comm, Nat.add_assoc,
      Nat.add_left_comm, Nat.add_comm]
  · simp only [if_neg (by decide : ¬ (1 : Nat) = 0)]
    rw [hH, ← ones_quotient]
    exact hp

private theorem bounded_coefficient_value
    (a : Nat → Nat) (L : Nat)
    (ha : ∀ i, i < L → a i ≤ 18) :
    value a L + 2 ≤ 2*10^L := by
  revert ha
  induction L with
  | zero =>
      intro ha
      simp only [value, Nat.pow_zero, Nat.mul_one] <;> omega
  | succ L ih =>
      intro ha
      have ht := ih (fun i hi => ha i (by omega))
      have hm := Nat.mul_le_mul_right (10^L) (ha L (by omega))
      simp only [value, Nat.pow_succ]
      omega

private theorem bounded_digit_value
    (a : Nat → Nat) (L : Nat)
    (ha : ∀ i, i < L → a i ≤ 9) :
    value a L < 10^L := by
  revert ha
  induction L with
  | zero => intro ha; simp only [value, Nat.pow_zero]; omega
  | succ L ih =>
      intro ha
      have ht := ih (fun i hi => ha i (by omega))
      have hm := Nat.mul_le_mul_right (10^L) (ha L (by omega))
      simp only [value, Nat.pow_succ]
      omega

private theorem canonical_cap_bounds
    (n S W : Nat) (hn : 0 < n) (hS : 0 < S) (hSW : S ≤ W)
    (hW : decimalLength n = W) :
    0 < n/10^(W-S) ∧ 10^(S-1) ≤ n/10^(W-S) ∧
      n/10^(W-S) < 10^S := by
  obtain ⟨a, U, ha⟩ := canonical_exists n hn
  have hlen := decimalLength_of_canonical n a U ha
  have hUW : U = W := by omega
  have hc : Canonical n a W := by simpa only [hUW] using ha
  have hupper : n < 10^W := by
    rw [← hc.2.2.2]
    exact bounded_digit_value a W hc.2.1
  have hsucc : W-1+1 = W := by omega
  have hrec : value a (W-1+1) =
      value a (W-1) + a (W-1)*10^(W-1) := rfl
  rw [hsucc, hc.2.2.2] at hrec
  have hleadPos := hc.2.2.1
  have hlead := Nat.mul_le_mul_right (10^(W-1))
    (show 1 ≤ a (W-1) by omega)
  simp only [Nat.one_mul] at hlead
  have hlower : 10^(W-1) ≤ n := by omega
  have hden : 0 < 10^(W-S) := Nat.pow_pos (by decide)
  have hexp : (S-1)+(W-S) = W-1 := by omega
  have hcanonical : 10^(S-1) ≤ n/10^(W-S) := by
    apply (Nat.le_div_iff_mul_le hden).mpr
    rw [← Nat.pow_add, hexp]
    exact hlower
  have hleadPower : 0 < 10^(S-1) := Nat.pow_pos (by decide)
  refine ⟨by omega, hcanonical, ?_⟩
  apply (Nat.div_lt_iff_lt_mul hden).mpr
  have hs : S+(W-S) = W := by omega
  rw [← Nat.pow_add, hs]
  exact hupper

/-- The complete original edge chooses the canonical current width. Both
ordinary caps are the displayed constants for EVERY exponent, including zero. -/
theorem scalar_core_fixed_caps
    {f g : Frame} (e : MotifEdge (scalarCore f) g)
    (q : Nat) (hq : q = 6 ∨ q = 12) (hm : f.motif = [q]) :
    let L := f.left.length
    let S := L+1
    let c := (scalarCore f).center.toList.length
    let h := e.overflow
    let b := q/10
    let d := q-9*b
    let T := value (fun i => f.left.getD i 0) L
    let R := value (fun i => f.left.reverse.getD i 0) f.left.reverse.length
    let H := 10^S
    let x := T+(q-10*b)*10^L
    let y := if h=0 then 10*(R+b)+d else R+b
    0 < S ∧ x < H ∧ (d = 6 ∨ d = 3) ∧
      ∀ k : Nat,
        let ell := 2*k+c+h
        let n := V ((scalarCore f).word k)
        let W := decimalLength n
        W = 2*S+ell ∧
        n = x+H*(d*((10^ell-1)/9)+10^ell*y) ∧
        n%H = x ∧ n/10^(W-S) = y ∧
        0 < y ∧ 10^(S-1) ≤ y ∧ y < H := by
  dsimp only
  obtain ⟨trace, hstart, hend, htrans, hout⟩ := e.prefixPath.realization
  have hleft :
      value (fun i => f.left.getD i 0) f.left.length + 2 ≤
        2*10^f.left.length := by
    apply bounded_coefficient_value
    intro i hi
    exact (htrans i hi).1
  have hA : 0 < 10^f.left.length := Nat.pow_pos (by decide)
  have hH : 10^(f.left.length+1) = 10*10^f.left.length := by
    rw [Nat.pow_succ, Nat.mul_comm]
  have hx :
      value (fun i => f.left.getD i 0) f.left.length +
        (q-10*(q/10))*10^f.left.length < 10^(f.left.length+1) := by
    rw [hH]
    rcases hq with rfl | rfl <;> omega
  have hd : q-9*(q/10) = 6 ∨ q-9*(q/10) = 3 := by
    rcases hq with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  refine ⟨by omega, hx, hd, ?_⟩
  intro k
  let ell := 2*k+(scalarCore f).center.toList.length+e.overflow
  let n := V ((scalarCore f).word k)
  let S := f.left.length+1
  let H := 10^S
  let d := q-9*(q/10)
  let x := value (fun i => f.left.getD i 0) f.left.length +
    (q-10*(q/10))*10^f.left.length
  let R := value (fun i => f.left.reverse.getD i 0) f.left.reverse.length
  let y := if e.overflow=0 then 10*(R+q/10)+d else R+q/10
  have hwidth : decimalLength n = 2*S+ell := by
    have hw := motif_edge_value_decimalLength e k
    rw [scalar_core_width f q k hm] at hw
    dsimp only [n, S, ell]
    omega
  have hpack : n = x+H*(d*((10^ell-1)/9)+10^ell*y) :=
    scalar_core_cap_packing e q e.overflow hq hm e.start_valid k
  have hHp : 0 < H := Nat.pow_pos (by decide)
  have hPp : 0 < 10^ell := Nat.pow_pos (by decide)
  have hx' : x < H := hx
  have hmid : d*((10^ell-1)/9) < 10^ell := by
    have hr := ones_closed ell
    have hd9 : d ≤ 9 := by
      dsimp only [d]
      rcases hq with rfl | rfl <;> decide
    have hm' := Nat.mul_le_mul_right (ones ell) hd9
    rw [← ones_quotient]
    omega
  have hlo : n%H = x := by
    rw [hpack, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx']
  have hquot : n/H = d*((10^ell-1)/9)+10^ell*y := by
    rw [hpack, Nat.add_mul_div_left _ _ hHp,
      Nat.div_eq_of_lt hx', Nat.zero_add]
  have hpow : 10^(decimalLength n-S) = H*10^ell := by
    have hexp : decimalLength n-S = S+ell := by omega
    rw [hexp, Nat.pow_add]
  have hhi : n/10^(decimalLength n-S) = y := by
    rw [hpow, ← Nat.div_div_eq_div_mul, hquot,
      Nat.add_mul_div_left _ _ hPp,
      Nat.div_eq_of_lt hmid, Nat.zero_add]
  have hr : Ready ((scalarCore f).word k) := (motif_edge_sound e k).1
  have hsym := hr.2.2.2.1 ⟨0, hr.1⟩
  have hlead :
      0 < columns ((scalarCore f).word k)
        (width ((scalarCore f).word k)-1) := by
    have hhead := hr.2.1
    simp only [Nat.sub_zero] at hsym
    omega
  have hn : 0 < n := value_positive
    (columns ((scalarCore f).word k)) (width ((scalarCore f).word k))
    hr.1 hlead
  have hbounds := canonical_cap_bounds n S (decimalLength n)
    hn (by dsimp only [S]; omega) (by omega) rfl
  rw [hhi] at hbounds
  exact ⟨hwidth, hpack, hlo, hhi, hbounds.1, hbounds.2.1, hbounds.2.2⟩

end P196.OriginalMotifScalarCoreFixedCaps

#print axioms P196.OriginalMotifScalarCoreFixedCaps.scalar_core_cap_packing
#print axioms P196.OriginalMotifScalarCoreFixedCaps.scalar_core_fixed_caps
