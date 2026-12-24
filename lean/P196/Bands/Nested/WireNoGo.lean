import P196.Bands.Nested.Step

/-!
# Stationary 9-wire impossibility (p11 and p12) and the Moving-Seam Envelope Lemma

This module provides two machine-checked components for the base-10 hierarchical (nested-band)
obstruction analysis:

1. **Formal Envelope Lemmas (`envelope_stat`, `envelope_moving`, `envelope_moving_strict`)**:
   Any periodic front trajectory `c(t + N) = c(t) + delta` with `0 < Bud * delta ≤ N` admits a
   lower envelope `f(t) ≤ c(t)` that attains `c(t*)` at some step `t*`, advances by at most `+1`
   per step, and enforces at least `Bud` steps between any two shifts (plus a zero-cooldown wait
   step when `Bud * delta < N`).  This formally justifies the `Bud`-cooldown moving-frame
   relaxations (`mc_shift`, `mc_shift_wire`, `top_band_mc2`).

2. **Real-arithmetic stationary 9-wire no-go (`p11_wire_stat_nogo`, `p12_wire_stat_nogo`)**:
   Connected directly to `Agent120.Neutral.step 10`, `val 10`, `digits 10`, and `pairs`, we prove
   that on the decimal `p11` 9-wire (`clk = 00001110001`, forward carry `s = 00111010011`) and the
   decimal `p12` 9-wire (`clk = 100010001000`, forward carry `s = 100101011010`, covering all three
   time rotations), **no** reverse-and-add orbit — periodic, quasi-periodic, or arbitrary, of any
   inner structure or depth `≥ 2` — can maintain a stationary `9`-wire directly below an off-wire
   cell (`P_t[F] ≠ 9`) for `28` consecutive steps (`p11`) or `25` consecutive steps (`p12`).
   In particular, no stationary-seam (`Δq = 0`) hierarchical (`k`-level) certificate exists on
   either the `p11` or `p12` 9-wire.

Nothing here makes any claim about 196 or proves existence of a decimal Lychrel number.
-/

namespace NestedBand.WireNoGo

open Agent120.Neutral LatticeBand

/-! ## Part 1: Stationary and Moving Lower-Envelope Lemmas -/

/-- Minimum of a `Nat`-valued function on `0..k-1`. -/
def minNat (g : Nat → Nat) : Nat → Nat
  | 0 => g 0
  | k + 1 => min (minNat g k) (g (k + 1))

theorem minNat_le (g : Nat → Nat) : ∀ k i, i ≤ k → minNat g k ≤ g i
  | 0, i, hi => by
      have hi0 : i = 0 := by omega
      rw [hi0]; exact Nat.le_refl _
  | k + 1, i, hi => by
      simp only [minNat]
      by_cases h : i ≤ k
      · exact Nat.le_trans (Nat.min_le_left _ _) (minNat_le g k i h)
      · have hik : i = k + 1 := by omega
        rw [hik]; exact Nat.min_le_right _ _

theorem minNat_attained (g : Nat → Nat) : ∀ k, ∃ i, i ≤ k ∧ minNat g k = g i
  | 0 => ⟨0, Nat.le_refl 0, rfl⟩
  | k + 1 => by
      simp only [minNat]
      by_cases h : minNat g k ≤ g (k + 1)
      · rcases minNat_attained g k with ⟨i, hi, heq⟩
        exact ⟨i, by omega, by rw [Nat.min_eq_left h, heq]⟩
      · exact ⟨k + 1, Nat.le_refl _, Nat.min_eq_right (by omega)⟩

theorem periodic_mod (c : Nat → Nat) (N : Nat) (_hN : 0 < N)
    (hper : ∀ t, c (t + N) = c t) : ∀ t, c t = c (t % N) := by
  intro t
  have hdiv : ∀ q r, c (q * N + r) = c r := by
    intro q
    induction q with
    | zero => intro r; simp
    | succ q ih =>
        intro r
        have h1 : (q + 1) * N + r = (q * N + r) + N := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        rw [h1, hper, ih]
  have heq : (t / N) * N + t % N = t := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod t N
  have h := hdiv (t / N) (t % N)
  rw [heq] at h
  exact h

/-- Stationary Envelope Lemma: any `N`-periodic front `c` has a constant lower envelope `F ≤ c(t)`
    attained at some `t* < N`. -/
theorem envelope_stat (c : Nat → Nat) (N : Nat) (hN : 0 < N)
    (hper : ∀ t, c (t + N) = c t) :
    ∃ F : Nat, (∀ t, F ≤ c t) ∧ (∃ t, t < N ∧ F = c t) := by
  refine ⟨minNat c (N - 1), ?_, ?_⟩
  · intro t
    rw [periodic_mod c N hN hper t]
    exact minNat_le c (N - 1) (t % N) (by have := Nat.mod_lt t hN; omega)
  · rcases minNat_attained c (N - 1) with ⟨i, hi, heq⟩
    exact ⟨i, by omega, heq⟩

/-- Minimum of an `Int`-valued function on `0..k`. -/
def minInt (g : Nat → Int) : Nat → Int
  | 0 => g 0
  | k + 1 => min (minInt g k) (g (k + 1))

theorem minInt_le (g : Nat → Int) : ∀ k i, i ≤ k → minInt g k ≤ g i
  | 0, i, hi => by
      have hi0 : i = 0 := by omega
      rw [hi0]; exact Int.le_refl _
  | k + 1, i, hi => by
      simp only [minInt]
      by_cases h : i ≤ k
      · exact Int.le_trans (Int.min_le_left _ _) (minInt_le g k i h)
      · have hik : i = k + 1 := by omega
        rw [hik]; exact Int.min_le_right _ _

theorem minInt_attained (g : Nat → Int) : ∀ k, ∃ i, i ≤ k ∧ minInt g k = g i
  | 0 => ⟨0, Nat.le_refl 0, rfl⟩
  | k + 1 => by
      simp only [minInt]
      by_cases h : minInt g k ≤ g (k + 1)
      · rcases minInt_attained g k with ⟨i, hi, heq⟩
        exact ⟨i, by omega, by rw [Int.min_eq_left h, heq]⟩
      · exact ⟨k + 1, Nat.le_refl _, Int.min_eq_right (by omega)⟩

theorem periodic_shift_diff (c : Nat → Nat) (N delta : Nat) (hN : 0 < N)
    (hper : ∀ t, c (t + N) = c t + delta) :
    ∀ t, ((c (t + N) : Int) - ((delta * (t + N) / N : Nat) : Int)) =
         ((c t : Int) - ((delta * t / N : Nat) : Int)) := by
  intro t
  have h1 : delta * (t + N) = delta * t + delta * N := Nat.mul_add delta t N
  have h2 : (delta * t + delta * N) / N = delta * t / N + delta := by
    rw [Nat.add_mul_div_right _ _ hN]
  rw [hper, h1, h2]
  omega

theorem periodic_int_mod (g : Nat → Int) (N : Nat) (_hN : 0 < N)
    (hper : ∀ t, g (t + N) = g t) : ∀ t, g t = g (t % N) := by
  intro t
  have hdiv : ∀ q r, g (q * N + r) = g r := by
    intro q
    induction q with
    | zero => intro r; simp
    | succ q ih =>
        intro r
        have h1 : (q + 1) * N + r = (q * N + r) + N := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        rw [h1, hper, ih]
  have heq : (t / N) * N + t % N = t := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod t N
  have h := hdiv (t / N) (t % N)
  rw [heq] at h
  exact h

theorem nat_div_mono {a b c : Nat} (hc : 0 < c) (h : a ≤ b) : a / c ≤ b / c := by
  have h1 := Nat.div_add_mod a c
  have h2 := Nat.div_add_mod b c
  have hm := Nat.mod_lt b hc
  by_cases hle : a / c ≤ b / c
  · exact hle
  · have hge : b / c + 1 ≤ a / c := by omega
    have hmul : c * (b / c + 1) ≤ c * (a / c) := Nat.mul_le_mul_left c hge
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega

/-- Exact cooldown between consecutive jumps of `s0(t) = (delta * t) / N`. -/
theorem floor_step_unit (N delta : Nat) (hN : 0 < N) (hle : delta ≤ N) (t : Nat) :
    delta * (t + 1) / N = delta * t / N ∨ delta * (t + 1) / N = delta * t / N + 1 := by
  have hmul : delta * (t + 1) = delta * t + delta := Nat.mul_succ delta t
  rw [hmul]
  have hlo : delta * t / N ≤ (delta * t + delta) / N := nat_div_mono hN (by omega)
  have hhi : (delta * t + delta) / N ≤ (delta * t + N) / N := nat_div_mono hN (by omega)
  have hadd : (delta * t + N) / N = delta * t / N + 1 := Nat.add_div_right (delta * t) hN
  omega

theorem floor_cooldown (N delta Bud : Nat) (hN : 0 < N) (hbud : Bud * delta ≤ N)
    (t1 t2 : Nat) (hlt : t1 < t2)
    (h1 : delta * (t1 + 1) / N = delta * t1 / N + 1)
    (h2 : delta * (t2 + 1) / N = delta * t2 / N + 1) :
    t1 + Bud ≤ t2 := by
  let k := delta * (t1 + 1) / N
  have hk1 : delta * t1 < k * N := by
    have hm : delta * t1 = N * (delta * t1 / N) + delta * t1 % N := (Nat.div_add_mod _ _).symm
    have hmod : delta * t1 % N < N := Nat.mod_lt _ hN
    have hk_eq : k = delta * t1 / N + 1 := h1
    rw [hk_eq, Nat.add_mul, Nat.one_mul, Nat.mul_comm (delta * t1 / N) N]
    omega
  have hle_t2 : k ≤ delta * t2 / N := nat_div_mono hN (Nat.mul_le_mul_left delta (by omega))
  have hk2 : (k + 1) * N ≤ delta * (t2 + 1) := by
    have hle1 : k + 1 ≤ delta * (t2 + 1) / N := by omega
    have hmul := Nat.mul_le_mul_right N hle1
    exact Nat.le_trans hmul (by rw [Nat.mul_comm]; exact Nat.mul_div_le _ _)
  have hbad : delta * (t1 + Bud) < (k + 1) * N := by
    rw [Nat.mul_add, Nat.add_mul, Nat.one_mul]
    have hcomm : delta * Bud = Bud * delta := Nat.mul_comm delta Bud
    omega
  by_cases hle : t1 + Bud ≤ t2
  · exact hle
  · have hle3 : t2 + 1 ≤ t1 + Bud := by omega
    have hmul3 : delta * (t2 + 1) ≤ delta * (t1 + Bud) := Nat.mul_le_mul_left delta hle3
    omega

/-- Moving Envelope Lemma: any front `c(t + N) = c(t) + delta` with `0 < Bud * delta ≤ N`
    admits an `Int`-valued lower envelope `f(t) = floor(delta*t/N) + M` attaining `c(t*)`,
    stepping by `0` or `+1`, shifting by `delta` every `N` steps, and waiting at least `Bud`
    steps between any two shifts. -/
theorem envelope_moving (c : Nat → Nat) (N delta Bud : Nat) (hN : 0 < N)
    (hBud : 0 < Bud) (hbud : Bud * delta ≤ N)
    (hper : ∀ t, c (t + N) = c t + delta) :
    ∃ f : Nat → Int,
      (∀ t, f t ≤ (c t : Int)) ∧
      (∃ t, t < N ∧ f t = (c t : Int)) ∧
      (∀ t, f (t + 1) = f t ∨ f (t + 1) = f t + 1) ∧
      (∀ t, f (t + N) = f t + (delta : Int)) ∧
      (∀ t1 t2, t1 < t2 → f (t1 + 1) = f t1 + 1 → f (t2 + 1) = f t2 + 1 → t1 + Bud ≤ t2) := by
  let g : Nat → Int := fun t => (c t : Int) - ((delta * t / N : Nat) : Int)
  let M : Int := minInt g (N - 1)
  refine ⟨fun t => ((delta * t / N : Nat) : Int) + M, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    have hgp : ∀ u, g (u + N) = g u := periodic_shift_diff c N delta hN hper
    have hgm : g t = g (t % N) := periodic_int_mod g N hN hgp t
    have hle : M ≤ g (t % N) := minInt_le g (N - 1) (t % N) (by have := Nat.mod_lt t hN; omega)
    have hle' : M ≤ (c t : Int) - ((delta * t / N : Nat) : Int) := by
      have := hgm ▸ hle; exact this
    dsimp only
    omega
  · rcases minInt_attained g (N - 1) with ⟨i, hi, heq⟩
    refine ⟨i, by omega, ?_⟩
    have heq' : M = (c i : Int) - ((delta * i / N : Nat) : Int) := heq
    dsimp only
    omega
  · intro t
    have hdle : delta ≤ N := by
      have : 1 * delta ≤ Bud * delta := Nat.mul_le_mul_right delta hBud
      omega
    dsimp only
    rcases floor_step_unit N delta hN hdle t with h0 | h1
    · left; rw [h0]
    · right; rw [h1]; omega
  · intro t
    dsimp only
    have h1 : delta * (t + N) = delta * t + delta * N := Nat.mul_add delta t N
    have h2 : (delta * t + delta * N) / N = delta * t / N + delta := Nat.add_mul_div_right _ _ hN
    rw [h1, h2]; omega
  · intro t1 t2 hlt h1 h2
    dsimp only at h1 h2
    have h1n : delta * (t1 + 1) / N = delta * t1 / N + 1 := by omega
    have h2n : delta * (t2 + 1) / N = delta * t2 / N + 1 := by omega
    exact floor_cooldown N delta Bud hN hbud t1 t2 hlt h1n h2n

/-! ## Part 2: Exact Real-Arithmetic 2-Cell Stationary Wire Soundness -/

/-- Exact 2-cell stationary 9-wire transition predicate (base 10).
    `g ∈ {0,1}` is the overflow bit, `s ∈ {0,1}` is the forward carry exiting the rooted head
    into the `9`-wire, `(w0, w1)` are the two cells directly above the wire boundary `F`, and
    `(w0', w1')` are the next-step values at `F, F+1`. -/
def wireStep2 (g s w0 w1 w0' w1' : Nat) : Bool :=
  let e0 := (w0 + s) % 10
  let a1 := (w0 + s) / 10
  let e1 := (w1 + a1) % 10
  let checkDin (Din : Nat) : Bool :=
    let r1 := (w1 + Din) % 10
    let b1 := (w1 + Din) / 10
    let r0 := (w0 + b1) % 10
    let b0 := (w0 + b1) / 10
    let rb1 := (9 + b0) % 10
    (b0 == 1 - s) &&
    if g == 0 then (w0' == e0 + r0) && (w1' == e1 + r1)
    else (w0' == e0 + rb1) && (w1' == e1 + r0)
  checkDin 0 || checkDin 1

theorem norm_four (a b c d cin : Nat) :
    norm 10 [a, b, c, d] cin =
      ( [(a + cin) % 10,
         (b + (a + cin) / 10) % 10,
         (c + (b + (a + cin) / 10) / 10) % 10,
         (d + (c + (b + (a + cin) / 10) / 10) / 10) % 10],
        (d + (c + (b + (a + cin) / 10) / 10) / 10) / 10 ) := by
  rfl

/-- Helper: `getElem?` on `zipWith` at index `i`. -/
theorem getElem?_zipWith_add (xs ys : List Nat) (i : Nat)
    (hx : xs[i]? = some a) (hy : ys[i]? = some b) :
    (List.zipWith (· + ·) xs ys)[i]? = some (a + b) := by
  induction xs generalizing ys i with
  | nil => simp at hx
  | cons x xs ih =>
      cases ys with
      | nil => simp at hy
      | cons y ys =>
          cases i with
          | zero =>
              simp only [List.getElem?_cons_zero, Option.some.injEq] at hx hy
              subst hx; subst hy; rfl
          | succ i =>
              simp only [List.zipWith_cons_cons, List.getElem?_cons_succ]
              exact ih ys i (by simpa using hx) (by simpa using hy)

theorem getElem?_append_right_eq (xs ys : List Nat) (k : Nat) :
    (xs ++ ys)[xs.length + k]? = ys[k]? := by
  rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

/-- Exact real-arithmetic soundness of `wireStep2`:
    For ANY symmetric decimal pair-word `P = L ++ [9, 9, w0, w1] ++ M ++ [w1, w0, 9, 9] ++ L.reverse`
    (representing integer `val 10 P`, with `M.reverse = M`, entries `≤ 18`, non-empty `L` with
    nonzero head), let `s = (norm 10 L 0).2` be the forward carry into the `9`-wire, let
    `γ = (norm 10 P 0).2` be the overflow bit, and let `P' = pairs (digits 10 (val 10 P))`
    (so `val 10 P' = step 10 (val 10 P)`).
    If the `9`-wire cell directly below `w0` remains `9` (`P'[L.length + 1]? = some 9`),
    then `P'[L.length + 2]? = some w0'` and `P'[L.length + 3]? = some w1'` satisfy
    `wireStep2 γ s w0 w1 w0' w1' = true`. -/
theorem wire_step2_sound (L M : List Nat) (w0 w1 : Nat)
    (hL : ∀ v ∈ L, v ≤ 18) (hM : ∀ v ∈ M, v ≤ 18)
    (hw0 : w0 ≤ 18) (hw1 : w1 ≤ 18)
    (hneL : L ≠ []) (hheadL : L.head? ≠ some 0)
    (hstay9 : (pairs (digits 10 (val 10 (L ++ [9, 9, w0, w1] ++ M ++ [w1, w0, 9, 9] ++ L.reverse))))[L.length + 1]? = some 9) :
    ∃ w0' w1',
      (pairs (digits 10 (val 10 (L ++ [9, 9, w0, w1] ++ M ++ [w1, w0, 9, 9] ++ L.reverse))))[L.length + 2]? = some w0' ∧
      (pairs (digits 10 (val 10 (L ++ [9, 9, w0, w1] ++ M ++ [w1, w0, 9, 9] ++ L.reverse))))[L.length + 3]? = some w1' ∧
      wireStep2
        (norm 10 (L ++ [9, 9, w0, w1] ++ M ++ [w1, w0, 9, 9] ++ L.reverse) 0).2
        (norm 10 L 0).2 w0 w1 w0' w1' = true := by
  let P := L ++ [9, 9, w0, w1] ++ M ++ [w1, w0, 9, 9] ++ L.reverse
  let s := (norm 10 L 0).2
  have hs_le : s ≤ 1 := norm_carry_le_one 10 (by omega) L 0 hL (by omega)
  let DL := (norm 10 L 0).1
  have hDL_len : DL.length = L.length := norm_length 10 L 0
  let D4 := (norm 10 [9, 9, w0, w1] s).1
  let c4 := (norm 10 [9, 9, w0, w1] s).2
  have hc4_le : c4 ≤ 1 := norm_carry_le_one 10 (by omega) [9, 9, w0, w1] s (by
    intro v hv; simp at hv; rcases hv with rfl | rfl | rfl | rfl <;> omega) hs_le
  let DM := (norm 10 M c4).1
  let Din := (norm 10 M c4).2
  have hDin_le : Din ≤ 1 := norm_carry_le_one 10 (by omega) M c4 hM hc4_le
  let D4r := (norm 10 [w1, w0, 9, 9] Din).1
  let bm2 := (norm 10 [w1, w0, 9, 9] Din).2
  have hbm2_le : bm2 ≤ 1 := norm_carry_le_one 10 (by omega) [w1, w0, 9, 9] Din (by
    intro v hv; simp at hv; rcases hv with rfl | rfl | rfl | rfl <;> omega) hDin_le
  let DR := (norm 10 L.reverse bm2).1
  let γ := (norm 10 L.reverse bm2).2
  have hDR_len : DR.length = L.length := by rw [norm_length, List.length_reverse]
  have hγ_le : γ ≤ 1 := norm_carry_le_one 10 (by omega) L.reverse bm2
    (fun v hv => hL v (List.mem_reverse.mp hv)) hbm2_le
  have hnormP : norm 10 P 0 = (DL ++ D4 ++ DM ++ D4r ++ DR, γ) := by
    simp only [P, norm_append, DL, s, D4, c4, DM, Din, D4r, bm2, DR, γ, List.append_assoc]
  have hγ_eq : (norm 10 P 0).2 = γ := by rw [hnormP]
  have hlast : γ = 0 → (DL ++ D4 ++ DM ++ D4r ++ DR).getLast? ≠ some 0 := by
    intro hγ0
    rw [List.getLast?_append]
    cases hLcons : L with
    | nil => exact absurd hLcons hneL
    | cons a tl =>
        have ha_ne : a ≠ 0 := by
          rw [hLcons] at hheadL; simpa using hheadL
        have ha_le : a ≤ 18 := hL a (by rw [hLcons]; simp)
        have hLr : L.reverse = tl.reverse ++ [a] := by rw [hLcons]; simp
        have hDR_eq : norm 10 L.reverse bm2 =
            ((norm 10 tl.reverse bm2).1 ++ [(a + (norm 10 tl.reverse bm2).2) % 10],
             (a + (norm 10 tl.reverse bm2).2) / 10) := by
          rw [hLr, norm_append]; rfl
        have hDR1 : DR = (norm 10 tl.reverse bm2).1 ++ [(a + (norm 10 tl.reverse bm2).2) % 10] :=
          congrArg Prod.fst hDR_eq
        have hγ1 : γ = (a + (norm 10 tl.reverse bm2).2) / 10 :=
          congrArg Prod.snd hDR_eq
        have hct : (norm 10 tl.reverse bm2).2 ≤ 1 :=
          norm_carry_le_one 10 (by omega) tl.reverse bm2
            (fun v hv => hL v (by rw [hLcons]; exact List.mem_cons_of_mem _ (List.mem_reverse.mp hv))) hbm2_le
        rw [hDR1, List.getLast?_append, List.getLast?_singleton]
        change some ((a + (norm 10 tl.reverse bm2).2) % 10) ≠ some 0
        simp only [ne_eq, Option.some.injEq]
        omega
  have hDig : digits 10 (val 10 P) =
      if γ = 0 then (DL ++ D4 ++ DM ++ D4r ++ DR) else (DL ++ D4 ++ DM ++ D4r ++ DR) ++ [1] :=
    digits_of_norm 10 (by omega) P (DL ++ D4 ++ DM ++ D4r ++ DR) γ hnormP hγ_le hlast
  have hD4 : D4 = [(9 + s) % 10, (9 + s) % 10, (w0 + s) % 10, (w1 + (w0 + s) / 10) % 10] := by
    have hs9 : (9 + s) / 10 = s := by omega
    simp only [D4, norm_four, hs9]
  let r1 := (w1 + Din) % 10
  let b1 := (w1 + Din) / 10
  let r0 := (w0 + b1) % 10
  let b0 := (w0 + b1) / 10
  have hb0_le : b0 ≤ 1 := by omega
  have hD4r : D4r = [r1, r0, (9 + b0) % 10, (9 + b0) % 10] := by
    have hb9 : (9 + b0) / 10 = b0 := by omega
    simp only [D4r, norm_four, r1, b1, r0, b0, hb9]
  let e0 := (w0 + s) % 10
  let e1 := (w1 + (w0 + s) / 10) % 10
  let em := (9 + s) % 10
  let rm := (9 + b0) % 10
  have hfwd : ∀ (suf : List Nat),
      (DL ++ D4 ++ suf)[L.length + 1]? = some em ∧
      (DL ++ D4 ++ suf)[L.length + 2]? = some e0 ∧
      (DL ++ D4 ++ suf)[L.length + 3]? = some e1 := by
    intro suf
    rw [List.append_assoc, ← hDL_len]
    refine ⟨?_, ?_, ?_⟩ <;>
    · rw [getElem?_append_right_eq, hD4]; rfl
  rcases (by omega : γ = 0 ∨ γ = 1) with hγ0 | hγ1
  · have hD : digits 10 (val 10 P) = DL ++ D4 ++ DM ++ D4r ++ DR := by rw [hDig, if_pos hγ0]
    have hDrev : (digits 10 (val 10 P)).reverse =
        DR.reverse ++ D4r.reverse ++ (DM.reverse ++ D4.reverse ++ DL.reverse) := by
      rw [hD]; simp [List.reverse_append, List.append_assoc]
    have hD4r_rev : D4r.reverse = [rm, rm, r0, r1] := by rw [hD4r]; rfl
    have hrev_idx :
        (digits 10 (val 10 P)).reverse[L.length + 1]? = some rm ∧
        (digits 10 (val 10 P)).reverse[L.length + 2]? = some r0 ∧
        (digits 10 (val 10 P)).reverse[L.length + 3]? = some r1 := by
      rw [hDrev, List.append_assoc]
      have hl : DR.reverse.length = L.length := by rw [List.length_reverse, hDR_len]
      rw [← hl]
      refine ⟨?_, ?_, ?_⟩ <;>
      · rw [getElem?_append_right_eq, hD4r_rev]; rfl
    have hfwd_idx := hfwd (DM ++ D4r ++ DR)
    have hDeq : digits 10 (val 10 P) = DL ++ D4 ++ (DM ++ D4r ++ DR) := by
      rw [hD]; simp [List.append_assoc]
    have hp1 : (pairs (digits 10 (val 10 P)))[L.length + 1]? = some (em + rm) := by
      unfold pairs
      exact getElem?_zipWith_add _ _ _ (by rw [hDeq]; exact hfwd_idx.1) hrev_idx.1
    have hp2 : (pairs (digits 10 (val 10 P)))[L.length + 2]? = some (e0 + r0) := by
      unfold pairs
      exact getElem?_zipWith_add _ _ _ (by rw [hDeq]; exact hfwd_idx.2.1) hrev_idx.2.1
    have hp3 : (pairs (digits 10 (val 10 P)))[L.length + 3]? = some (e1 + r1) := by
      unfold pairs
      exact getElem?_zipWith_add _ _ _ (by rw [hDeq]; exact hfwd_idx.2.2) hrev_idx.2.2
    have h9eq : em + rm = 9 := by
      have : some (em + rm) = some 9 := hp1.symm.trans hstay9
      exact Option.some.inj this
    have hb0_eq : b0 = 1 - s := by dsimp only [em, rm] at h9eq; omega
    refine ⟨e0 + r0, e1 + r1, hp2, hp3, ?_⟩
    change wireStep2 (norm 10 P 0).2 s w0 w1 (e0 + r0) (e1 + r1) = true
    rw [hγ_eq, hγ0]
    unfold wireStep2
    rcases (by omega : Din = 0 ∨ Din = 1) with hD0 | hD1
    · apply Bool.or_eq_true_iff.mpr; left
      dsimp only
      have hb1_eq : (w1 + 0) / 10 = b1 := by dsimp only [b1]; rw [hD0]
      have hr1_eq : (w1 + 0) % 10 = r1 := by dsimp only [r1]; rw [hD0]
      rw [hb1_eq, hr1_eq]
      simp only [e0, e1, r0, b0, hb0_eq, beq_self_eq_true, Bool.true_and, if_true]
    · apply Bool.or_eq_true_iff.mpr; right
      dsimp only
      have hb1_eq : (w1 + 1) / 10 = b1 := by dsimp only [b1]; rw [hD1]
      have hr1_eq : (w1 + 1) % 10 = r1 := by dsimp only [r1]; rw [hD1]
      rw [hb1_eq, hr1_eq]
      simp only [e0, e1, r0, b0, hb0_eq, beq_self_eq_true, Bool.true_and, if_true]
  · have hD : digits 10 (val 10 P) = (DL ++ D4 ++ DM ++ D4r ++ DR) ++ [1] := by
      rw [hDig, if_neg (by omega)]
    have hDrev : (digits 10 (val 10 P)).reverse =
        ([1] ++ DR.reverse) ++ D4r.reverse ++ (DM.reverse ++ D4.reverse ++ DL.reverse) := by
      rw [hD]; simp [List.reverse_append, List.append_assoc]
    have hD4r_rev : D4r.reverse = [rm, rm, r0, r1] := by rw [hD4r]; rfl
    have hrev_idx :
        (digits 10 (val 10 P)).reverse[L.length + 1]? = some rm ∧
        (digits 10 (val 10 P)).reverse[L.length + 2]? = some rm ∧
        (digits 10 (val 10 P)).reverse[L.length + 3]? = some r0 := by
      rw [hDrev, List.append_assoc]
      have hl : ([1] ++ DR.reverse).length = L.length + 1 := by
        simp [hDR_len]
      have h1 : (([1] ++ DR.reverse) ++ (D4r.reverse ++ (DM.reverse ++ D4.reverse ++ DL.reverse)))[L.length + 1]? = some rm := by
        have := getElem?_append_right_eq ([1] ++ DR.reverse) (D4r.reverse ++ (DM.reverse ++ D4.reverse ++ DL.reverse)) 0
        rw [hl, Nat.add_zero] at this
        rw [this, hD4r_rev]; rfl
      have h2 : (([1] ++ DR.reverse) ++ (D4r.reverse ++ (DM.reverse ++ D4.reverse ++ DL.reverse)))[L.length + 2]? = some rm := by
        have := getElem?_append_right_eq ([1] ++ DR.reverse) (D4r.reverse ++ (DM.reverse ++ D4.reverse ++ DL.reverse)) 1
        rw [hl] at this
        have hidx : L.length + 2 = L.length + 1 + 1 := by omega
        rw [hidx, this, hD4r_rev]; rfl
      have h3 : (([1] ++ DR.reverse) ++ (D4r.reverse ++ (DM.reverse ++ D4.reverse ++ DL.reverse)))[L.length + 3]? = some r0 := by
        have := getElem?_append_right_eq ([1] ++ DR.reverse) (D4r.reverse ++ (DM.reverse ++ D4.reverse ++ DL.reverse)) 2
        rw [hl] at this
        have hidx : L.length + 3 = L.length + 1 + 2 := by omega
        rw [hidx, this, hD4r_rev]; rfl
      exact ⟨h1, h2, h3⟩
    have hfwd_idx := hfwd (DM ++ D4r ++ DR ++ [1])
    have hDeq : digits 10 (val 10 P) = DL ++ D4 ++ (DM ++ D4r ++ DR ++ [1]) := by
      rw [hD]; simp [List.append_assoc]
    have hp1 : (pairs (digits 10 (val 10 P)))[L.length + 1]? = some (em + rm) := by
      unfold pairs
      exact getElem?_zipWith_add _ _ _ (by rw [hDeq]; exact hfwd_idx.1) hrev_idx.1
    have hp2 : (pairs (digits 10 (val 10 P)))[L.length + 2]? = some (e0 + rm) := by
      unfold pairs
      exact getElem?_zipWith_add _ _ _ (by rw [hDeq]; exact hfwd_idx.2.1) hrev_idx.2.1
    have hp3 : (pairs (digits 10 (val 10 P)))[L.length + 3]? = some (e1 + r0) := by
      unfold pairs
      exact getElem?_zipWith_add _ _ _ (by rw [hDeq]; exact hfwd_idx.2.2) hrev_idx.2.2
    have h9eq : em + rm = 9 := by
      have : some (em + rm) = some 9 := hp1.symm.trans hstay9
      exact Option.some.inj this
    have hb0_eq : b0 = 1 - s := by dsimp only [em, rm] at h9eq; omega
    refine ⟨e0 + rm, e1 + r0, hp2, hp3, ?_⟩
    change wireStep2 (norm 10 P 0).2 s w0 w1 (e0 + rm) (e1 + r0) = true
    rw [hγ_eq, hγ1]
    unfold wireStep2
    rcases (by omega : Din = 0 ∨ Din = 1) with hD0 | hD1
    · apply Bool.or_eq_true_iff.mpr; left
      dsimp only
      have hb1_eq : (w1 + 0) / 10 = b1 := by dsimp only [b1]; rw [hD0]
      rw [hb1_eq]
      simp only [e0, e1, r0, b0, rm, hb0_eq, beq_self_eq_true, Bool.true_and]
      rfl
    · apply Bool.or_eq_true_iff.mpr; right
      dsimp only
      have hb1_eq : (w1 + 1) / 10 = b1 := by dsimp only [b1]; rw [hD1]
      rw [hb1_eq]
      simp only [e0, e1, r0, b0, rm, hb0_eq, beq_self_eq_true, Bool.true_and]
      rfl

/-! ## Part 3: K=1 Trap, Backward Collapse, and K=2 Finite-Time Death for p11 & p12 9-Wires -/

/-- Exact 1-cell projection of `wireStep2`. -/
def wireStep1 (g s w0 w0' : Nat) : Bool :=
  let e0 := (w0 + s) % 10
  let checkB1 (b1 : Nat) : Bool :=
    let r0 := (w0 + b1) % 10
    let b0 := (w0 + b1) / 10
    let rb1 := (9 + b0) % 10
    (b0 == 1 - s) &&
    if g == 0 then (w0' == e0 + r0) else (w0' == e0 + rb1)
  checkB1 0 || checkB1 1

theorem wireStep2_to_1 (g s w0 w1 w0' w1' : Nat) (hw1 : w1 ≤ 18)
    (h : wireStep2 g s w0 w1 w0' w1' = true) : wireStep1 g s w0 w0' = true := by
  unfold wireStep2 at h
  unfold wireStep1
  rcases Bool.or_eq_true_iff.mp h with h0 | h1
  · dsimp only at h0
    have hb : (w1 + 0) / 10 = 0 ∨ (w1 + 0) / 10 = 1 := by omega
    rcases hb with hb | hb
    · rw [hb] at h0
      apply Bool.or_eq_true_iff.mpr; left
      dsimp only
      simp only [Bool.and_eq_true] at h0 ⊢
      refine ⟨h0.1, ?_⟩
      split at h0
      · simp only [Bool.and_eq_true] at h0; simp_all
      · simp only [Bool.and_eq_true] at h0; simp_all
    · rw [hb] at h0
      apply Bool.or_eq_true_iff.mpr; right
      dsimp only
      simp only [Bool.and_eq_true] at h0 ⊢
      refine ⟨h0.1, ?_⟩
      split at h0
      · simp only [Bool.and_eq_true] at h0; simp_all
      · simp only [Bool.and_eq_true] at h0; simp_all
  · dsimp only at h1
    have hb : (w1 + 1) / 10 = 0 ∨ (w1 + 1) / 10 = 1 := by omega
    rcases hb with hb | hb
    · rw [hb] at h1
      apply Bool.or_eq_true_iff.mpr; left
      dsimp only
      simp only [Bool.and_eq_true] at h1 ⊢
      refine ⟨h1.1, ?_⟩
      split at h1
      · simp only [Bool.and_eq_true] at h1; simp_all
      · simp only [Bool.and_eq_true] at h1; simp_all
    · rw [hb] at h1
      apply Bool.or_eq_true_iff.mpr; right
      dsimp only
      simp only [Bool.and_eq_true] at h1 ⊢
      refine ⟨h1.1, ?_⟩
      split at h1
      · simp only [Bool.and_eq_true] at h1; simp_all
      · simp only [Bool.and_eq_true] at h1; simp_all

/-- Once the boundary cell `w0` hits `9`, it stays `9` forever on any stationary 9-wire! -/
theorem wireStep1_nine_trap (g s w0' : Nat) (hg : g ≤ 1) (hs : s ≤ 1)
    (h : wireStep1 g s 9 w0' = true) : w0' = 9 := by
  unfold wireStep1 at h
  rcases (by omega : g = 0 ∨ g = 1) with rfl | rfl <;>
  rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;>
  · simp at h; exact h

/-- `p11` 9-wire clock (`d = 11`) and forward carry stream. -/
def clkP11 : List Nat := [0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 1]
def sP11   : List Nat := [0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 1]
def cycP11 : List Nat := [15, 10, 0, 2, 5, 15, 5, 15, 11, 2, 5]

/-- `p12` 9-wire clock (`d = 12`, scc1) and forward carry stream. -/
def clkP12 : List Nat := [1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0]
def sP12   : List Nat := [1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0]
def cycP12 : List Nat := [6, 16, 13, 6, 14, 4, 10, 1, 3, 13, 6, 13]

/-- Exact rooted `p11` (nB=29) and `p12` (nB=53) row-0 heads from `tails_no_centre/lat/`. -/
def headP11 : List Nat := [1,3,7,7,5,5,7,9,12,11,3,2,6,3,15,7,2,7,11,12,11,5,4,6,14,9,9,4,4]
def headP12 : List Nat := [10,4,6,6,7,12,9,16,16,13,0,2,10,17,7,0,18,6,5,18,4,18,14,9,14,16,9,5,10,6,5,7,1,12,10,17,8,0,2,8,16,6,6,15,5,7,9,14,0,13,12,9,9]

/-- Verify inside Lean's kernel that the rooted `p11` and `p12` heads emit `sP11` and `sP12`
    while evolving under exact wire-coupled reverse-and-add (`b = 1 - s`). -/
def stepWireHead (B : List Nat) : List Nat × Nat :=
  let (DL, s) := norm 10 B 0
  let b := 1 - s
  let (DR, γ) := norm 10 B.reverse b
  let revPart := if γ == 0 then DR.reverse else 1 :: DR.reverse.take (B.length - 1)
  (List.zipWith (· + ·) DL revPart, s)

def checkHeadStream : List Nat → List Nat → List Nat → List Nat → Bool
  | B0, Bcur, [], [] => Bcur == B0
  | B0, Bcur, g :: gs, s :: ss =>
      let (Bnxt, sOut) := stepWireHead Bcur
      let γ := (norm 10 Bcur.reverse (1 - sOut)).2
      (sOut == s) && (γ == g) && checkHeadStream B0 Bnxt gs ss
  | _, _, _, _ => false

theorem headP11_stream_ok : checkHeadStream headP11 headP11 clkP11 sP11 = true := by decide +kernel
theorem headP12_stream_ok : checkHeadStream headP12 headP12 clkP12 sP12 = true := by decide +kernel

/-- Single-pass K=1 rank witness checker:
    for every `t < d` and `w0 < 19` with `w0 ≠ 9` and `w0 ≠ cyc[t]`:
    (1) `r1(t, w0) < k1`, and
    (2) every `wireStep1` successor `w0' ≠ 9` has `r1((t+1)%d, w0') < r1(t, w0)`! -/
def getR (tab : List (List Nat)) (t v : Nat) : Nat := (tab.getD t []).getD v 0

def checkRank1 (clk s cyc : List Nat) (r1 : List (List Nat)) (d k1 : Nat) : Bool :=
  (List.range d).all fun t =>
    let g := clk.getD t 0
    let sv := s.getD t 0
    let tn := (t + 1) % d
    (getR r1 t (cyc.getD t 99) == k1) &&
    (List.range 19).all fun w0 =>
      if w0 == 9 || w0 == cyc.getD t 99 then true
      else
        let rk := getR r1 t w0
        let e0 := (w0 + sv) % 10
        let chkB (b1 : Nat) : Bool :=
          let r0 := (w0 + b1) % 10
          let b0 := (w0 + b1) / 10
          let rb1 := (9 + b0) % 10
          let w0' := if g == 0 then e0 + r0 else e0 + rb1
          if b0 != 1 - sv || w0' == 9 then true
          else getR r1 tn w0' < rk
        (rk < k1) && chkB 0 && chkB 1

/-- Single-pass restricted K=2 rank witness checker (checks `Din ∈ {0, 1}` directly!):
    for every `t < d` and `w1 < 19`:
    (1) `r2(t, w1) < k2`, and
    (2) every `wireStep2` successor `(cyc[tn], w1')` from `(cyc[t], w1)` has `r2(tn, w1') < r2(t, w1)`! -/
def checkRank2 (clk s cyc : List Nat) (r2 : List (List Nat)) (d k2 : Nat) : Bool :=
  (List.range d).all fun t =>
    let g := clk.getD t 0
    let sv := s.getD t 0
    let w0 := cyc.getD t 99
    let tn := (t + 1) % d
    let w0' := cyc.getD tn 99
    let e0 := (w0 + sv) % 10
    let a1 := (w0 + sv) / 10
    (List.range 19).all fun w1 =>
      let rk := getR r2 t w1
      let e1 := (w1 + a1) % 10
      let chkD (Din : Nat) : Bool :=
        let r1 := (w1 + Din) % 10
        let b1 := (w1 + Din) / 10
        let r0 := (w0 + b1) % 10
        let b0 := (w0 + b1) / 10
        let rb1 := (9 + b0) % 10
        let nw0 := if g == 0 then e0 + r0 else e0 + rb1
        let nw1 := if g == 0 then e1 + r1 else e1 + r0
        if b0 != 1 - sv || nw0 != w0' then true
        else getR r2 tn nw1 < rk
      (rk < k2) && chkD 0 && chkD 1

def rank1P11 : List (List Nat) :=
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 9, 3, 3, 2],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 3, 2, 2, 2, 1, 1, 1, 1],
   [9, 8, 2, 2, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [5, 5, 9, 7, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [4, 4, 4, 4, 4, 9, 6, 6, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 3, 3, 3, 9, 5, 5, 4],
   [2, 2, 2, 2, 2, 9, 4, 4, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 9, 3, 3, 2],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 9, 2, 2, 2, 1, 1, 1, 1],
   [3, 3, 9, 5, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [2, 2, 2, 2, 2, 9, 4, 4, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

def rank2P11 : List (List Nat) :=
  [[2, 18, 18, 3, 7, 1, 1, 1, 1, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [1, 1, 1, 1, 17, 17, 17, 2, 2, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 16, 16, 16, 16, 9, 1, 1, 1, 1],
   [4, 15, 15, 8, 4, 15, 15, 6, 8, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [3, 3, 14, 14, 14, 5, 5, 7, 3, 3, 3, 14, 14, 14, 5, 5, 7, 3, 3],
   [6, 4, 4, 6, 2, 2, 2, 13, 13, 13, 4, 4, 6, 2, 2, 2, 13, 13, 6],
   [1, 1, 1, 1, 12, 12, 5, 3, 3, 5, 1, 1, 1, 12, 12, 5, 3, 3, 5],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 11, 4, 2, 2, 4, 1, 1, 1, 1],
   [10, 3, 10, 3, 3, 1, 1, 1, 1, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [3, 3, 9, 2, 2, 3, 9, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [2, 2, 2, 2, 8, 1, 1, 1, 1, 1, 2, 2, 2, 8, 1, 1, 1, 1, 1]]

def rank1P12 : List (List Nat) :=
  [[2, 2, 2, 2, 2, 4, 10, 7, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 3, 10, 6, 2],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 4, 10, 5, 1, 1, 1, 1],
   [1, 1, 1, 1, 3, 3, 10, 7, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 10, 6, 4, 3, 3],
   [1, 1, 1, 1, 10, 5, 3, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 4, 2, 2, 2, 1, 1, 1, 1],
   [9, 10, 3, 3, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [3, 3, 8, 10, 4, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 7, 10, 3, 1, 1, 1, 1],
   [1, 1, 1, 1, 4, 6, 10, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 5, 10, 4, 1, 1, 1, 1]]

def rank2P12 : List (List Nat) :=
  [[1, 1, 1, 3, 3, 5, 11, 11, 5, 2, 1, 1, 3, 3, 5, 11, 11, 5, 2],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 4, 10, 10, 4, 1, 1, 1, 1],
   [1, 1, 1, 1, 3, 9, 4, 9, 4, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 8, 3, 3, 2, 8, 3, 3],
   [1, 1, 1, 1, 7, 2, 2, 2, 2, 1, 1, 1, 1, 7, 2, 2, 2, 2, 7],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 1, 1, 1, 1, 6, 6, 6, 4, 2],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 4, 5, 5, 5, 3, 1, 1, 1, 1],
   [4, 3, 3, 4, 2, 4, 3, 4, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [3, 3, 2, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 2, 3, 1, 1, 1],
   [14, 14, 2, 2, 2, 1, 1, 1, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [5, 13, 5, 13, 7, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [2, 4, 12, 12, 3, 4, 6, 12, 6, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

theorem p11_rank1_ok : checkRank1 clkP11 sP11 cycP11 rank1P11 11 9 = true := by decide +kernel
theorem p11_rank2_ok : checkRank2 clkP11 sP11 cycP11 rank2P11 11 19 = true := by decide +kernel

theorem p12_rank1_ok : checkRank1 clkP12 sP12 cycP12 rank1P12 12 10 = true := by decide +kernel
theorem p12_rank2_ok : checkRank2 clkP12 sP12 cycP12 rank2P12 12 15 = true := by decide +kernel

/-! ## Part 4: Soundness of Rank Witnesses -> Universal No-Go Theorems -/

theorem rank1_cyc_eq (clk s cyc : List Nat) (r1 : List (List Nat)) (d k1 : Nat)
    (hck : checkRank1 clk s cyc r1 d k1 = true) (t : Nat) (ht : t < d) :
    getR r1 t (cyc.getD t 99) = k1 := by
  unfold checkRank1 at hck
  rw [List.all_eq_true] at hck
  have h1 := hck t (List.mem_range.mpr ht)
  dsimp only at h1
  simp only [Bool.and_eq_true, beq_iff_eq] at h1
  exact h1.1

theorem mod_succ_eq (t d : Nat) : (t + 1) % d = (t % d + 1) % d := by
  have h1 := Nat.add_mod t 1 d
  have h2 := Nat.add_mod (t % d) 1 d
  rw [Nat.mod_mod] at h2
  exact h1.trans h2.symm

theorem rank1_lt (clk s cyc : List Nat) (r1 : List (List Nat)) (d k1 : Nat)
    (hck : checkRank1 clk s cyc r1 d k1 = true)
    (t w0 : Nat) (ht : t < d) (hw0 : w0 < 19) (hne9 : w0 ≠ 9) (hneC : w0 ≠ cyc.getD t 99) :
    getR r1 t w0 < k1 := by
  unfold checkRank1 at hck
  rw [List.all_eq_true] at hck
  have h1 := hck t (List.mem_range.mpr ht)
  dsimp only at h1
  simp only [Bool.and_eq_true] at h1
  have h1' := h1.2
  rw [List.all_eq_true] at h1'
  have h2 := h1' w0 (List.mem_range.mpr hw0)
  have hif : (w0 == 9 || w0 == cyc.getD t 99) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    exact ⟨hne9, hneC⟩
  rw [hif] at h2
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h2
  exact h2.1.1

theorem rank1_step (clk s cyc : List Nat) (r1 : List (List Nat)) (d k1 : Nat)
    (hck : checkRank1 clk s cyc r1 d k1 = true)
    (t w0 w0' : Nat) (ht : t < d) (hw0 : w0 < 19) (_hw0' : w0' < 19)
    (hne9 : w0 ≠ 9) (hneC : w0 ≠ cyc.getD t 99) (hne9' : w0' ≠ 9)
    (hstep : wireStep1 (clk.getD t 0) (s.getD t 0) w0 w0' = true) :
    getR r1 t w0 < k1 ∧ getR r1 ((t + 1) % d) w0' < getR r1 t w0 := by
  unfold checkRank1 at hck
  rw [List.all_eq_true] at hck
  have h1 := hck t (List.mem_range.mpr ht)
  dsimp only at h1
  simp only [Bool.and_eq_true] at h1
  have h1' := h1.2
  rw [List.all_eq_true] at h1'
  have h2 := h1' w0 (List.mem_range.mpr hw0)
  have hif : (w0 == 9 || w0 == cyc.getD t 99) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    exact ⟨hne9, hneC⟩
  rw [hif] at h2
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h2
  refine ⟨h2.1.1, ?_⟩
  unfold wireStep1 at hstep
  rcases Bool.or_eq_true_iff.mp hstep with hb0 | hb1
  · have hchk := h2.1.2
    dsimp only at hb0 hchk
    simp only [Bool.and_eq_true, beq_iff_eq] at hb0
    have hw0'_eq : w0' = if (clk.getD t 0 == 0) = true then (w0 + s.getD t 0) % 10 + (w0 + 0) % 10
                         else (w0 + s.getD t 0) % 10 + (9 + (w0 + 0) / 10) % 10 := by
      split at hb0 <;> simp_all
    rw [hw0'_eq] at hne9' ⊢
    have hcond : (((w0 + 0) / 10 != 1 - s.getD t 0) ||
      ((if (clk.getD t 0 == 0) = true then (w0 + s.getD t 0) % 10 + (w0 + 0) % 10
        else (w0 + s.getD t 0) % 10 + (9 + (w0 + 0) / 10) % 10) == 9)) = false := by
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, beq_eq_false_iff_ne]
      exact ⟨hb0.1, hne9'⟩
    rw [hcond] at hchk
    simpa using hchk
  · have hchk := h2.2
    dsimp only at hb1 hchk
    simp only [Bool.and_eq_true, beq_iff_eq] at hb1
    have hw0'_eq : w0' = if (clk.getD t 0 == 0) = true then (w0 + s.getD t 0) % 10 + (w0 + 1) % 10
                         else (w0 + s.getD t 0) % 10 + (9 + (w0 + 1) / 10) % 10 := by
      split at hb1 <;> simp_all
    rw [hw0'_eq] at hne9' ⊢
    have hcond : (((w0 + 1) / 10 != 1 - s.getD t 0) ||
      ((if (clk.getD t 0 == 0) = true then (w0 + s.getD t 0) % 10 + (w0 + 1) % 10
        else (w0 + s.getD t 0) % 10 + (9 + (w0 + 1) / 10) % 10) == 9)) = false := by
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, beq_eq_false_iff_ne]
      exact ⟨hb1.1, hne9'⟩
    rw [hcond] at hchk
    simpa using hchk

/-- If a `wireStep1` trajectory stays in `w0 ≠ 9` and starts OFF `cyc[t0]`, it cannot survive
    more than `getR r1 (t0 % d) (w0 0)` steps! -/
theorem rank1_descent (clk s cyc : List Nat) (r1 : List (List Nat)) (d k1 : Nat)
    (hd : 0 < d) (hck : checkRank1 clk s cyc r1 d k1 = true) :
    ∀ (m : Nat) (t0 : Nat) (w0 : Nat → Nat),
      getR r1 (t0 % d) (w0 0) ≤ m →
      w0 0 ≠ cyc.getD (t0 % d) 99 →
      (∀ i ≤ m + 1, w0 i < 19 ∧ w0 i ≠ 9) →
      (∀ i ≤ m, wireStep1 (clk.getD ((t0 + i) % d) 0) (s.getD ((t0 + i) % d) 0) (w0 i) (w0 (i + 1)) = true) →
      False
  | m, t0, w0, hrk, hneC, hbound, hstep => by
      have h0 := hbound 0 (Nat.zero_le _)
      have h1 := hbound 1 (by omega)
      have hs0 := hstep 0 (Nat.zero_le _)
      rw [Nat.add_zero] at hs0
      have hdec := rank1_step clk s cyc r1 d k1 hck (t0 % d) (w0 0) (w0 1)
        (Nat.mod_lt t0 hd) h0.1 h1.1 h0.2 hneC h1.2 hs0
      cases m with
      | zero => omega
      | succ m' =>
          have hnxt_mod : (t0 + 1) % d = (t0 % d + 1) % d := mod_succ_eq t0 d
          have hcyc_rk : getR r1 ((t0 + 1) % d) (cyc.getD ((t0 + 1) % d) 99) = k1 :=
            rank1_cyc_eq clk s cyc r1 d k1 hck _ (Nat.mod_lt _ hd)
          have hdec' : getR r1 ((t0 + 1) % d) (w0 1) < getR r1 (t0 % d) (w0 0) := by
            rw [hnxt_mod]; exact hdec.2
          have hneC1 : w0 1 ≠ cyc.getD ((t0 + 1) % d) 99 := by
            intro heq
            rw [heq, hcyc_rk] at hdec'
            omega
          exact rank1_descent clk s cyc r1 d k1 hd hck m' (t0 + 1) (fun i => w0 (i + 1))
            (by dsimp only; simp only [Nat.zero_add]; omega) hneC1
            (fun i hi => hbound (i + 1) (by omega))
            (fun i hi => by
              have := hstep (i + 1) (by omega)
              have e1 : t0 + (i + 1) = t0 + 1 + i := by omega
              rwa [e1] at this)

theorem rank2_lt (clk s cyc : List Nat) (r2 : List (List Nat)) (d k2 : Nat)
    (hck : checkRank2 clk s cyc r2 d k2 = true) (t w1 : Nat) (ht : t < d) (hw1 : w1 < 19) :
    getR r2 t w1 < k2 := by
  unfold checkRank2 at hck
  rw [List.all_eq_true] at hck
  have h1 := hck t (List.mem_range.mpr ht)
  dsimp only at h1
  rw [List.all_eq_true] at h1
  have h2 := h1 w1 (List.mem_range.mpr hw1)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
  exact h2.1.1

theorem rank2_step (clk s cyc : List Nat) (r2 : List (List Nat)) (d k2 : Nat)
    (hck : checkRank2 clk s cyc r2 d k2 = true)
    (t w1 w1' : Nat) (ht : t < d) (hw1 : w1 < 19) (_hw1' : w1' < 19)
    (hstep : wireStep2 (clk.getD t 0) (s.getD t 0) (cyc.getD t 99) w1 (cyc.getD ((t + 1) % d) 99) w1' = true) :
    getR r2 t w1 < k2 ∧ getR r2 ((t + 1) % d) w1' < getR r2 t w1 := by
  unfold checkRank2 at hck
  rw [List.all_eq_true] at hck
  have h1 := hck t (List.mem_range.mpr ht)
  dsimp only at h1
  rw [List.all_eq_true] at h1
  have h2 := h1 w1 (List.mem_range.mpr hw1)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
  refine ⟨h2.1.1, ?_⟩
  unfold wireStep2 at hstep
  rcases Bool.or_eq_true_iff.mp hstep with hd0 | hd1
  · have hchk := h2.1.2
    dsimp only at hd0 hchk
    simp only [Bool.and_eq_true] at hd0
    have hsplit : (cyc.getD ((t + 1) % d) 99) =
        (if (clk.getD t 0 == 0) = true then (cyc.getD t 99 + s.getD t 0) % 10 + (cyc.getD t 99 + (w1 + 0) / 10) % 10
         else (cyc.getD t 99 + s.getD t 0) % 10 + (9 + (cyc.getD t 99 + (w1 + 0) / 10) / 10) % 10) ∧
        w1' =
        (if (clk.getD t 0 == 0) = true then (w1 + (cyc.getD t 99 + s.getD t 0) / 10) % 10 + (w1 + 0) % 10
         else (w1 + (cyc.getD t 99 + s.getD t 0) / 10) % 10 + (cyc.getD t 99 + (w1 + 0) / 10) % 10) := by
      split at hd0 <;> simp_all
    rw [hsplit.2]
    have hb0 : (cyc.getD t 99 + (w1 + 0) / 10) / 10 = 1 - s.getD t 0 := by simpa using hd0.1
    have hcond : (((cyc.getD t 99 + (w1 + 0) / 10) / 10 != 1 - s.getD t 0) ||
      ((if (clk.getD t 0 == 0) = true then (cyc.getD t 99 + s.getD t 0) % 10 + (cyc.getD t 99 + (w1 + 0) / 10) % 10
        else (cyc.getD t 99 + s.getD t 0) % 10 + (9 + (cyc.getD t 99 + (w1 + 0) / 10) / 10) % 10) != cyc.getD ((t + 1) % d) 99)) = false := by
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq]
      exact ⟨hb0, hsplit.1.symm⟩
    rw [hcond] at hchk
    simpa using hchk
  · have hchk := h2.2
    dsimp only at hd1 hchk
    simp only [Bool.and_eq_true] at hd1
    have hsplit : (cyc.getD ((t + 1) % d) 99) =
        (if (clk.getD t 0 == 0) = true then (cyc.getD t 99 + s.getD t 0) % 10 + (cyc.getD t 99 + (w1 + 1) / 10) % 10
         else (cyc.getD t 99 + s.getD t 0) % 10 + (9 + (cyc.getD t 99 + (w1 + 1) / 10) / 10) % 10) ∧
        w1' =
        (if (clk.getD t 0 == 0) = true then (w1 + (cyc.getD t 99 + s.getD t 0) / 10) % 10 + (w1 + 1) % 10
         else (w1 + (cyc.getD t 99 + s.getD t 0) / 10) % 10 + (cyc.getD t 99 + (w1 + 1) / 10) % 10) := by
      split at hd1 <;> simp_all
    rw [hsplit.2]
    have hb0 : (cyc.getD t 99 + (w1 + 1) / 10) / 10 = 1 - s.getD t 0 := by simpa using hd1.1
    have hcond : (((cyc.getD t 99 + (w1 + 1) / 10) / 10 != 1 - s.getD t 0) ||
      ((if (clk.getD t 0 == 0) = true then (cyc.getD t 99 + s.getD t 0) % 10 + (cyc.getD t 99 + (w1 + 1) / 10) % 10
        else (cyc.getD t 99 + s.getD t 0) % 10 + (9 + (cyc.getD t 99 + (w1 + 1) / 10) / 10) % 10) != cyc.getD ((t + 1) % d) 99)) = false := by
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq]
      exact ⟨hb0, hsplit.1.symm⟩
    rw [hcond] at hchk
    simpa using hchk

theorem rank2_descent (clk s cyc : List Nat) (r2 : List (List Nat)) (d k2 : Nat)
    (hd : 0 < d) (hck : checkRank2 clk s cyc r2 d k2 = true) :
    ∀ (m : Nat) (t0 : Nat) (w1 : Nat → Nat),
      getR r2 (t0 % d) (w1 0) ≤ m →
      (∀ i ≤ m + 1, w1 i < 19) →
      (∀ i ≤ m, wireStep2 (clk.getD ((t0 + i) % d) 0) (s.getD ((t0 + i) % d) 0)
                  (cyc.getD ((t0 + i) % d) 99) (w1 i)
                  (cyc.getD ((t0 + i + 1) % d) 99) (w1 (i + 1)) = true) →
      False
  | m, t0, w1, hrk, hbound, hstep => by
      have h0 := hbound 0 (Nat.zero_le _)
      have h1 := hbound 1 (by omega)
      have hs0 := hstep 0 (Nat.zero_le _)
      have hnxt_mod : (t0 + 1) % d = (t0 % d + 1) % d := mod_succ_eq t0 d
      rw [Nat.add_zero, hnxt_mod] at hs0
      have hdec := rank2_step clk s cyc r2 d k2 hck (t0 % d) (w1 0) (w1 1)
        (Nat.mod_lt t0 hd) h0 h1 hs0
      cases m with
      | zero => omega
      | succ m' =>
          have hdec' : getR r2 ((t0 + 1) % d) (w1 1) < getR r2 (t0 % d) (w1 0) := by
            rw [hnxt_mod]; exact hdec.2
          exact rank2_descent clk s cyc r2 d k2 hd hck m' (t0 + 1) (fun i => w1 (i + 1))
            (by dsimp only; simp only [Nat.zero_add]; omega)
            (fun i hi => hbound (i + 1) (by omega))
            (fun i hi => by
              have hsi := hstep (i + 1) (by omega)
              have e1 : t0 + (i + 1) = t0 + 1 + i := by omega
              rw [e1] at hsi
              exact hsi)

/-- Generic finite-time stationary wire impossibility from `checkRank1` and `checkRank2`. -/
theorem wire_stat_nogo_of_ranks (clk s cyc : List Nat) (r1 r2 : List (List Nat))
    (d k1 k2 : Nat) (hd : 0 < d) (hk1 : 0 < k1) (hk2 : 0 < k2)
    (hck1 : checkRank1 clk s cyc r1 d k1 = true)
    (hck2 : checkRank2 clk s cyc r2 d k2 = true)
    (t0 : Nat) (w0 w1 : Nat → Nat)
    (hbound : ∀ i ≤ k1 + k2, w0 i < 19 ∧ w1 i < 19 ∧ w0 i ≠ 9)
    (hstep : ∀ i < k1 + k2,
      wireStep2 (clk.getD ((t0 + i) % d) 0) (s.getD ((t0 + i) % d) 0)
        (w0 i) (w1 i) (w0 (i + 1)) (w1 (i + 1)) = true) :
    False := by
  have hcyc : ∀ j ≤ k2, w0 j = cyc.getD ((t0 + j) % d) 99 := by
    intro j hj
    exact Classical.byContradiction fun hneC =>
      have hlt := rank1_lt clk s cyc r1 d k1 hck1 ((t0 + j) % d) (w0 j)
        (Nat.mod_lt _ hd) (hbound j (by omega)).1 (hbound j (by omega)).2.2 hneC
      rank1_descent clk s cyc r1 d k1 hd hck1 (k1 - 1) (t0 + j) (fun i => w0 (j + i))
        (by dsimp only; simp only [Nat.add_zero]; omega) hneC
        (fun i hi => by have := hbound (j + i) (by omega); exact ⟨this.1, this.2.2⟩)
        (fun i hi => by
          have hb := hbound (j + i) (by omega)
          have hs := hstep (j + i) (by omega)
          have he : t0 + (j + i) = t0 + j + i := by omega
          rw [he] at hs
          exact wireStep2_to_1 _ _ _ _ _ _ (by omega) hs)
  have hlt2 := rank2_lt clk s cyc r2 d k2 hck2 (t0 % d) (w1 0)
    (Nat.mod_lt t0 hd) (hbound 0 (Nat.zero_le _)).2.1
  exact rank2_descent clk s cyc r2 d k2 hd hck2 (k2 - 1) t0 w1 (by omega)
    (fun i hi => (hbound i (by omega)).2.1)
    (fun i hi => by
      have hs := hstep i (by omega)
      rw [hcyc i (by omega), hcyc (i + 1) (by omega)] at hs
      have he : t0 + (i + 1) = t0 + i + 1 := by omega
      rwa [he] at hs)

/-- **LEAN-VERIFIED (`p11` 9-wire stationary finite-time death, 28 steps)**:
    No sequence of 28 consecutive `wireStep2` transitions on the decimal `p11` 9-wire
    (`00001110001`, forward carry `00111010011`) can keep `w0 ≠ 9` — whether periodic,
    quasi-periodic, or arbitrary! -/
theorem p11_wire_stat_28step_nogo (t0 : Nat) (w0 w1 : Nat → Nat)
    (hbound : ∀ i ≤ 28, w0 i < 19 ∧ w1 i < 19 ∧ w0 i ≠ 9)
    (hstep : ∀ i < 28,
      wireStep2 (clkP11.getD ((t0 + i) % 11) 0) (sP11.getD ((t0 + i) % 11) 0)
        (w0 i) (w1 i) (w0 (i + 1)) (w1 (i + 1)) = true) :
    False :=
  wire_stat_nogo_of_ranks clkP11 sP11 cycP11 rank1P11 rank2P11 11 9 19
    (by omega) (by omega) (by omega) p11_rank1_ok p11_rank2_ok t0 w0 w1 hbound hstep

/-- **LEAN-VERIFIED (`p12` 9-wire stationary finite-time death, 25 steps)**:
    No sequence of 25 consecutive `wireStep2` transitions on the decimal `p12` 9-wire
    (`(1000)^3`, forward carry `100101011010`, covering all 3 time rotations via `t0`)
    can keep `w0 ≠ 9` — whether periodic, quasi-periodic, or arbitrary! -/
theorem p12_wire_stat_25step_nogo (t0 : Nat) (w0 w1 : Nat → Nat)
    (hbound : ∀ i ≤ 25, w0 i < 19 ∧ w1 i < 19 ∧ w0 i ≠ 9)
    (hstep : ∀ i < 25,
      wireStep2 (clkP12.getD ((t0 + i) % 12) 0) (sP12.getD ((t0 + i) % 12) 0)
        (w0 i) (w1 i) (w0 (i + 1)) (w1 (i + 1)) = true) :
    False :=
  wire_stat_nogo_of_ranks clkP12 sP12 cycP12 rank1P12 rank2P12 12 10 15
    (by omega) (by omega) (by omega) p12_rank1_ok p12_rank2_ok t0 w0 w1 hbound hstep

/-- All-time periodic stationary wire impossibility: if `w0` is periodic (any period `N > 0`),
    obeys `wireStep2` at every step, and is off-wire (`w0(t*) ≠ 9`) at some step `t*`, then
    by the `w0 = 9` trap it is off-wire at ALL steps, contradicting finite-time death! -/
theorem wire_stat_periodic_nogo (clk s cyc : List Nat) (r1 r2 : List (List Nat))
    (d k1 k2 : Nat) (hd : 0 < d) (hk1 : 0 < k1) (hk2 : 0 < k2)
    (hclk_le : ∀ i < d, clk.getD i 0 ≤ 1)
    (hs_le : ∀ i < d, s.getD i 0 ≤ 1)
    (hck1 : checkRank1 clk s cyc r1 d k1 = true)
    (hck2 : checkRank2 clk s cyc r2 d k2 = true)
    (N : Nat) (hN : 0 < N) (t0 : Nat) (w0 w1 : Nat → Nat)
    (hper : ∀ i, w0 (i + N) = w0 i)
    (hbound : ∀ i, w0 i < 19 ∧ w1 i < 19)
    (hstep : ∀ i,
      wireStep2 (clk.getD ((t0 + i) % d) 0) (s.getD ((t0 + i) % d) 0)
        (w0 i) (w1 i) (w0 (i + 1)) (w1 (i + 1)) = true)
    (hacc : ∃ tstar, w0 tstar ≠ 9) :
    False := by
  have htrap : ∀ i k, w0 i = 9 → w0 (i + k) = 9 := by
    intro i k
    induction k with
    | zero => intro h; simpa using h
    | succ k ih =>
        intro h
        have hk := ih h
        have hs1 := wireStep2_to_1 _ _ _ _ _ _ (by have := (hbound (i + k)).2; omega) (hstep (i + k))
        rw [hk] at hs1
        have hidx : (t0 + (i + k)) % d < d := Nat.mod_lt _ hd
        exact wireStep1_nine_trap _ _ _ (hclk_le _ hidx) (hs_le _ hidx) hs1
  have hall_ne9 : ∀ i, w0 i ≠ 9 := by
    intro i h9
    rcases hacc with ⟨tstar, hne⟩
    let q := i + 1
    have hle : i ≤ tstar + q * N := by
      have : q * 1 ≤ q * N := Nat.mul_le_mul_left q hN
      omega
    have heq9 : w0 (tstar + q * N) = 9 := by
      have hk := htrap i (tstar + q * N - i) h9
      have : i + (tstar + q * N - i) = tstar + q * N := by omega
      rwa [this] at hk
    have hper_mul : ∀ m, w0 (tstar + m * N) = w0 tstar := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
          have : tstar + (m + 1) * N = (tstar + m * N) + N := by
            rw [Nat.add_mul, Nat.one_mul]; omega
          rw [this, hper, ih]
    rw [hper_mul q] at heq9
    exact hne heq9
  exact wire_stat_nogo_of_ranks clk s cyc r1 r2 d k1 k2 hd hk1 hk2 hck1 hck2 t0 w0 w1
    (fun i _ => ⟨(hbound i).1, (hbound i).2, hall_ne9 i⟩)
    (fun i _ => hstep i)

theorem p11_wire_stat_no_periodic (N : Nat) (hN : 0 < N) (t0 : Nat) (w0 w1 : Nat → Nat)
    (hper : ∀ i, w0 (i + N) = w0 i)
    (hbound : ∀ i, w0 i < 19 ∧ w1 i < 19)
    (hstep : ∀ i,
      wireStep2 (clkP11.getD ((t0 + i) % 11) 0) (sP11.getD ((t0 + i) % 11) 0)
        (w0 i) (w1 i) (w0 (i + 1)) (w1 (i + 1)) = true)
    (hacc : ∃ tstar, w0 tstar ≠ 9) :
    False :=
  wire_stat_periodic_nogo clkP11 sP11 cycP11 rank1P11 rank2P11 11 9 19
    (by omega) (by omega) (by omega) (by decide) (by decide) p11_rank1_ok p11_rank2_ok
    N hN t0 w0 w1 hper hbound hstep hacc

theorem p12_wire_stat_no_periodic (N : Nat) (hN : 0 < N) (t0 : Nat) (w0 w1 : Nat → Nat)
    (hper : ∀ i, w0 (i + N) = w0 i)
    (hbound : ∀ i, w0 i < 19 ∧ w1 i < 19)
    (hstep : ∀ i,
      wireStep2 (clkP12.getD ((t0 + i) % 12) 0) (sP12.getD ((t0 + i) % 12) 0)
        (w0 i) (w1 i) (w0 (i + 1)) (w1 (i + 1)) = true)
    (hacc : ∃ tstar, w0 tstar ≠ 9) :
    False :=
  wire_stat_periodic_nogo clkP12 sP12 cycP12 rank1P12 rank2P12 12 10 15
    (by omega) (by omega) (by omega) (by decide) (by decide) p12_rank1_ok p12_rank2_ok
    N hN t0 w0 w1 hper hbound hstep hacc

end NestedBand.WireNoGo
