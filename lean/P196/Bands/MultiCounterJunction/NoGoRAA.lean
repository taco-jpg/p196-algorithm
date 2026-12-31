import P196.Bands.MultiCounterJunction.NoGo
import P196.Bands.Lattice.Digits

/-!
# Direct Bridge from Ordinary Base-`b` Reverse-and-Add Orbits to `UnifiedOrbitTrace`

This module constructs `UnifiedOrbitTrace bd` directly from any ordinary base-`b` natural-number
reverse-and-add orbit `Agent120.Neutral.orbit bd.b N0 t` (`N0 > 0`) that eventually hosts a left
band `bd` (either an absorbing periodic band or a neutral `(b-1)`-wire) on the periodic overflow
clock `bd.g`.

Main end-to-end endpoints on `Nat`:
  * `no_raa_orbit_of_iterCert`: a kernel-checked total `IterNoGoCert` proves `¬ HasLeftBandOrbit c.bd N0`
    for EVERY `N0 : Nat` (arbitrary period or aperiodic, arbitrary width, arbitrary quotient, arbitrary centre).
  * `no_growing_raa_orbit_of_iterCert`: a kernel-checked growth `IterNoGoCert` proves NO `N0 : Nat`
    has a `HasLeftBandOrbit c.bd N0` orbit with unbounded band growth `liminf x(t) = ∞`.
-/

namespace MultiCounterJunction.NoGo

open Agent120.Neutral LatticeBand MultiCounterJunction

/-! ## Elementary digit, pair-word, and one-step RAA lemmas -/

theorem getD_eq_getElem (l : List Nat) (i : Nat) (hi : i < l.length) :
    l.getD i 0 = l[i]'hi := by
  simp [List.getD, List.getElem?_eq_getElem hi]

theorem digitsAux_digit_lt (b : Nat) (hb : 2 ≤ b) :
    ∀ (fuel N : Nat), ∀ d ∈ digitsAux b fuel N, d < b
  | 0, _, _, h => by simp [digitsAux] at h
  | fuel + 1, N, d, h => by
      unfold digitsAux at h
      by_cases hN : N = 0
      · simp [hN] at h
      · simp only [hN, if_false, List.mem_cons] at h
        rcases h with rfl | h'
        · exact Nat.mod_lt N (by omega)
        · exact digitsAux_digit_lt b hb fuel (N / b) d h'

theorem digitsAux_ne_nil (b : Nat) :
    ∀ (fuel N : Nat), 0 < N → N ≤ fuel → digitsAux b fuel N ≠ []
  | 0, N, hpos, hle => by omega
  | fuel + 1, N, hpos, _ => by
      unfold digitsAux
      have hne : N ≠ 0 := by omega
      simp [hne]

theorem digitsAux_getLast?_ne_zero (b : Nat) (hb : 2 ≤ b) :
    ∀ (fuel N : Nat), 0 < N → N ≤ fuel → (digitsAux b fuel N).getLast? ≠ some 0
  | 0, N, hpos, hle => by omega
  | fuel + 1, N, hpos, hle => by
      unfold digitsAux
      have hne : N ≠ 0 := by omega
      simp only [hne, if_false]
      by_cases hq : N / b = 0
      · have hmod : N % b = N := Nat.mod_eq_of_lt (by
          by_cases hlt : N < b
          · exact hlt
          · have : 1 ≤ N / b := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
            omega)
        have htail : digitsAux b fuel (N / b) = [] := by
          rw [hq]; cases fuel <;> simp [digitsAux]
        rw [htail, List.getLast?_singleton, hmod]
        intro h0
        have := Option.some.inj h0
        omega
      · have hqpos : 0 < N / b := Nat.pos_of_ne_zero hq
        have hqle : N / b ≤ fuel := by
          have : N / b < N := Nat.div_lt_self hpos (by omega)
          omega
        have htail_ne : digitsAux b fuel (N / b) ≠ [] :=
          digitsAux_ne_nil b fuel (N / b) hqpos hqle
        rw [getLast?_cons_of_ne_nil htail_ne]
        exact digitsAux_getLast?_ne_zero b hb fuel (N / b) hqpos hqle

theorem digits_canonical (b N : Nat) (hb : 2 ≤ b) (hN : 0 < N) :
    Canonical b (digits b N) :=
  ⟨digitsAux_digit_lt b hb N N, digitsAux_getLast?_ne_zero b hb N N hN (Nat.le_refl N)⟩

theorem digits_ne_nil (b N : Nat) (hN : 0 < N) : digits b N ≠ [] :=
  digitsAux_ne_nil b N N hN (Nat.le_refl N)

theorem step_pos (b N : Nat) (hN : 0 < N) : 0 < step b N := by
  unfold step; omega

theorem orbit_pos (b N0 : Nat) (hN0 : 0 < N0) : ∀ t, 0 < orbit b N0 t
  | 0 => hN0
  | t + 1 => step_pos b _ (orbit_pos b N0 hN0 t)

theorem pairs_length (D : List Nat) : (pairs D).length = D.length := by
  unfold pairs; simp

theorem pairs_reverse (D : List Nat) : (pairs D).reverse = pairs D := by
  unfold pairs
  have hlen : D.length = D.reverse.length := by simp
  have h1 := zipWith_add_reverse_swap D D.reverse hlen
  rw [List.reverse_reverse] at h1
  exact h1.symm

theorem pairs_getElem (D : List Nat) (i : Nat) (hi : i < (pairs D).length) :
    (pairs D)[i] = D[i]'(by rw [pairs_length] at hi; exact hi) +
      D[D.length - 1 - i]'(by rw [pairs_length] at hi; omega) := by
  unfold pairs
  rw [List.getElem_zipWith]
  congr 1
  rw [List.getElem_reverse]

theorem pairs_bound (b : Nat) (D : List Nat) (hD : ∀ d ∈ D, d < b) :
    ∀ v ∈ pairs D, v ≤ 2 * (b - 1) := by
  intro v hv
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
  rw [pairs_getElem D i hi]
  have h1 : D[i]'(by rw [pairs_length] at hi; exact hi) < b := hD _ (List.getElem_mem _)
  have h2 : D[D.length - 1 - i]'(by rw [pairs_length] at hi; omega) < b := hD _ (List.getElem_mem _)
  omega

/-- Exact canonical digit list of `step b N` in terms of `norm b (pairs (digits b N)) 0`. -/
theorem digits_step_eq_norm (b N : Nat) (hb : 2 ≤ b) (hN : 0 < N) :
    let r := norm b (pairs (digits b N)) 0
    r.2 ≤ 1 ∧ digits b (step b N) = if r.2 = 0 then r.1 else r.1 ++ [1] := by
  dsimp only
  let D := digits b N
  let S := pairs D
  have hSlenEq : S.length = D.length := pairs_length D
  have hcan : Canonical b D := digits_canonical b N hb hN
  have hne : D ≠ [] := digits_ne_nil b N hN
  have hSbnd : ∀ v ∈ S, v ≤ 2 * (b - 1) := pairs_bound b D hcan.1
  have hgam : (norm b S 0).2 ≤ 1 := norm_carry_le_one b (by omega) S 0 hSbnd (by omega)
  refine ⟨hgam, ?_⟩
  rw [step_eq_val_pairs b hb N]
  apply digits_of_norm b hb S (norm b S 0).1 (norm b S 0).2 rfl hgam
  intro hg0
  have hSlen : 0 < S.length := by rw [hSlenEq]; exact List.length_pos_iff.mpr hne
  have hSlast : S.getLast? = some (S[S.length - 1]'(by omega)) := by
    rw [List.getLast?_eq_getElem?]
    exact List.getElem?_eq_getElem (by omega)
  have hDlast : D.getLast? = some (D[D.length - 1]'(by omega)) := by
    rw [List.getLast?_eq_getElem?]
    exact List.getElem?_eq_getElem (by omega)
  have hDlast_pos : 0 < D[D.length - 1]'(by omega) := by
    have hnz := hcan.2
    rw [hDlast] at hnz
    have : D[D.length - 1]'(by omega) ≠ 0 :=
      fun h0 => hnz (congrArg some h0)
    omega
  have hSlast_pos : 0 < S[S.length - 1]'(by omega) := by
    have hpe := pairs_getElem D (S.length - 1) (by show S.length - 1 < S.length; omega)
    have heq : S[S.length - 1]'(by omega) =
        D[S.length - 1]'(by omega) + D[D.length - 1 - (S.length - 1)]'(by omega) := hpe
    have hidx : S.length - 1 = D.length - 1 := by omega
    rw [heq]
    have h1 : D[S.length - 1]'(by omega) = D[D.length - 1]'(by omega) := by congr 1
    omega
  obtain ⟨d, hd, hge⟩ := norm_getLast?_ge b (by omega) S 0 _ hSlast hg0
  rw [hd]
  intro h0
  have := Option.some.inj h0
  omega

/-- Exact half-length recursion `2 * H(t+1) + par(t+1) = 2 * H(t) + par(t) + γ(t)`. -/
theorem length_digits_step (b N : Nat) (hb : 2 ≤ b) (hN : 0 < N) :
    (digits b (step b N)).length = (digits b N).length + (norm b (pairs (digits b N)) 0).2 := by
  obtain ⟨hgam, hdig⟩ := digits_step_eq_norm b N hb hN
  rw [hdig]
  have hnl : (norm b (pairs (digits b N)) 0).1.length = (digits b N).length := by
    rw [norm_length, pairs_length]
  rcases (by omega : (norm b (pairs (digits b N)) 0).2 = 0 ∨ (norm b (pairs (digits b N)) 0).2 = 1) with h0 | h1
  · simp [h0, hnl]
  · simp [h1, hnl]

/-- Linear half-length upper bound for any periodic overflow clock `g` of period `T`. -/
theorem half_length_bound (b N0 T : Nat) (g : List Bool)
    (hb : 2 ≤ b) (hN0 : 0 < N0) (hT : 0 < T) (hgLen : g.length = T)
    (hClk : ∀ t, (norm b (pairs (digits b (orbit b N0 t))) 0).2 = bNat (g.getD (t % T) false)) :
    ∃ C, ∀ t, 2 * T * ((digits b (orbit b N0 t)).length / 2) ≤ maskWeight g * t + C := by
  have hlen : ∀ t, (digits b (orbit b N0 t)).length =
      (digits b N0).length + sumMask g 0 t := by
    intro t
    induction t with
    | zero => simp [orbit, sumMask]
    | succ t ih =>
        rw [orbit_succ, length_digits_step b _ hb (orbit_pos b N0 hN0 t), ih, hClk t]
        simp only [sumMask, Nat.zero_add, maskAt, hgLen, Nat.add_assoc]
  have hsum_le : ∀ t, T * sumMask g 0 t ≤ maskWeight g * t + T * maskWeight g := by
    intro t
    have hdiv := Nat.div_add_mod t T
    have hmod : t % T < T := Nat.mod_lt t hT
    have hle : sumMask g 0 t ≤ sumMask g 0 ((t / T + 1) * T) := by
      have hmono : ∀ a d, sumMask g 0 a ≤ sumMask g 0 (a + d) := by
        intro a d
        induction d with
        | zero => exact Nat.le_refl _
        | succ d ih => rw [← Nat.add_assoc, sumMask]; omega
      have hge : t ≤ (t / T + 1) * T := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (t / T) T]; omega
      simpa [Nat.add_sub_cancel' hge] using hmono t ((t / T + 1) * T - t)
    have hper : sumMask g 0 ((t / T + 1) * T) = (t / T + 1) * maskWeight g := by
      have := sumMask_mul_period g (by omega : 0 < g.length) 0 (t / T + 1)
      rwa [hgLen] at this
    rw [hper] at hle
    have h1 := Nat.mul_le_mul_left T hle
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_add] at h1
    have h2 : T * ((t / T) * maskWeight g) = (T * (t / T)) * maskWeight g := (Nat.mul_assoc _ _ _).symm
    have h3 : T * (t / T) ≤ t := by omega
    have h4 : (T * (t / T)) * maskWeight g ≤ t * maskWeight g := Nat.mul_le_mul_right _ h3
    rw [Nat.mul_comm t (maskWeight g)] at h4
    omega
  refine ⟨T * (digits b N0).length + T * maskWeight g, fun t => ?_⟩
  have h1 : 2 * ((digits b (orbit b N0 t)).length / 2) ≤ (digits b (orbit b N0 t)).length := by omega
  have h2 : T * (2 * ((digits b (orbit b N0 t)).length / 2)) ≤ T * (digits b (orbit b N0 t)).length :=
    Nat.mul_le_mul_left T h1
  have heq : 2 * T * ((digits b (orbit b N0 t)).length / 2) =
      T * (2 * ((digits b (orbit b N0 t)).length / 2)) := by
    rw [Nat.mul_assoc, Nat.mul_left_comm 2 T]
  have h3 := hsum_le t
  have h4 : T * (digits b (orbit b N0 t)).length = T * (digits b N0).length + T * sumMask g 0 t := by
    rw [hlen t, Nat.mul_add]
  omega

/-! ## Palindromic split and local window normalization -/

/-- Decompose a palindromic list `S` (`S.reverse = S`) around `[pos, pos + len)` inside its first half. -/
theorem pal_split (S : List Nat) (hpal : S.reverse = S) (pos len : Nat)
    (hlen : pos + len ≤ S.length / 2) :
    let pre := S.take pos
    let win := (S.drop pos).take len
    let midSeg := (S.drop (pos + len)).take (S.length - 2 * (pos + len))
    S = pre ++ (win ++ (midSeg ++ (win.reverse ++ pre.reverse))) := by
  dsimp only
  have htot : 2 * (pos + len) ≤ S.length := by omega
  have hS1 : S = S.take (pos + len) ++ S.drop (pos + len) := (List.take_append_drop _ S).symm
  have hS2 : S.drop (pos + len) =
      (S.drop (pos + len)).take (S.length - 2 * (pos + len)) ++
        (S.drop (pos + len)).drop (S.length - 2 * (pos + len)) :=
    (List.take_append_drop _ _).symm
  have hprewin : S.take (pos + len) = S.take pos ++ (S.drop pos).take len := by
    apply List.ext_getElem
    · simp; omega
    · intro i hi1 hi2
      rw [List.getElem_take]
      by_cases hi : i < pos
      · rw [List.getElem_append_left (by simp; omega), List.getElem_take]
      · rw [List.getElem_append_right (by simp; omega), List.getElem_take, List.getElem_drop]
        congr 1; simp; omega
  have hrev_tail : (S.drop (pos + len)).drop (S.length - 2 * (pos + len)) =
      ((S.drop pos).take len).reverse ++ (S.take pos).reverse := by
    rw [← List.reverse_append, ← hprewin]
    apply List.ext_getElem
    · simp; omega
    · intro i hi1 hi2
      simp only [List.getElem_drop, List.getElem_reverse, List.getElem_take]
      have hi_lt : i < pos + len := by simp at hi2; omega
      have hidx : pos + len + (S.length - 2 * (pos + len) + i) = S.length - 1 - (pos + len - 1 - i) := by omega
      have hrev_el : S[S.length - 1 - (pos + len - 1 - i)]'(by omega) = S[pos + len - 1 - i]'(by omega) := by
        have h := congrArg (fun l => l[pos + len - 1 - i]?) hpal
        dsimp only at h
        rw [List.getElem?_reverse (by omega), List.getElem?_eq_getElem (by omega),
          List.getElem?_eq_getElem (by omega)] at h
        exact Option.some.inj h
      have hlen_t : (S.take (pos + len)).length = pos + len := by simp; omega
      simp only [hlen_t]
      calc S[pos + len + (S.length - 2 * (pos + len) + i)]'(by omega)
          = S[S.length - 1 - (pos + len - 1 - i)]'(by omega) := by congr 1
        _ = S[pos + len - 1 - i]'(by omega) := hrev_el
  have hmid : S.drop (pos + len) =
      (S.drop (pos + len)).take (S.length - 2 * (pos + len)) ++
        (((S.drop pos).take len).reverse ++ (S.take pos).reverse) := by
    calc S.drop (pos + len)
        = (S.drop (pos + len)).take (S.length - 2 * (pos + len)) ++
            (S.drop (pos + len)).drop (S.length - 2 * (pos + len)) := hS2
      _ = (S.drop (pos + len)).take (S.length - 2 * (pos + len)) ++
            (((S.drop pos).take len).reverse ++ (S.take pos).reverse) := by rw [hrev_tail]
  calc S = S.take (pos + len) ++ S.drop (pos + len) := hS1
    _ = (S.take pos ++ (S.drop pos).take len) ++ S.drop (pos + len) := congrArg (· ++ _) hprewin
    _ = (S.take pos ++ (S.drop pos).take len) ++
          ((S.drop (pos + len)).take (S.length - 2 * (pos + len)) ++
            (((S.drop pos).take len).reverse ++ (S.take pos).reverse)) := congrArg (_ ++ ·) hmid
    _ = S.take pos ++ ((S.drop pos).take len ++
          ((S.drop (pos + len)).take (S.length - 2 * (pos + len)) ++
            (((S.drop pos).take len).reverse ++ (S.take pos).reverse))) := by simp [List.append_assoc]

/-- Exact local window evolution of `pairs (digits b (step b N))` on `[pos, pos + len)`. -/
theorem local_window_step (b N pos len : Nat) (hb : 2 ≤ b) (hN : 0 < N)
    (hpos : 1 ≤ pos) (hlen : pos + len ≤ (digits b N).length / 2) :
    let D := digits b N
    let S := pairs D
    let pre := S.take pos
    let win := (S.drop pos).take len
    let midSeg := (S.drop (pos + len)).take (S.length - 2 * (pos + len))
    let cIn := (norm b pre 0).2
    let rL := norm b win cIn
    let rM := norm b midSeg rL.2
    let rH := norm b win.reverse rM.2
    let dh := rH.1.reverse
    let dOut := rH.2
    let γ := (norm b S 0).2
    let dhPrev := (S[pos - 1]'(by change pos - 1 < (pairs (digits b N)).length; rw [pairs_length]; omega) + dOut) % b
    let S' := pairs (digits b (step b N))
    (S'.drop pos).take len = combineWindow (decide (γ = 1)) dhPrev rL.1 dh := by
  dsimp only
  let D := digits b N
  let S := pairs D
  let pre := S.take pos
  let win := (S.drop pos).take len
  let midSeg := (S.drop (pos + len)).take (S.length - 2 * (pos + len))
  have hDlen : D.length = (digits b N).length := rfl
  have hSlen : S.length = D.length := pairs_length D
  have hsplit := pal_split S (pairs_reverse D) pos len (by rw [hSlen, hDlen]; exact hlen)
  dsimp only at hsplit
  have hnorm : norm b S 0 =
      ((norm b pre 0).1 ++ ((norm b win (norm b pre 0).2).1 ++
        ((norm b midSeg (norm b win (norm b pre 0).2).2).1 ++
          ((norm b win.reverse (norm b midSeg (norm b win (norm b pre 0).2).2).2).1 ++
            (norm b pre.reverse (norm b win.reverse (norm b midSeg (norm b win (norm b pre 0).2).2).2).2).1))),
       (norm b pre.reverse (norm b win.reverse (norm b midSeg (norm b win (norm b pre 0).2).2).2).2).2) := by
    have h1 : norm b S 0 = norm b (pre ++ (win ++ (midSeg ++ (win.reverse ++ pre.reverse)))) 0 :=
      congrArg (fun x => norm b x 0) hsplit
    rw [h1, norm_append, norm_append, norm_append, norm_append]
  obtain ⟨hgam, hdig⟩ := digits_step_eq_norm b N hb hN
  let cIn := (norm b pre 0).2
  let rL := norm b win cIn
  let rM := norm b midSeg rL.2
  let rH := norm b win.reverse rM.2
  let rPH := norm b pre.reverse rH.2
  let dPreL := (norm b pre 0).1
  let dPreH := rPH.1
  let dl := rL.1
  let dh := rH.1.reverse
  have hD' : (norm b S 0).1 = dPreL ++ (dl ++ (rM.1 ++ (rH.1 ++ dPreH))) := by
    rw [hnorm]
  have hγeq : (norm b S 0).2 = rPH.2 := by rw [hnorm]
  have hlenPre : pre.length = pos := by simp [pre, hSlen, hDlen]; omega
  have hlenWin : win.length = len := by simp [win, hSlen, hDlen]; omega
  have hlenPreL : dPreL.length = pos := by rw [norm_length, hlenPre]
  have hlenPreH : dPreH.length = pos := by rw [norm_length, List.length_reverse, hlenPre]
  have hlenDL : dl.length = len := by rw [norm_length, hlenWin]
  have hlenDH : dh.length = len := by rw [List.length_reverse, norm_length, List.length_reverse, hlenWin]
  have hD'rev : (norm b S 0).1.reverse = dPreH.reverse ++ (dh ++ (rM.1.reverse ++ (dl.reverse ++ dPreL.reverse))) := by
    rw [hD']
    simp [dh, List.reverse_append, List.append_assoc]
  have hdPreH0 : dPreH[0]'(by omega) = (S[pos - 1]'(by rw [hSlen, hDlen]; omega) + rH.2) % b := by
    have hpre_rev : pre.reverse = S[pos - 1]'(by rw [hSlen, hDlen]; omega) :: (pre.take (pos - 1)).reverse := by
      have hps : pre = pre.take (pos - 1) ++ [S[pos - 1]'(by rw [hSlen, hDlen]; omega)] := by
        apply List.ext_getElem
        · simp [hlenPre]; omega
        · intro i hi1 hi2
          by_cases hi : i < pos - 1
          · rw [List.getElem_append_left (by simp [hlenPre]; omega)]
            simp only [pre, List.getElem_take]
          · have heq : i = pos - 1 := by omega
            subst heq
            rw [List.getElem_append_right (by simp [hlenPre]; omega)]
            simp [pre, hlenPre]
      have hrev := congrArg List.reverse hps
      simpa [List.reverse_append] using hrev
    have hn : dPreH = (norm b (S[pos - 1]'(by rw [hSlen, hDlen]; omega) :: (pre.take (pos - 1)).reverse) rH.2).1 := by
      dsimp only [dPreH, rPH]; rw [hpre_rev]
    rw [norm_cons] at hn
    simp [hn]
  -- Now compare `((pairs Dnext).drop pos).take len` for `γ = 0` and `γ = 1`
  have hgam' : (norm b S 0).2 ≤ 1 := hgam
  rcases (by omega : (norm b S 0).2 = 0 ∨ (norm b S 0).2 = 1) with hg0 | hg1
  · have hdig0 : digits b (step b N) = (norm b S 0).1 := by
      rw [hdig]; change (if (norm b S 0).2 = 0 then (norm b S 0).1 else (norm b S 0).1 ++ [1]) = _; simp [hg0]
    have hDropL : ((norm b S 0).1.drop pos).take len = dl := by
      rw [hD', ← hlenPreL, List.drop_left, ← hlenDL, List.take_left]
    have hDropR : ((norm b S 0).1.reverse.drop pos).take len = dh := by
      have hlp : dPreH.reverse.length = pos := by simp [hlenPreH]
      rw [hD'rev, ← hlp, List.drop_left, ← hlenDH, List.take_left]
    change ((pairs (digits b (step b N))).drop pos).take len = combineWindow (decide ((norm b S 0).2 = 1)) _ dl dh
    simp only [hg0, Nat.zero_ne_one, decide_false, combineWindow, Bool.not_false, if_true]
    rw [hdig0]
    unfold pairs
    apply List.ext_getElem
    · simp [norm_length, hSlen, hDlen, hlenDL, hlenDH]; omega
    · intro i hi1 hi2
      have hilt : i < len := by simp [hlenDL, hlenDH] at hi2; exact hi2
      simp only [List.getElem_take, List.getElem_drop, List.getElem_zipWith]
      have hl : (norm b S 0).1[pos + i]'(by rw [norm_length, hSlen, hDlen]; omega) = dl[i]'(by omega) := by
        have := congrArg (fun l => l[i]?) hDropL
        dsimp only at this
        rw [List.getElem?_take_of_lt hilt, List.getElem?_drop,
          List.getElem?_eq_getElem (by rw [norm_length, hSlen, hDlen]; omega),
          List.getElem?_eq_getElem (by omega)] at this
        exact Option.some.inj this
      have hr : (norm b S 0).1.reverse[pos + i]'(by rw [List.length_reverse, norm_length, hSlen, hDlen]; omega) =
          dh[i]'(by omega) := by
        have := congrArg (fun l => l[i]?) hDropR
        dsimp only at this
        rw [List.getElem?_take_of_lt hilt, List.getElem?_drop,
          List.getElem?_eq_getElem (by rw [List.length_reverse, norm_length, hSlen, hDlen]; omega),
          List.getElem?_eq_getElem (by omega)] at this
        exact Option.some.inj this
      rw [hl, hr]
  · have hdig1 : digits b (step b N) = (norm b S 0).1 ++ [1] := by
      rw [hdig]; change (if (norm b S 0).2 = 0 then (norm b S 0).1 else (norm b S 0).1 ++ [1]) = _; simp [hg1]
    have hDropL : (((norm b S 0).1 ++ [1]).drop pos).take len = dl := by
      rw [hD', List.append_assoc, List.append_assoc, ← hlenPreL, List.drop_left, ← hlenDL, List.take_left]
    have hRev1 : ((norm b S 0).1 ++ [1]).reverse =
        (1 :: dPreH.reverse.dropLast) ++ ([dPreH[0]'(by omega)] ++ (dh ++ (rM.1.reverse ++ (dl.reverse ++ dPreL.reverse)))) := by
      rw [List.reverse_append, hD'rev]
      have hlast : dPreH.reverse = dPreH.reverse.dropLast ++ [dPreH[0]'(by omega)] := by
        apply List.ext_getElem
        · simp [hlenPreH]; omega
        · intro i hi1 hi2
          by_cases hi : i < pos - 1
          · rw [List.getElem_append_left (by simp [hlenPreH]; omega), List.getElem_dropLast]
          · have heq : i = pos - 1 := by simp [hlenPreH] at hi1; omega
            subst heq
            rw [List.getElem_append_right (by simp [hlenPreH]), List.getElem_reverse]
            simp [hlenPreH]
      have hsub : [1].reverse ++ (dPreH.reverse ++ (dh ++ (rM.1.reverse ++ (dl.reverse ++ dPreL.reverse)))) =
          [1].reverse ++ ((dPreH.reverse.dropLast ++ [dPreH[0]'(by omega)]) ++ (dh ++ (rM.1.reverse ++ (dl.reverse ++ dPreL.reverse)))) :=
        congrArg (fun x => [1].reverse ++ (x ++ (dh ++ (rM.1.reverse ++ (dl.reverse ++ dPreL.reverse))))) hlast
      simpa [List.append_assoc] using hsub
    have hlenPref1 : (1 :: dPreH.reverse.dropLast).length = pos := by simp [hlenPreH]; omega
    have hDropR : (((norm b S 0).1 ++ [1]).reverse.drop pos).take len =
        ((S[pos - 1]'(by rw [hSlen, hDlen]; omega) + rH.2) % b :: dh.dropLast).take len := by
      have hdrop : (((1 :: dPreH.reverse.dropLast) ++ ([dPreH[0]'(by omega)] ++
          (dh ++ (rM.1.reverse ++ (dl.reverse ++ dPreL.reverse))))).drop pos) =
          [dPreH[0]'(by omega)] ++ (dh ++ (rM.1.reverse ++ (dl.reverse ++ dPreL.reverse))) := by
        simpa only [hlenPref1] using
          (List.drop_left (l₁ := 1 :: dPreH.reverse.dropLast)
            (l₂ := [dPreH[0]'(by omega)] ++ (dh ++ (rM.1.reverse ++ (dl.reverse ++ dPreL.reverse)))))
      rw [hRev1, hdrop, ← hdPreH0]
      by_cases hlen0 : len = 0
      · simp [hlen0]
      · apply List.ext_getElem
        · simp [hlenDH]; omega
        · intro i hi1 hi2
          have hilt : i < len := by simp [hlenDH] at hi2; omega
          simp only [List.getElem_take, List.singleton_append]
          cases i with
          | zero => rfl
          | succ j =>
              simp only [List.getElem_cons_succ]
              rw [List.getElem_append_left (by omega), List.getElem_dropLast]
    change ((pairs (digits b (step b N))).drop pos).take len = combineWindow (decide ((norm b S 0).2 = 1)) _ dl dh
    simp only [hg1, decide_true, combineWindow, Bool.not_true, Bool.false_eq_true, if_false]
    rw [hdig1]
    have hzip : pairs ((norm b S 0).1 ++ [1]) =
        List.zipWith (· + ·) ((norm b S 0).1 ++ [1]) ((norm b S 0).1 ++ [1]).reverse := rfl
    rw [hzip]
    apply List.ext_getElem
    · simp [norm_length, hSlen, hDlen, hlenDL, hlenDH]; omega
    · intro i hi1 hi2
      have hilt : i < len := by simp [hlenDL, hlenDH] at hi2; omega
      simp only [List.getElem_take, List.getElem_drop, List.getElem_zipWith]
      have hl : ((norm b S 0).1 ++ [1])[pos + i]'(by simp [norm_length, hSlen, hDlen]; omega) = dl[i]'(by omega) := by
        have := congrArg (fun l => l[i]?) hDropL
        dsimp only at this
        rw [List.getElem?_take_of_lt hilt, List.getElem?_drop,
          List.getElem?_eq_getElem (by simp [norm_length, hSlen, hDlen]; omega),
          List.getElem?_eq_getElem (by omega)] at this
        exact Option.some.inj this
      have hr : ((norm b S 0).1 ++ [1]).reverse[pos + i]'(by simp [norm_length, hSlen, hDlen]; omega) =
          (((S[pos - 1]'(by rw [hSlen, hDlen]; omega) + rH.2) % b) :: dh.dropLast)[i]'(by simp [hlenDH]; omega) := by
        have := congrArg (fun l => l[i]?) hDropR
        dsimp only at this
        rw [List.getElem?_take_of_lt hilt, List.getElem?_drop,
          List.getElem?_eq_getElem (by simp [norm_length, hSlen, hDlen]; omega),
          List.getElem?_take_of_lt hilt,
          List.getElem?_eq_getElem (by simp [hlenDH]; omega)] at this
        exact Option.some.inj this
      rw [hl, hr]

/-! ## Concrete Left-Band Orbit Specification and End-to-End Theorems on `Nat` -/

/-- An ordinary base-`bd.b` reverse-and-add orbit `orbit bd.b N0 t` (`N0 > 0`) hosting left band
    `bd` on periodic overflow clock `bd.g` starting at fixed offset `x0` with exact right boundary
    `x(t) ≤ H(t) - x0`. -/
structure LeftBandOrbit (bd : BandSpec) (N0 : Nat) where
  hN0    : 0 < N0
  x0     : Nat
  x      : Nat → Nat
  hClk   : ∀ t, (norm bd.b (pairs (digits bd.b (orbit bd.b N0 t))) 0).2 =
      bNat (bd.g.getD (t % bd.T) false)
  hXle   : ∀ t, x0 + x t ≤ (digits bd.b (orbit bd.b N0 t)).length / 2
  hBand  : ∀ t j, j < x t →
      (pairs (digits bd.b (orbit bd.b N0 t))).getD (x0 + j) 0 = rowAt bd t j
  hFront : ∀ t, x0 + x t < (digits bd.b (orbit bd.b N0 t)).length / 2 →
      (pairs (digits bd.b (orbit bd.b N0 t))).getD (x0 + x t) 0 ≠ rowAt bd t (x t)
  hMinX  : ∀ t, (if bd.isWire then 1 else 2 * bd.LP) ≤ x t
  hWireC : bd.isWire = true → ∀ t,
      (norm bd.b ((pairs (digits bd.b (orbit bd.b N0 t))).take x0) 0).2 = cAt bd t 0
  hWireD : bd.isWire = true → ∀ t,
      let S := pairs (digits bd.b (orbit bd.b N0 t))
      (norm bd.b (S.take (S.length - x0)) 0).2 = dAt bd t 0

/-- Proposition asserting that the base-`bd.b` RAA orbit of `N0` hosts left band `bd`. -/
def HasLeftBandOrbit (bd : BandSpec) (N0 : Nat) : Prop := Nonempty (LeftBandOrbit bd N0)

/-- Extract the exact depth-`K` unified state of `orbit bd.b N0 t` at slowed front `ψ(t)`. -/
noncomputable def extractUnifiedState (bd : BandSpec) (N0 : Nat) (h : LeftBandOrbit bd N0)
    (K t : Nat) : UnifiedState :=
  let D := digits bd.b (orbit bd.b N0 t)
  let S := pairs D
  let H := D.length / 2
  let ψ := psi h.x bd.A t
  let rem := H - (h.x0 + ψ)
  if K ≤ rem then
    ⟨t % bd.P, ψ % bd.m, false, false, 0, (S.drop (h.x0 + ψ)).take K⟩
  else
    let par := decide (D.length % 2 = 1)
    let mid := if par then D.getD H 0 else 0
    ⟨t % bd.P, ψ % bd.m, true, par, mid, (S.drop (h.x0 + ψ)).take rem⟩

theorem extractUnifiedState_proj (bd : BandSpec) (N0 : Nat) (h : LeftBandOrbit bd N0)
    (K t : Nat) (hK : 0 < K) :
    projState K (extractUnifiedState bd N0 h K t) = extractUnifiedState bd N0 h (K - 1) t := by
  unfold extractUnifiedState projState
  dsimp only
  have hSlen : (pairs (digits bd.b (orbit bd.b N0 t))).length = (digits bd.b (orbit bd.b N0 t)).length :=
    pairs_length _
  have hXle := h.hXle t
  have hpx := psi_le_x h.x bd.A t
  by_cases h1 : K ≤ (digits bd.b (orbit bd.b N0 t)).length / 2 - (h.x0 + psi h.x bd.A t)
  · have h2 : K - 1 ≤ (digits bd.b (orbit bd.b N0 t)).length / 2 - (h.x0 + psi h.x bd.A t) := by omega
    simp only [h1, h2, if_true, Bool.not_false]
    congr 1
    rw [List.take_take, Nat.min_eq_left (by omega)]
  · by_cases h2 : K - 1 ≤ (digits bd.b (orbit bd.b N0 t)).length / 2 - (h.x0 + psi h.x bd.A t)
    · have hremEq : (digits bd.b (orbit bd.b N0 t)).length / 2 - (h.x0 + psi h.x bd.A t) = K - 1 := by omega
      have hlen : (((pairs (digits bd.b (orbit bd.b N0 t))).drop (h.x0 + psi h.x bd.A t)).take
          ((digits bd.b (orbit bd.b N0 t)).length / 2 - (h.x0 + psi h.x bd.A t))).length = K - 1 := by
        simp [hSlen]; omega
      simp only [h1, h2, if_false, if_true, Bool.not_true, Bool.false_eq_true, hlen]
      congr 1
      rw [hremEq]
    · have hlen : (((pairs (digits bd.b (orbit bd.b N0 t))).drop (h.x0 + psi h.x bd.A t)).take
          ((digits bd.b (orbit bd.b N0 t)).length / 2 - (h.x0 + psi h.x bd.A t))).length ≠ K - 1 := by
        simp [hSlen]; omega
      simp only [h1, h2, if_false, Bool.not_true, Bool.false_eq_true, hlen]

/-! ## Fold-aligned one-step lemma and carry/padding helpers -/

theorem getLastD_append_singleton (l : List Nat) (x d0 : Nat) :
    (l ++ [x]).getLastD d0 = x := by
  induction l with
  | nil => rfl
  | cons a as ih =>
      cases as with
      | nil => rfl
      | cons b bs =>
          change ((b :: bs) ++ [x]).getLastD d0 = x
          exact ih

theorem reverse_getLastD_eq_head (l tail : List Nat) (d0 : Nat)
    (ht : 0 < tail.length) (h0 : tail[0]'ht = d0) :
    (l ++ tail)[0]'(by simp; omega) = l.reverse.getLastD d0 := by
  cases l with
  | nil => simpa [List.getLastD] using h0
  | cons x xs =>
      simp only [List.cons_append, List.getElem_cons_zero, List.reverse_cons]
      exact (getLastD_append_singleton xs.reverse x d0).symm

set_option maxHeartbeats 800000 in
/-- Exact fold-aligned one-step evolution when `pos + len = (digits b N).length / 2`. -/
theorem local_fold_step (b N pos len : Nat) (hb : 2 ≤ b) (hN : 0 < N)
    (hpos : 1 ≤ pos) (hfold : pos + len = (digits b N).length / 2) :
    let D := digits b N
    let S := pairs D
    let pre := S.take pos
    let win := (S.drop pos).take len
    let par := decide (D.length % 2 = 1)
    let mid := if par then D.getD (D.length / 2) 0 else 0
    let cIn := (norm b pre 0).2
    let rL := norm b win cIn
    let cOut := rL.2
    let dMidOut := if par then (2 * mid + cOut) % b else 0
    let dFold := if par then (2 * mid + cOut) / b else cOut
    let rH := norm b win.reverse dFold
    let dh := rH.1.reverse
    let dOut := rH.2
    let γ := (norm b S 0).2
    let gt := decide (γ = 1)
    let dhPrev := (S[pos - 1]'(by change pos - 1 < (pairs (digits b N)).length; rw [pairs_length]; omega) + dOut) % b
    let lastDh := dh.getLastD dhPrev
    let soutBase := combineWindow gt dhPrev rL.1 dh
    let sout := if !gt then soutBase else if !par then soutBase else soutBase ++ [dMidOut + lastDh]
    let npar := if !gt then par else !par
    let nmid := if !gt then (if par then dMidOut else 0) else if !par then lastDh else 0
    let D' := digits b (step b N)
    let S' := pairs D'
    (norm b ((S.drop (pos + len)).take (S.length - 2 * (pos + len))) cOut).2 = dFold ∧
    decide (D'.length % 2 = 1) = npar ∧
    (if npar then D'.getD (D'.length / 2) 0 else 0) = nmid ∧
    (S'.drop pos).take (D'.length / 2 - pos) = sout := by
  dsimp only
  let D := digits b N
  let S := pairs D
  let pre := S.take pos
  let win := (S.drop pos).take len
  let midSeg := (S.drop (pos + len)).take (S.length - 2 * (pos + len))
  let par := decide (D.length % 2 = 1)
  let mid := if par then D.getD (D.length / 2) 0 else 0
  let cIn := (norm b pre 0).2
  let rL := norm b win cIn
  let cOut := rL.2
  let dMidOut := if par then (2 * mid + cOut) % b else 0
  let dFold := if par then (2 * mid + cOut) / b else cOut
  let rM := norm b midSeg cOut
  let rH := norm b win.reverse dFold
  let dh := rH.1.reverse
  let dOut := rH.2
  let γ := (norm b S 0).2
  let gt := decide (γ = 1)
  have hDlen : D.length = (digits b N).length := rfl
  have hSlen : S.length = D.length := pairs_length D
  let dhPrev := (S[pos - 1]'(by rw [hSlen, hDlen]; omega) + dOut) % b
  let lastDh := dh.getLastD dhPrev
  let soutBase := combineWindow gt dhPrev rL.1 dh
  have hmidSeg : midSeg = if par then [2 * mid] else [] := by
    by_cases hp : D.length % 2 = 1
    · have hparT : par = true := by simp [par, hp]
      have hlenM : S.length - 2 * (pos + len) = 1 := by omega
      have hHlt : D.length / 2 < D.length := by omega
      have hmid_eq : mid = D[D.length / 2]'hHlt := by
        simp only [mid, hparT, if_true]
        exact getD_eq_getElem D (D.length / 2) hHlt
      simp only [hparT, if_true]
      apply List.ext_getElem
      · simp [midSeg, hlenM, hSlen, hDlen]; omega
      · intro i hi1 hi2
        have hi0 : i = 0 := by simp at hi2; exact hi2
        subst hi0
        simp only [midSeg, List.getElem_take, List.getElem_drop, Nat.add_zero, List.getElem_singleton]
        have hpe := pairs_getElem D (pos + len) (by show pos + len < S.length; omega)
        have heq1 : pos + len = D.length / 2 := by rw [hDlen]; exact hfold
        have heq2 : D.length - 1 - (pos + len) = D.length / 2 := by omega
        have hpe' : S[pos + len]'(by omega) = D[pos + len]'(by omega) + D[D.length - 1 - (pos + len)]'(by omega) := hpe
        rw [hpe', hmid_eq]
        have h1 : D[pos + len]'(by omega) = D[D.length / 2]'hHlt := by congr 1
        have h2 : D[D.length - 1 - (pos + len)]'(by omega) = D[D.length / 2]'hHlt := by congr 1
        omega
    · have hparF : par = false := by simp [par, hp]
      have hlenM : S.length - 2 * (pos + len) = 0 := by omega
      simp [midSeg, hparF, hlenM]
  have hrM_eq : rM = (if par then [dMidOut] else [], dFold) := by
    dsimp only [rM]
    rw [hmidSeg]
    cases hp : par with
    | false => simp [dFold, hp]
    | true => simp [dMidOut, dFold, hp, norm_cons]
  have hrM2 : rM.2 = dFold := by rw [hrM_eq]
  have hrM1 : rM.1 = if par then [dMidOut] else [] := by rw [hrM_eq]
  obtain ⟨hgam, hdig⟩ := digits_step_eq_norm b N hb hN
  have hsplit := pal_split S (pairs_reverse D) pos len (by rw [hSlen, hDlen]; omega)
  dsimp only at hsplit
  have hnorm : norm b S 0 =
      ((norm b pre 0).1 ++ (rL.1 ++ (rM.1 ++ (rH.1 ++ (norm b pre.reverse dOut).1))),
        (norm b pre.reverse dOut).2) := by
    have h1 : norm b S 0 = norm b (pre ++ (win ++ (midSeg ++ (win.reverse ++ pre.reverse)))) 0 :=
      congrArg (fun x => norm b x 0) hsplit
    rw [h1, norm_append, norm_append, norm_append, norm_append]
    change ((norm b pre 0).1 ++ (rL.1 ++ (rM.1 ++ ((norm b win.reverse rM.2).1 ++
      (norm b pre.reverse (norm b win.reverse rM.2).2).1))),
      (norm b pre.reverse (norm b win.reverse rM.2).2).2) = _
    rw [hrM2]
  let dPreL := (norm b pre 0).1
  let dPreH := (norm b pre.reverse dOut).1
  have hD' : (norm b S 0).1 = dPreL ++ (rL.1 ++ (rM.1 ++ (rH.1 ++ dPreH))) := by rw [hnorm]
  have hlenPre : pre.length = pos := by simp [pre, hSlen, hDlen]; omega
  have hlenWin : win.length = len := by simp [win, hSlen, hDlen]; omega
  have hlenPreL : dPreL.length = pos := by rw [norm_length, hlenPre]
  have hlenPreH : dPreH.length = pos := by rw [norm_length, List.length_reverse, hlenPre]
  have hlenDL : rL.1.length = len := by rw [norm_length, hlenWin]
  have hdPreH0 : dPreH[0]'(by omega) = dhPrev := by
    have hpre_rev : pre.reverse = S[pos - 1]'(by rw [hSlen, hDlen]; omega) :: (pre.take (pos - 1)).reverse := by
      have hps : pre = pre.take (pos - 1) ++ [S[pos - 1]'(by rw [hSlen, hDlen]; omega)] := by
        apply List.ext_getElem
        · simp [hlenPre]; omega
        · intro i hi1 hi2
          by_cases hi : i < pos - 1
          · rw [List.getElem_append_left (by simp [hlenPre]; omega)]
            simp only [pre, List.getElem_take]
          · have heq : i = pos - 1 := by omega
            subst heq
            rw [List.getElem_append_right (by simp [hlenPre]; omega)]
            simp [pre, hlenPre]
      have hrev := congrArg List.reverse hps
      simpa [List.reverse_append] using hrev
    have hn : dPreH = (norm b (S[pos - 1]'(by rw [hSlen, hDlen]; omega) :: (pre.take (pos - 1)).reverse) dOut).1 := by
      dsimp only [dPreH]; rw [hpre_rev]
    rw [norm_cons] at hn
    simp [hn, dhPrev]
  have hD'len : (digits b (step b N)).length = D.length + γ := length_digits_step b N hb hN
  have hgam' : γ ≤ 1 := hgam
  have hWinBase := local_window_step b N pos len hb hN hpos (by omega)
  dsimp only at hWinBase
  have hWinBase' : ((pairs (digits b (step b N))).drop pos).take len = soutBase := by
    change _ = combineWindow gt dhPrev rL.1 dh
    have h1 : ((pairs (digits b (step b N))).drop pos).take len =
        combineWindow gt ((S[pos - 1]'(by rw [hSlen, hDlen]; omega) + (norm b win.reverse rM.2).2) % b)
          rL.1 (norm b win.reverse rM.2).1.reverse := hWinBase
    rw [hrM2] at h1
    exact h1
  refine ⟨hrM2, ?_, ?_, ?_⟩
  · -- parity
    rcases (by omega : γ = 0 ∨ γ = 1) with hg0 | hg1
    · have hgtF : gt = false := by simp [gt, hg0]
      change decide ((digits b (step b N)).length % 2 = 1) = if !gt then par else !par
      rw [hgtF, hD'len, hg0]; simp [par]
    · have hgtT : gt = true := by simp [gt, hg1]
      change decide ((digits b (step b N)).length % 2 = 1) = if !gt then par else !par
      rw [hgtT, hD'len, hg1]
      by_cases hp : D.length % 2 = 1 <;> simp [par, hp] <;> omega
  · -- middle digit
    rcases (by omega : γ = 0 ∨ γ = 1) with hg0 | hg1
    · have hgtF : gt = false := by simp [gt, hg0]
      change (if (if !gt then par else !par) then (digits b (step b N)).getD ((digits b (step b N)).length / 2) 0 else 0) =
          if !gt then (if par then dMidOut else 0) else if !par then lastDh else 0
      rw [hgtF]
      simp only [Bool.not_false, if_true]
      cases hp : par with
      | false => simp
      | true =>
          have hhalf : (digits b (step b N)).length / 2 = pos + len := by rw [hD'len, hg0, hDlen]; omega
          have hdig0 : digits b (step b N) = dPreL ++ (rL.1 ++ ([dMidOut] ++ (rH.1 ++ dPreH))) := by
            rw [hdig]; change (if γ = 0 then (norm b S 0).1 else (norm b S 0).1 ++ [1]) = _
            simp only [hg0, if_true]; rw [hD', hrM1, hp]; simp
          simp only [if_true]
          rw [getD_eq_getElem _ _ (by rw [hD'len, hg0, hDlen]; omega)]
          have hidx : (digits b (step b N))[(digits b (step b N)).length / 2]'(by rw [hD'len, hg0, hDlen]; omega) =
              (dPreL ++ (rL.1 ++ ([dMidOut] ++ (rH.1 ++ dPreH))))[pos + len]'(by
                simp [hlenPreL, hlenDL]) := by
            congr 1
          rw [hidx]
          simp [List.getElem_append_right, hlenPreL, hlenDL, Nat.add_sub_cancel_left]
    · have hgtT : gt = true := by simp [gt, hg1]
      change (if (if !gt then par else !par) then (digits b (step b N)).getD ((digits b (step b N)).length / 2) 0 else 0) =
          if !gt then (if par then dMidOut else 0) else if !par then lastDh else 0
      rw [hgtT]
      simp only [Bool.not_true, Bool.false_eq_true, if_false]
      cases hp : par with
      | true => simp
      | false =>
          have hhalf : (digits b (step b N)).length / 2 = pos + len := by
            have hpe : D.length % 2 = 0 := by simp [par] at hp; omega
            rw [hD'len, hg1, hDlen]; omega
          have hdig1 : digits b (step b N) = dPreL ++ (rL.1 ++ (rH.1 ++ (dPreH ++ [1]))) := by
            rw [hdig]; change (if γ = 0 then (norm b S 0).1 else (norm b S 0).1 ++ [1]) = _
            simp only [hg1, Nat.one_ne_zero, if_false]
            rw [hD', hrM1, hp]; simp [List.append_assoc]
          simp only [Bool.not_false, if_true]
          rw [getD_eq_getElem _ _ (by rw [hD'len, hg1, hDlen]; omega)]
          have hidx : (digits b (step b N))[(digits b (step b N)).length / 2]'(by rw [hD'len, hg1, hDlen]; omega) =
              (dPreL ++ (rL.1 ++ (rH.1 ++ (dPreH ++ [1]))))[pos + len]'(by
                simp [hlenPreL, hlenDL, hlenPreH]; omega) := by
            congr 1
          have hstep1 : (dPreL ++ (rL.1 ++ (rH.1 ++ (dPreH ++ [1]))))[pos + len]'(by
              simp [hlenPreL, hlenDL, hlenPreH]; omega) =
              (rH.1 ++ (dPreH ++ [1]))[0]'(by simp [hlenPreH]; omega) := by
            simp [List.getElem_append_right, hlenPreL, hlenDL, Nat.add_sub_cancel_left]
          rw [hidx, hstep1]
          have ht : 0 < (dPreH ++ [1]).length := by simp
          have ht0 : (dPreH ++ [1])[0]'ht = dhPrev := by
            rw [List.getElem_append_left (by omega)]; exact hdPreH0
          exact reverse_getLastD_eq_head rH.1 (dPreH ++ [1]) dhPrev ht ht0
  · -- sout window
    change ((pairs (digits b (step b N))).drop pos).take ((digits b (step b N)).length / 2 - pos) =
        if !gt then soutBase else if !par then soutBase else soutBase ++ [dMidOut + lastDh]
    rcases (by omega : γ = 0 ∨ γ = 1) with hg0 | hg1
    · have hgtF : gt = false := by simp [gt, hg0]
      have hlenOut : (digits b (step b N)).length / 2 - pos = len := by rw [hD'len, hg0, hDlen]; omega
      rw [hgtF, hlenOut]; simp only [Bool.not_false, if_true]
      exact hWinBase'
    · have hgtT : gt = true := by simp [gt, hg1]
      rw [hgtT]; simp only [Bool.not_true, Bool.false_eq_true, if_false]
      cases hp : par with
      | false =>
          have hpe : D.length % 2 = 0 := by simp [par] at hp; omega
          have hlenOut : (digits b (step b N)).length / 2 - pos = len := by rw [hD'len, hg1, hDlen]; omega
          rw [hlenOut]; simp only [Bool.not_false, if_true]
          exact hWinBase'
      | true =>
          have hpo : D.length % 2 = 1 := by simp [par] at hp; exact hp
          have hlenOut : (digits b (step b N)).length / 2 - pos = len + 1 := by rw [hD'len, hg1, hDlen]; omega
          rw [hlenOut]; simp only [Bool.not_true, Bool.false_eq_true, if_false]
          have hdig1 : digits b (step b N) = dPreL ++ (rL.1 ++ ([dMidOut] ++ (rH.1 ++ (dPreH ++ [1])))) := by
            rw [hdig]; change (if γ = 0 then (norm b S 0).1 else (norm b S 0).1 ++ [1]) = _
            simp only [hg1, Nat.one_ne_zero, if_false]
            rw [hD', hrM1, hp]; simp [List.append_assoc]
          have hS'len : (pairs (digits b (step b N))).length = 2 * (pos + len) + 2 := by
            rw [pairs_length, hD'len, hg1, hDlen]; omega
          have hsoutLen : soutBase.length = len := by
            rw [← hWinBase']; simp [hS'len]; omega
          apply List.ext_getElem
          · simp [hS'len, hsoutLen]; omega
          · intro i hi1 hi2
            by_cases hi : i < len
            · rw [List.getElem_append_left (by omega)]
              have := congrArg (fun l => l[i]?) hWinBase'
              dsimp only at this
              rw [List.getElem?_take_of_lt hi, List.getElem?_drop,
                List.getElem?_eq_getElem (by omega),
                List.getElem?_eq_getElem (by omega)] at this
              simpa [List.getElem_take, List.getElem_drop] using Option.some.inj this
            · have hieq : i = len := by simp [hsoutLen] at hi2; omega
              subst i
              rw [List.getElem_append_right (by omega)]
              simp only [hsoutLen, Nat.sub_self, List.getElem_singleton, List.getElem_take, List.getElem_drop]
              rw [pairs_getElem (digits b (step b N)) (pos + len) (by omega)]
              have hmir : (digits b (step b N)).length - 1 - (pos + len) = pos + len + 1 := by
                rw [hD'len, hg1, hDlen]; omega
              have hd1 : (digits b (step b N))[pos + len]'(by rw [hD'len, hg1, hDlen]; omega) = dMidOut := by
                have h := (show (digits b (step b N))[pos + len]'(by rw [hD'len, hg1, hDlen]; omega) =
                  (dPreL ++ (rL.1 ++ ([dMidOut] ++ (rH.1 ++ (dPreH ++ [1])))))[pos + len]'(by
                    simp [hlenPreL, hlenDL]) by congr 1)
                rw [h]
                simp [List.getElem_append_right, hlenPreL, hlenDL, Nat.add_sub_cancel_left]
              have hd2 : (digits b (step b N))[(digits b (step b N)).length - 1 - (pos + len)]'(by
                  rw [hD'len, hg1, hDlen]; omega) = lastDh := by
                have h := (show (digits b (step b N))[(digits b (step b N)).length - 1 - (pos + len)]'(by
                    rw [hD'len, hg1, hDlen]; omega) =
                  (dPreL ++ (rL.1 ++ ([dMidOut] ++ (rH.1 ++ (dPreH ++ [1])))))[pos + len + 1]'(by
                    simp [hlenPreL, hlenDL, hlenPreH]; omega) by congr 1)
                have hstep1 : (dPreL ++ (rL.1 ++ ([dMidOut] ++ (rH.1 ++ (dPreH ++ [1])))))[pos + len + 1]'(by
                    simp [hlenPreL, hlenDL, hlenPreH]; omega) =
                    (rH.1 ++ (dPreH ++ [1]))[0]'(by simp [hlenPreH]; omega) := by
                  rw [List.getElem_append_right (by omega)]
                  have hs1 : pos + len + 1 - dPreL.length = len + 1 := by omega
                  simp only [hs1]
                  rw [List.getElem_append_right (by omega)]
                  have hs2 : len + 1 - rL.1.length = 1 := by omega
                  simp only [hs2, List.singleton_append, List.getElem_cons_succ]
                rw [h, hstep1]
                have ht : 0 < (dPreH ++ [1]).length := by simp
                have ht0 : (dPreH ++ [1])[0]'ht = dhPrev := by
                  rw [List.getElem_append_left (by omega)]; exact hdPreH0
                exact reverse_getLastD_eq_head rH.1 (dPreH ++ [1]) dhPrev ht ht0
              rw [hd1, hd2]

/-! ## Extracting BandSpec invariants and band/wire carry alignment -/

theorem modSub_eq (j k m : Nat) (hm : 0 < m) (hk : k ≤ j) :
    modSub (j % m) k m = (j - k) % m := by
  unfold modSub
  have h1 : j % m + m * (k + 1) - k + m * (j / m) = (j - k) + m * (k + 1) := by
    have hdm := Nat.mod_add_div j m
    have hmk : k ≤ m * (k + 1) := by
      have : 1 * (k + 1) ≤ m * (k + 1) := Nat.mul_le_mul_right (k + 1) hm
      omega
    omega
  calc (j % m + m * (k + 1) - k) % m
      = (j % m + m * (k + 1) - k + m * (j / m)) % m := by rw [Nat.add_mul_mod_self_left]
    _ = ((j - k) + m * (k + 1)) % m := by rw [h1]
    _ = (j - k) % m := by rw [Nat.add_mul_mod_self_left]

theorem mod_mod_of_dvd (n P T : Nat) (hPT : P % T = 0) : (n % P) % T = n % T := by
  have hdvd : T ∣ P := Nat.dvd_of_mod_eq_zero hPT
  exact Nat.mod_mod_of_dvd n hdvd

theorem rowAt_mod (bd : BandSpec) (t j : Nat) :
    rowAt bd (t % bd.T) (j % bd.m) = rowAt bd t j := by
  simp [rowAt, Nat.mod_mod]

theorem rowAt_mod_t (bd : BandSpec) (t j : Nat) :
    rowAt bd (t % bd.T) j = rowAt bd t j := by
  simp [rowAt, Nat.mod_mod]

theorem cAt_mod (bd : BandSpec) (t j : Nat) :
    cAt bd (t % bd.T) (j % bd.m) = cAt bd t j := by
  simp [cAt, Nat.mod_mod]

theorem cAt_mod_t (bd : BandSpec) (t j : Nat) :
    cAt bd (t % bd.T) j = cAt bd t j := by
  simp [cAt, Nat.mod_mod]

theorem dAt_mod (bd : BandSpec) (t j : Nat) :
    dAt bd (t % bd.T) (j % bd.m) = dAt bd t j := by
  simp [dAt, Nat.mod_mod]

theorem dAt_mod_t (bd : BandSpec) (t j : Nat) :
    dAt bd (t % bd.T) j = dAt bd t j := by
  simp [dAt, Nat.mod_mod]

theorem dhAt_mod (bd : BandSpec) (t j : Nat) :
    dhAt bd (t % bd.T) (j % bd.m) = dhAt bd t j := by
  simp [dhAt, Nat.mod_mod]

theorem dhAt_mod_t (bd : BandSpec) (t j : Nat) :
    dhAt bd (t % bd.T) j = dhAt bd t j := by
  simp [dhAt, Nat.mod_mod]

theorem bandPad_mod_t (bd : BandSpec) (t rho len : Nat) :
    bandPad bd (t % bd.T) rho len = bandPad bd t rho len := by
  simp [bandPad, rowAt, Nat.mod_mod]

structure BandSpecProps (bd : BandSpec) where
  hb     : 2 ≤ bd.b
  hm     : 0 < bd.m
  hT     : 0 < bd.T
  hP     : 0 < bd.P
  hPT    : bd.P % bd.T = 0
  hgLen  : bd.g.length = bd.T
  hALen  : bd.A.length = bd.P
  hRate  : bd.P * maskWeight bd.g < 2 * bd.T * maskWeight bd.A
  hWire  : bd.isWire = true →
      bd.m = 1 ∧ bd.LP = 0 ∧
      ∀ t < bd.T,
        rowAt bd t 0 = bd.b - 1 ∧
        cAt bd t 0 ≤ 1 ∧ dAt bd t 0 ≤ 1 ∧
        dhAt bd t 0 = (bd.b - 1 + dAt bd t 0) % bd.b
  hBand  : bd.isWire = false →
      0 < bd.LP ∧
      ∀ t < bd.T, ∀ rho < bd.m,
        let pad := bandPad bd t rho bd.LP
        let rhoPrev := modSub rho (bd.LP + 1) bd.m
        rowAt bd t rho ≤ 2 * (bd.b - 1) ∧
        (norm bd.b pad 0).2 = cAt bd t rho ∧
        (norm bd.b pad 1).2 = cAt bd t rho ∧
        (norm bd.b pad.reverse 0).2 = dAt bd t rhoPrev ∧
        (norm bd.b pad.reverse 1).2 = dAt bd t rhoPrev ∧
        dhAt bd t rhoPrev = (rowAt bd t rhoPrev + dAt bd t rhoPrev) % bd.b

theorem bandSpecOK_props {bd : BandSpec} (hbd : bandSpecOK bd = true) : BandSpecProps bd := by
  unfold bandSpecOK at hbd
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hbd
  rcases hbd with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hb, hm⟩, hT⟩, hP⟩, hPT⟩, hgLen⟩, hALen⟩, _⟩, _⟩, _⟩, _⟩, hRate⟩, htail⟩
  refine ⟨hb, hm, hT, hP, hPT, hgLen, hALen, hRate, ?_, ?_⟩
  · intro hw
    rw [hw] at htail
    simp only [if_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at htail
    rcases htail with ⟨⟨hm1, hLP0⟩, hall⟩
    refine ⟨hm1, hLP0, fun t ht => ?_⟩
    have h1 := hall t ht
    exact ⟨h1.1.1.1, h1.1.1.2, h1.1.2, h1.2⟩
  · intro hnw
    rw [hnw] at htail
    simp only [Bool.false_eq_true, if_false, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true, List.mem_range] at htail
    rcases htail with ⟨hLP, hall⟩
    refine ⟨hLP, fun t ht rho hrho => ?_⟩
    have h1 := hall t ht rho hrho
    exact ⟨h1.1.1.1.1.1, h1.1.1.1.1.2, h1.1.1.1.2, h1.1.1.2, h1.1.2, h1.2⟩

theorem band_slice_eq_bandPad {bd : BandSpec} (P : BandSpecProps bd) {N0 : Nat}
    (h : LeftBandOrbit bd N0) (t j len : Nat)
    (hlo : len ≤ j) (hhi : j ≤ h.x t) :
    ((pairs (digits bd.b (orbit bd.b N0 t))).drop (h.x0 + j - len)).take len =
      bandPad bd t (j % bd.m) len := by
  let S := pairs (digits bd.b (orbit bd.b N0 t))
  have hSlen : S.length = (digits bd.b (orbit bd.b N0 t)).length := pairs_length _
  have hbound : h.x0 + j ≤ S.length := by have := h.hXle t; omega
  apply List.ext_getElem
  · simp [bandPad, S, hSlen]; omega
  · intro i hi1 hi2
    have hilt : i < len := by simp [bandPad] at hi2; exact hi2
    simp only [List.getElem_take, List.getElem_drop, bandPad, List.getElem_map, List.getElem_range]
    have hidx : h.x0 + j - len + i = h.x0 + (j - len + i) := by omega
    have hlt : h.x0 + (j - len + i) < S.length := by omega
    have hget : S[h.x0 + j - len + i]'(by omega) = S.getD (h.x0 + (j - len + i)) 0 := by
      rw [getD_eq_getElem S _ hlt]; congr 1
    change S[h.x0 + j - len + i]'(by omega) = _
    rw [hget, h.hBand t (j - len + i) (by omega), modSub_eq j (len - i) bd.m P.hm (by omega)]
    have heq : j - (len - i) = j - len + i := by omega
    rw [heq, ← rowAt_mod bd t (j - len + i), rowAt_mod_t]

theorem wire_segment_eq_replicate {bd : BandSpec} (P : BandSpecProps bd) (hw : bd.isWire = true)
    {N0 : Nat} (h : LeftBandOrbit bd N0) (t k : Nat) (hk : k ≤ h.x t) :
    ((pairs (digits bd.b (orbit bd.b N0 t))).drop h.x0).take k = List.replicate k (bd.b - 1) := by
  obtain ⟨hm1, _, hwt⟩ := P.hWire hw
  let S := pairs (digits bd.b (orbit bd.b N0 t))
  have hSlen : S.length = (digits bd.b (orbit bd.b N0 t)).length := pairs_length _
  have hbound : h.x0 + k ≤ S.length := by have := h.hXle t; omega
  apply List.ext_getElem
  · simp [S, hSlen]; omega
  · intro i hi1 hi2
    have hilt : i < k := by simp at hi2; exact hi2
    simp only [List.getElem_take, List.getElem_drop, List.getElem_replicate]
    have hget : S[h.x0 + i]'(by omega) = S.getD (h.x0 + i) 0 :=
      (getD_eq_getElem S (h.x0 + i) (by omega)).symm
    change S[h.x0 + i]'(by omega) = _
    rw [hget, h.hBand t i (by omega)]
    have hr := (hwt (t % bd.T) (Nat.mod_lt t P.hT)).1
    have hjm : i % bd.m = 0 := by rw [hm1]; exact Nat.mod_one i
    rw [← rowAt_mod, hjm, hr]

theorem wire_dOut_eq {bd : BandSpec} (P : BandSpecProps bd) (hw : bd.isWire = true)
    {N0 : Nat} (h : LeftBandOrbit bd N0) (t ψ winLen : Nat)
    (hψle : ψ ≤ h.x t) (hwin : h.x0 + ψ + winLen ≤ (digits bd.b (orbit bd.b N0 t)).length / 2) :
    let D := digits bd.b (orbit bd.b N0 t)
    let S := pairs D
    let pos := h.x0 + ψ
    let pre := S.take pos
    let win := (S.drop pos).take winLen
    let midSeg := (S.drop (pos + winLen)).take (S.length - 2 * (pos + winLen))
    let rL := norm bd.b win (norm bd.b pre 0).2
    let rM := norm bd.b midSeg rL.2
    let rH := norm bd.b win.reverse rM.2
    rH.2 = dAt bd t 0 := by
  dsimp only
  let D := digits bd.b (orbit bd.b N0 t)
  let S := pairs D
  let pos := h.x0 + ψ
  let pre := S.take pos
  let win := (S.drop pos).take winLen
  let midSeg := (S.drop (pos + winLen)).take (S.length - 2 * (pos + winLen))
  have hDlen : D.length = (digits bd.b (orbit bd.b N0 t)).length := rfl
  have hSlen : S.length = D.length := pairs_length D
  have hcan : Canonical bd.b D := digits_canonical bd.b _ P.hb (orbit_pos bd.b N0 h.hN0 t)
  have hSbnd : ∀ v ∈ S, v ≤ 2 * (bd.b - 1) := pairs_bound bd.b D hcan.1
  have hpos_le : pos ≤ S.length := by dsimp only [pos]; omega
  have hpre_split : pre = S.take h.x0 ++ List.replicate ψ (bd.b - 1) := by
    have h1 : S.take (h.x0 + ψ) = S.take h.x0 ++ (S.drop h.x0).take ψ := by
      apply List.ext_getElem
      · simp [hSlen, hDlen]; omega
      · intro i hi1 hi2
        rw [List.getElem_take]
        by_cases hi : i < h.x0
        · rw [List.getElem_append_left (by simp [hSlen, hDlen]; omega), List.getElem_take]
        · rw [List.getElem_append_right (by simp [hSlen, hDlen]; omega), List.getElem_take, List.getElem_drop]
          congr 1; simp [hSlen, hDlen]; omega
    rw [show pre = S.take (h.x0 + ψ) from rfl, h1, wire_segment_eq_replicate P hw h t ψ hψle]
  have hsplit := pal_split S (pairs_reverse D) pos winLen (by rw [hSlen, hDlen]; exact hwin)
  dsimp only at hsplit
  have htake_eq : S.take (S.length - h.x0) =
      (pre ++ (win ++ (midSeg ++ win.reverse))) ++ List.replicate ψ (bd.b - 1) := by
    have hrev : pre.reverse = List.replicate ψ (bd.b - 1) ++ (S.take h.x0).reverse := by
      rw [hpre_split, List.reverse_append, List.reverse_replicate]
    have hSfull : S = ((pre ++ (win ++ (midSeg ++ win.reverse))) ++ List.replicate ψ (bd.b - 1)) ++
        (S.take h.x0).reverse := by
      calc S = pre ++ (win ++ (midSeg ++ (win.reverse ++ pre.reverse))) := hsplit
        _ = pre ++ (win ++ (midSeg ++ (win.reverse ++ (List.replicate ψ (bd.b - 1) ++ (S.take h.x0).reverse)))) := by rw [hrev]
        _ = ((pre ++ (win ++ (midSeg ++ win.reverse))) ++ List.replicate ψ (bd.b - 1)) ++ (S.take h.x0).reverse := by
              simp [List.append_assoc]
    have hlenLeft : ((pre ++ (win ++ (midSeg ++ win.reverse))) ++ List.replicate ψ (bd.b - 1)).length =
        S.length - h.x0 := by
      have hlenFull := congrArg List.length hSfull
      simp only [List.length_append, List.length_reverse, List.length_take] at hlenFull
      have hmin : min h.x0 S.length = h.x0 := Nat.min_eq_left (by omega)
      rw [hmin] at hlenFull
      simp only [List.length_append, List.length_reverse]
      omega
    have ht1 : S.take (S.length - h.x0) =
        (((pre ++ (win ++ (midSeg ++ win.reverse))) ++ List.replicate ψ (bd.b - 1)) ++
          (S.take h.x0).reverse).take (S.length - h.x0) := congrArg (List.take (S.length - h.x0)) hSfull
    rw [ht1, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hnorm_rhs : (norm bd.b (S.take (S.length - h.x0)) 0).2 =
      (norm bd.b win.reverse (norm bd.b midSeg (norm bd.b win (norm bd.b pre 0).2).2).2).2 := by
    rw [htake_eq, norm_append]
    have hsub : ∀ v ∈ pre ++ (win ++ (midSeg ++ win.reverse)), v ≤ 2 * (bd.b - 1) := by
      intro v hv
      have : v ∈ S.take (S.length - h.x0) := by
        rw [htake_eq]; exact List.mem_append_left _ hv
      exact hSbnd v (List.mem_of_mem_take this)
    have hbp : 0 < bd.b := by have := P.hb; omega
    have hc1 : (norm bd.b (pre ++ (win ++ (midSeg ++ win.reverse))) 0).2 ≤ 1 :=
      norm_carry_le_one bd.b hbp _ 0 hsub (by omega)
    rw [norm_replicate_neutral bd.b P.hb ψ _ hc1]
    simp only [norm_append]
  have hwd := h.hWireD hw t
  dsimp only at hwd
  change (norm bd.b win.reverse (norm bd.b midSeg (norm bd.b win (norm bd.b pre 0).2).2).2).2 = dAt bd t 0
  rw [← hnorm_rhs]
  exact hwd

theorem tail_take_drop_succ {α : Type} (l : List α) (a b : Nat) (h : b ≤ l.length) :
    ((l.drop a).take (b - a)).tail = (l.drop (a + 1)).take (b - (a + 1)) := by
  apply List.ext_getElem
  · simp; omega
  · intro i hi1 hi2
    simp only [List.getElem_tail, List.getElem_take, List.getElem_drop]
    congr 1; omega

set_option maxHeartbeats 800000 in
/-- Exact one-step transition of `extractUnifiedState`: every concrete RAA orbit step lands
    in `unifiedEdges bd K`. -/
theorem extractUnifiedState_step {bd : BandSpec} (P : BandSpecProps bd) {N0 : Nat}
    (h : LeftBandOrbit bd N0) (K t : Nat) (hK : 0 < K) :
    (extractUnifiedState bd N0 h K (t + 1),
      decide (psi h.x bd.A (t + 1) = psi h.x bd.A t + 1)) ∈
        unifiedEdges bd K (extractUnifiedState bd N0 h K t) := by
  let D := digits bd.b (orbit bd.b N0 t)
  let S := pairs D
  let H := D.length / 2
  let ψ := psi h.x bd.A t
  let ψ' := psi h.x bd.A (t + 1)
  let rem := H - (h.x0 + ψ)
  let D' := digits bd.b (orbit bd.b N0 (t + 1))
  let S' := pairs D'
  let H' := D'.length / 2
  let rem' := H' - (h.x0 + ψ')
  have hbp : 0 < bd.b := by have := P.hb; omega
  have hNpos : 0 < orbit bd.b N0 t := orbit_pos bd.b N0 h.hN0 t
  have hN'pos : 0 < orbit bd.b N0 (t + 1) := orbit_pos bd.b N0 h.hN0 (t + 1)
  have hcan : Canonical bd.b D := digits_canonical bd.b _ P.hb hNpos
  have hcan' : Canonical bd.b D' := digits_canonical bd.b _ P.hb hN'pos
  have hSbnd : ∀ v ∈ S, v ≤ 2 * (bd.b - 1) := pairs_bound bd.b D hcan.1
  have hS'bnd : ∀ v ∈ S', v ≤ 2 * (bd.b - 1) := pairs_bound bd.b D' hcan'.1
  have hSlen : S.length = D.length := pairs_length D
  have hS'len : S'.length = D'.length := pairs_length D'
  have hψle : ψ ≤ h.x t := psi_le_x h.x bd.A t
  have hψ'le : ψ' ≤ h.x (t + 1) := psi_le_x h.x bd.A (t + 1)
  have hψmono : ψ ≤ ψ' := psi_mono_step h.x bd.A t
  have hψstep : ψ' ≤ ψ + maskAt bd.A t := psi_step_le h.x bd.A t
  have hψmin : (if bd.isWire then 1 else 2 * bd.LP) ≤ ψ :=
    psi_ge_const h.x bd.A _ h.hMinX t
  have hXle : h.x0 + h.x t ≤ H := h.hXle t
  have hX'le : h.x0 + h.x (t + 1) ≤ H' := h.hXle (t + 1)
  have hD'len : D'.length = D.length + (norm bd.b S 0).2 := length_digits_step bd.b _ P.hb hNpos
  have hγclk : (norm bd.b S 0).2 = bNat (bd.g.getD (t % bd.T) false) := h.hClk t
  have hgt_eq : decide ((norm bd.b S 0).2 = 1) = bd.g.getD ((t % bd.P) % bd.T) false := by
    rw [hγclk, mod_mod_of_dvd t bd.P bd.T P.hPT]
    cases bd.g.getD (t % bd.T) false <;> rfl
  have hHmono : H ≤ H' := by omega
  have hpos_ge : 1 ≤ h.x0 + ψ - bd.LP := by
    cases hw : bd.isWire with
    | true =>
        obtain ⟨_, hLP0, _⟩ := P.hWire hw
        simp [hw] at hψmin; omega
    | false =>
        obtain ⟨hLPpos, _⟩ := P.hBand hw
        simp [hw] at hψmin; omega
  have hLP_le_ψ : bd.LP ≤ ψ := by
    cases hw : bd.isWire with
    | true => obtain ⟨_, hLP0, _⟩ := P.hWire hw; omega
    | false => simp [hw] at hψmin; omega
  let pos := h.x0 + ψ - bd.LP
  have hpos_add : pos + bd.LP = h.x0 + ψ := by omega
  have hnp_eq : (t + 1) % bd.P = ((t % bd.P) + 1) % bd.P := (Nat.mod_add_mod t bd.P 1).symm
  have hpad : (S.drop pos).take bd.LP = bandPad bd ((t % bd.P) % bd.T) (ψ % bd.m) bd.LP := by
    rw [mod_mod_of_dvd t bd.P bd.T P.hPT, bandPad_mod_t]
    exact band_slice_eq_bandPad P h t ψ bd.LP hLP_le_ψ hψle
  have hpad' : (S'.drop pos).take bd.LP =
      bandPad bd (((t % bd.P + 1) % bd.P) % bd.T) (ψ % bd.m) bd.LP := by
    have hnt : ((t % bd.P + 1) % bd.P) % bd.T = (t + 1) % bd.T := by
      rw [← hnp_eq, mod_mod_of_dvd (t + 1) bd.P bd.T P.hPT]
    rw [hnt, bandPad_mod_t]
    exact band_slice_eq_bandPad P h (t + 1) ψ bd.LP hLP_le_ψ (Nat.le_trans hψmono hψ'le)
  have hcIn : (norm bd.b (S.take pos) 0).2 =
      cAt bd ((t % bd.P) % bd.T) (modSub (ψ % bd.m) bd.LP bd.m) := by
    rw [mod_mod_of_dvd t bd.P bd.T P.hPT, cAt_mod_t]
    cases hw : bd.isWire with
    | true =>
        obtain ⟨hm1, hLP0, _⟩ := P.hWire hw
        have hposW : pos = h.x0 + ψ := by omega
        have hpre_split : S.take pos = S.take h.x0 ++ List.replicate ψ (bd.b - 1) := by
          have h1 : S.take (h.x0 + ψ) = S.take h.x0 ++ (S.drop h.x0).take ψ := by
            apply List.ext_getElem
            · simp [hSlen]; omega
            · intro i hi1 hi2
              rw [List.getElem_take]
              by_cases hi : i < h.x0
              · rw [List.getElem_append_left (by simp [hSlen]; omega), List.getElem_take]
              · rw [List.getElem_append_right (by simp [hSlen]; omega), List.getElem_take, List.getElem_drop]
                congr 1; simp [hSlen]; omega
          rw [hposW, h1, wire_segment_eq_replicate P hw h t ψ hψle]
        rw [hpre_split, norm_append]
        have hc0 : (norm bd.b (S.take h.x0) 0).2 ≤ 1 :=
          norm_carry_le_one bd.b hbp _ 0 (fun v hv => hSbnd v (List.mem_of_mem_take hv)) (by omega)
        rw [norm_replicate_neutral bd.b P.hb ψ _ hc0]
        have hwc := h.hWireC hw t
        have hmod0 : modSub (ψ % bd.m) bd.LP bd.m % bd.m = 0 := by rw [hm1]; exact Nat.mod_one _
        rw [← cAt_mod, hmod0, cAt_mod_t]
        exact hwc
    | false =>
        obtain ⟨hLPpos, hBprops⟩ := P.hBand hw
        simp [hw] at hψmin
        have hpos_ge2 : bd.LP ≤ pos := by omega
        have hpre_split : S.take pos = S.take (pos - bd.LP) ++ (S.drop (pos - bd.LP)).take bd.LP := by
          apply List.ext_getElem
          · simp [hSlen]; omega
          · intro i hi1 hi2
            rw [List.getElem_take]
            by_cases hi : i < pos - bd.LP
            · rw [List.getElem_append_left (by simp [hSlen]; omega), List.getElem_take]
            · rw [List.getElem_append_right (by simp [hSlen]; omega), List.getElem_take, List.getElem_drop]
              congr 1; simp [hSlen]; omega
        have hpadL : (S.drop (pos - bd.LP)).take bd.LP =
            bandPad bd (t % bd.T) ((ψ - bd.LP) % bd.m) bd.LP := by
          rw [bandPad_mod_t]
          have heq : pos - bd.LP = h.x0 + (ψ - bd.LP) - bd.LP := by omega
          rw [heq]
          exact band_slice_eq_bandPad P h t (ψ - bd.LP) bd.LP (by omega) (by omega)
        rw [hpre_split, norm_append, hpadL]
        have hc0 : (norm bd.b (S.take (pos - bd.LP)) 0).2 ≤ 1 :=
          norm_carry_le_one bd.b hbp _ 0 (fun v hv => hSbnd v (List.mem_of_mem_take hv)) (by omega)
        have hbp1 := hBprops (t % bd.T) (Nat.mod_lt t P.hT) ((ψ - bd.LP) % bd.m) (Nat.mod_lt _ P.hm)
        have hms : modSub (ψ % bd.m) bd.LP bd.m = (ψ - bd.LP) % bd.m := modSub_eq ψ bd.LP bd.m P.hm hLP_le_ψ
        rw [hms, ← cAt_mod_t]
        rcases (by omega : (norm bd.b (S.take (pos - bd.LP)) 0).2 = 0 ∨
            (norm bd.b (S.take (pos - bd.LP)) 0).2 = 1) with h0 | h1
        · rw [h0]; exact hbp1.2.1
        · rw [h1]; exact hbp1.2.2.1
  have hψ'_cases : ψ' = ψ ∨ ψ' = ψ + 1 := by
    have hmask : maskAt bd.A t ≤ 1 := by unfold maskAt bNat; split <;> omega
    omega
  have ha1_allow : ψ' = ψ + 1 → bd.A.getD (t % bd.P) false = true := by
    intro hinc
    have h1 : maskAt bd.A t = 1 := by
      have hmask : maskAt bd.A t ≤ 1 := by unfold maskAt bNat; split <;> omega
      omega
    unfold maskAt bNat at h1
    rw [P.hALen] at h1
    cases hget : bd.A.getD (t % bd.P) false
    · rw [hget] at h1; simp at h1
    · rfl
  -- Helper for `dhPrev` and wire `dOut` check for ANY window `(S.drop pos).take (bd.LP + winLen)`
  have hCarryAndDh : ∀ (winLen : Nat) (hwin : h.x0 + ψ + winLen ≤ H),
      let win := (S.drop pos).take (bd.LP + winLen)
      let midSeg := (S.drop (pos + (bd.LP + winLen))).take (S.length - 2 * (pos + (bd.LP + winLen)))
      let rL := norm bd.b win (norm bd.b (S.take pos) 0).2
      let rM := norm bd.b midSeg rL.2
      let rH := norm bd.b win.reverse rM.2
      (bd.isWire = true → rH.2 = dAt bd ((t % bd.P) % bd.T) 0) ∧
      (S[pos - 1]'(by rw [hSlen]; omega) + rH.2) % bd.b =
        dhAt bd ((t % bd.P) % bd.T) (modSub (ψ % bd.m) (bd.LP + 1) bd.m) := by
    intro winLen hwin
    dsimp only
    let win := (S.drop pos).take (bd.LP + winLen)
    let midSeg := (S.drop (pos + (bd.LP + winLen))).take (S.length - 2 * (pos + (bd.LP + winLen)))
    let rL := norm bd.b win (norm bd.b (S.take pos) 0).2
    let rM := norm bd.b midSeg rL.2
    let rH := norm bd.b win.reverse rM.2
    have hwin_eq : win = bandPad bd ((t % bd.P) % bd.T) (ψ % bd.m) bd.LP ++ (S.drop (h.x0 + ψ)).take winLen := by
      rw [← hpad]
      apply List.ext_getElem
      · simp [win, hSlen]; omega
      · intro i hi1 hi2
        rw [List.getElem_take, List.getElem_drop]
        by_cases hi : i < bd.LP
        · rw [List.getElem_append_left (by simp [hSlen]; omega), List.getElem_take, List.getElem_drop]
        · rw [List.getElem_append_right (by simp [hSlen]; omega), List.getElem_take, List.getElem_drop]
          congr 1; simp [hSlen]; omega
    rw [mod_mod_of_dvd t bd.P bd.T P.hPT]
    cases hw : bd.isWire with
    | true =>
        obtain ⟨hm1, hLP0, hwt⟩ := P.hWire hw
        have hposW : pos = h.x0 + ψ := by omega
        have hdOutW : rH.2 = dAt bd t 0 := by
          have := wire_dOut_eq P hw h t ψ winLen hψle hwin
          simpa only [D, S, pos, hposW, hLP0, Nat.zero_add, win, midSeg, rL, rM, rH] using this
        refine ⟨fun _ => by rw [dAt_mod_t]; exact hdOutW, ?_⟩
        rw [hdOutW]
        have hψ1 : 1 ≤ ψ := by simp [hw] at hψmin; exact hψmin
        have hSprev : S[pos - 1]'(by rw [hSlen]; omega) = bd.b - 1 := by
          have hlt : h.x0 + (ψ - 1) < S.length := by rw [hSlen]; omega
          have hget : S[pos - 1]'(by rw [hSlen]; omega) = S.getD (h.x0 + (ψ - 1)) 0 := by
            rw [getD_eq_getElem S _ hlt]; congr 1; omega
          rw [hget, h.hBand t (ψ - 1) (by omega)]
          have hr := (hwt (t % bd.T) (Nat.mod_lt t P.hT)).1
          have hjm : (ψ - 1) % bd.m = 0 := by rw [hm1]; exact Nat.mod_one _
          rw [← rowAt_mod, hjm, hr]
        rw [hSprev]
        have hdh := (hwt (t % bd.T) (Nat.mod_lt t P.hT)).2.2.2
        have hms0 : modSub (ψ % bd.m) (bd.LP + 1) bd.m % bd.m = 0 := by rw [hm1]; exact Nat.mod_one _
        rw [← dhAt_mod, hms0, dhAt_mod_t, hdh, dAt_mod_t]
    | false =>
        obtain ⟨hLPpos, hBprops⟩ := P.hBand hw
        simp [hw] at hψmin
        refine ⟨fun h => by simp at h, ?_⟩
        have hwin_rev : win.reverse = ((S.drop (h.x0 + ψ)).take winLen).reverse ++
            (bandPad bd (t % bd.T) (ψ % bd.m) bd.LP).reverse := by
          rw [hwin_eq, List.reverse_append, mod_mod_of_dvd t bd.P bd.T P.hPT]
        have hrM2_le : rM.2 ≤ 1 := by
          have hc0 : (norm bd.b (S.take pos) 0).2 ≤ 1 :=
            norm_carry_le_one bd.b hbp _ 0 (fun v hv => hSbnd v (List.mem_of_mem_take hv)) (by omega)
          have hc1 : rL.2 ≤ 1 :=
            norm_carry_le_one bd.b hbp _ _ (fun v hv => hSbnd v (List.mem_of_mem_drop (List.mem_of_mem_take hv))) hc0
          exact norm_carry_le_one bd.b hbp _ _
            (fun v hv => hSbnd v (List.mem_of_mem_drop (List.mem_of_mem_take hv))) hc1
        have hc_mid : (norm bd.b ((S.drop (h.x0 + ψ)).take winLen).reverse rM.2).2 ≤ 1 :=
          norm_carry_le_one bd.b hbp _ _
            (fun v hv => hSbnd v (List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_reverse.mp hv)))) hrM2_le
        have hbp1 := hBprops (t % bd.T) (Nat.mod_lt t P.hT) (ψ % bd.m) (Nat.mod_lt _ P.hm)
        have hrH2 : rH.2 = dAt bd (t % bd.T) (modSub (ψ % bd.m) (bd.LP + 1) bd.m) := by
          dsimp only [rH]
          rw [hwin_rev, norm_append]
          rcases (by omega : (norm bd.b ((S.drop (h.x0 + ψ)).take winLen).reverse rM.2).2 = 0 ∨
              (norm bd.b ((S.drop (h.x0 + ψ)).take winLen).reverse rM.2).2 = 1) with h0 | h1
          · rw [h0]; exact hbp1.2.2.2.1
          · rw [h1]; exact hbp1.2.2.2.2.1
        have hSprev : S[pos - 1]'(by rw [hSlen]; omega) =
            rowAt bd (t % bd.T) (modSub (ψ % bd.m) (bd.LP + 1) bd.m) := by
          have hlt : h.x0 + (ψ - (bd.LP + 1)) < S.length := by rw [hSlen]; omega
          have hget : S[pos - 1]'(by rw [hSlen]; omega) = S.getD (h.x0 + (ψ - (bd.LP + 1))) 0 := by
            rw [getD_eq_getElem S _ hlt]; congr 1; omega
          rw [hget, h.hBand t (ψ - (bd.LP + 1)) (by omega),
            modSub_eq ψ (bd.LP + 1) bd.m P.hm (by omega), rowAt_mod]
        rw [hrH2, hSprev, ← hbp1.2.2.2.2.2]
  -- Now split on Bulk (`K ≤ rem`) vs Fold (`rem < K`)!
  unfold extractUnifiedState
  dsimp only
  change (if K ≤ rem' then _ else _, _) ∈ unifiedEdges bd K (if K ≤ rem then _ else _)
  by_cases hBulk : K ≤ rem
  · -- BULK CASE at time `t`
    simp only [hBulk, if_true]
    have hwin_le : h.x0 + ψ + K ≤ H := by omega
    have hwin_eq : (S.drop pos).take (bd.LP + K) =
        bandPad bd ((t % bd.P) % bd.T) (ψ % bd.m) bd.LP ++ (S.drop (h.x0 + ψ)).take K := by
      rw [← hpad]
      apply List.ext_getElem
      · simp [hSlen]; omega
      · intro i hi1 hi2
        rw [List.getElem_take, List.getElem_drop]
        by_cases hi : i < bd.LP
        · rw [List.getElem_append_left (by simp [hSlen]; omega), List.getElem_take, List.getElem_drop]
        · rw [List.getElem_append_right (by simp [hSlen]; omega), List.getElem_take, List.getElem_drop]
          congr 1; simp [hSlen]; omega
    have hstepW := local_window_step bd.b (orbit bd.b N0 t) pos (bd.LP + K) P.hb hNpos hpos_ge
      (by show pos + (bd.LP + K) ≤ H; omega)
    dsimp only at hstepW
    obtain ⟨hdOutW, hdhPrev⟩ := hCarryAndDh K hwin_le
    let sin := bandPad bd ((t % bd.P) % bd.T) (ψ % bd.m) bd.LP ++ (S.drop (h.x0 + ψ)).take K
    let rL := norm bd.b sin (cAt bd ((t % bd.P) % bd.T) (modSub (ψ % bd.m) bd.LP bd.m))
    let midSeg := (S.drop (pos + (bd.LP + K))).take (S.length - 2 * (pos + (bd.LP + K)))
    let rM := norm bd.b midSeg rL.2
    let dRight := rM.2
    have hwin_rL : norm bd.b ((S.drop pos).take (bd.LP + K)) (norm bd.b (S.take pos) 0).2 = rL := by
      dsimp only [rL, sin]; rw [← hwin_eq, ← hcIn]
    have hdRight_le : dRight ≤ 1 := by
      have hc0 : (norm bd.b (S.take pos) 0).2 ≤ 1 :=
        norm_carry_le_one bd.b hbp _ 0 (fun v hv => hSbnd v (List.mem_of_mem_take hv)) (by omega)
      have hc1 : rL.2 ≤ 1 := by
        rw [← hwin_rL]
        exact norm_carry_le_one bd.b hbp _ _
          (fun v hv => hSbnd v (List.mem_of_mem_drop (List.mem_of_mem_take hv))) hc0
      exact norm_carry_le_one bd.b hbp _ _
        (fun v hv => hSbnd v (List.mem_of_mem_drop (List.mem_of_mem_take hv))) hc1
    have hdRight_mem : dRight ∈ ([0, 1] : List Nat) := by
      rcases (by omega : dRight = 0 ∨ dRight = 1) with h0 | h1
      · simp [h0]
      · simp [h1]
    unfold unifiedEdges
    dsimp only
    simp only [Bool.not_false, if_true, List.mem_flatMap]
    refine ⟨dRight, hdRight_mem, ?_⟩
    have hwire_ok : (bd.isWire && decide ((norm bd.b sin.reverse dRight).2 ≠ dAt bd ((t % bd.P) % bd.T) 0)) = false := by
      cases hw : bd.isWire with
      | false => rfl
      | true =>
          have h1 := hdOutW hw
          rw [hwin_rL] at h1
          have h2 : (norm bd.b sin.reverse dRight).2 = dAt bd ((t % bd.P) % bd.T) 0 := by
            dsimp only [sin, dRight, rM, midSeg]; rw [← hwin_eq]; exact h1
          simp [h2]
    dsimp only [sin, S, D, ψ] at hwire_ok
    simp only [hwire_ok, Bool.false_eq_true, if_false]
    have hsout_eq : combineWindow (bd.g.getD ((t % bd.P) % bd.T) false)
        (dhAt bd ((t % bd.P) % bd.T) (modSub (ψ % bd.m) (bd.LP + 1) bd.m))
        rL.1 (norm bd.b sin.reverse dRight).1.reverse =
        (S'.drop pos).take (bd.LP + K) := by
      rw [← hgt_eq, ← hdhPrev]
      have h1 : (S'.drop pos).take (bd.LP + K) =
          combineWindow (decide ((norm bd.b S 0).2 = 1))
            ((S[pos - 1]'(by rw [hSlen]; omega) + (norm bd.b ((S.drop pos).take (bd.LP + K)).reverse rM.2).2) % bd.b)
            rL.1 (norm bd.b ((S.drop pos).take (bd.LP + K)).reverse rM.2).1.reverse := by
        simpa only [D, S, D', S', orbit_succ, hwin_rL, midSeg, rM] using hstepW
      rw [hwin_rL] at hdhPrev ⊢
      dsimp only [sin, dRight]
      rw [← hwin_eq]
      exact h1.symm
    have htake_ok : decide ((combineWindow (bd.g.getD ((t % bd.P) % bd.T) false)
        (dhAt bd ((t % bd.P) % bd.T) (modSub (ψ % bd.m) (bd.LP + 1) bd.m))
        rL.1 (norm bd.b sin.reverse dRight).1.reverse).take bd.LP ≠
        bandPad bd (((t % bd.P + 1) % bd.P) % bd.T) (ψ % bd.m) bd.LP) = false := by
      rw [hsout_eq, List.take_take, Nat.min_eq_left (Nat.le_add_right _ _), hpad']
      simp
    dsimp only [rL, sin, S, D, ψ] at htake_ok
    simp only [htake_ok, Bool.false_eq_true, if_false]
    have hwinOut_eq : (combineWindow (bd.g.getD ((t % bd.P) % bd.T) false)
        (dhAt bd ((t % bd.P) % bd.T) (modSub (ψ % bd.m) (bd.LP + 1) bd.m))
        rL.1 (norm bd.b sin.reverse dRight).1.reverse).drop bd.LP =
        (S'.drop (h.x0 + ψ)).take K := by
      rw [hsout_eq]
      apply List.ext_getElem
      · simp [hS'len]; omega
      · intro i hi1 hi2
        simp only [List.getElem_drop, List.getElem_take]
        congr 1; omega
    dsimp only [rL, sin, S, D, S', D', ψ] at hwinOut_eq
    rcases hψ'_cases with hstay | hinc
    · -- `a = false` (`ψ' = ψ`): stays bulk (`K ≤ rem'`)
      have haF : decide (ψ' = ψ + 1) = false := by simp [hstay]
      have hBulk' : K ≤ rem' := by dsimp only [rem']; rw [hstay]; omega
      dsimp only [ψ', ψ] at hstay haF
      simp only [hBulk', if_true, haF, List.mem_append, List.mem_singleton]
      left
      rw [hwinOut_eq, hstay, hnp_eq]
    · -- `a = true` (`ψ' = ψ + 1`)
      have haT : decide (ψ' = ψ + 1) = true := by simp [hinc]
      have hall : bd.A.getD (t % bd.P) false = true := ha1_allow hinc
      have hhead : ((S'.drop (h.x0 + ψ)).take K).head? =
          some (rowAt bd (((t % bd.P + 1) % bd.P) % bd.T) (ψ % bd.m)) := by
        have hlenK : ((S'.drop (h.x0 + ψ)).take K).length = K := by simp [hS'len]; omega
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
        congr 1
        simp only [List.getElem_take, List.getElem_drop, Nat.add_zero]
        have hget : S'[h.x0 + ψ]'(by rw [hS'len]; omega) = S'.getD (h.x0 + ψ) 0 :=
          (getD_eq_getElem S' (h.x0 + ψ) (by rw [hS'len]; omega)).symm
        rw [hget, h.hBand (t + 1) ψ (by omega)]
        rw [← hnp_eq, mod_mod_of_dvd _ bd.P bd.T P.hPT, rowAt_mod]
      have htail : ((S'.drop (h.x0 + ψ)).take K).tail = (S'.drop (h.x0 + ψ')).take (K - 1) := by
        rw [hinc]
        apply List.ext_getElem
        · simp [hS'len]; omega
        · intro i hi1 hi2
          simp only [List.getElem_tail, List.getElem_take, List.getElem_drop]
          congr 1; omega
      have hnrho : ψ' % bd.m = (ψ % bd.m + 1) % bd.m := by
        rw [hinc]; exact (Nat.mod_add_mod ψ bd.m 1).symm
      dsimp only [ψ', ψ, S', D'] at haT hhead htail hnrho
      simp only [haT, hwinOut_eq, hall, hhead, decide_true, Bool.and_self, if_true, List.mem_append]
      right
      by_cases hBulk' : K ≤ rem'
      · -- Bulk → Bulk with `a = true`
        simp only [hBulk', if_true, List.mem_append, List.mem_map, List.mem_range]
        left
        have hBulk'U : K ≤ (digits bd.b (orbit bd.b N0 (t + 1))).length / 2 - (h.x0 + psi h.x bd.A (t + 1)) := hBulk'
        have hS'lenU : (pairs (digits bd.b (orbit bd.b N0 (t + 1)))).length = (digits bd.b (orbit bd.b N0 (t + 1))).length := hS'len
        have hlast_lt : S'[h.x0 + ψ' + (K - 1)]'(by rw [hS'len]; omega) < 2 * bd.b - 1 := by
          have := hS'bnd (S'[h.x0 + ψ' + (K - 1)]'(by rw [hS'len]; omega)) (List.getElem_mem _)
          have := P.hb
          omega
        refine ⟨S'[h.x0 + ψ' + (K - 1)]'(by rw [hS'len]; omega), hlast_lt, ?_⟩
        rw [htail, hnp_eq, hnrho]
        congr 1; congr 1
        apply List.ext_getElem
        · simp [hS'lenU]; omega
        · intro i hi1 hi2
          by_cases hi : i < K - 1
          · rw [List.getElem_append_left (by simp [hS'lenU]; omega), List.getElem_take, List.getElem_drop,
              List.getElem_take, List.getElem_drop]
          · have hieq : i = K - 1 := by simp [hS'lenU] at hi2; omega
            subst i
            rw [List.getElem_append_right (by simp [hS'lenU]; omega)]
            have hlen1 : ((S'.drop (h.x0 + ψ')).take (K - 1)).length = K - 1 := by simp [hS'len]; omega
            dsimp only [S', D', ψ'] at hlen1
            simp only [hlen1, Nat.sub_self, List.getElem_singleton, List.getElem_take, List.getElem_drop]
            rfl
      · -- Bulk → Fold with `a = true` (forces `rem = K`, `rem' = K - 1`, `H' = H`)
        have hremEq : rem = K := by dsimp only [rem, rem'] at hBulk hBulk' ⊢; omega
        have hrem'Eq : rem' = K - 1 := by dsimp only [rem, rem'] at hBulk hBulk' ⊢; omega
        have hHeq : H' = H := by dsimp only [rem, rem'] at hBulk hBulk' ⊢; omega
        dsimp only [rem', H', D', ψ'] at hrem'Eq
        simp only [hBulk', if_false, List.mem_append]
        right
        cases hgt : bd.g.getD ((t % bd.P) % bd.T) false with
        | false =>
            simp only [Bool.not_false, if_true, List.mem_cons, List.mem_map, List.mem_range]
            by_cases hpar' : D'.length % 2 = 1
            · right
              have hmid_lt : D'.getD H' 0 < bd.b := by
                rw [getD_eq_getElem D' H' (by omega)]
                exact hcan'.1 _ (List.getElem_mem _)
              refine ⟨D'.getD H' 0, hmid_lt, ?_⟩
              dsimp only [D', H'] at hpar' ⊢
              simp only [decide_eq_true hpar', if_true, htail, hnp_eq, hnrho, hrem'Eq]
            · left
              dsimp only [D'] at hpar'
              simp only [decide_eq_false hpar', Bool.false_eq_true, if_false, htail, hnp_eq, hnrho, hrem'Eq]
        | true =>
            have hγ1 : (norm bd.b S 0).2 = 1 := by
              have := hgt_eq; rw [hgt] at this; exact of_decide_eq_true this
            have hDlenE : D.length % 2 = 0 := by omega
            have hD'lenO : D'.length % 2 = 1 := by omega
            have hfold_eq : pos + (bd.LP + K) = D.length / 2 := by dsimp only [rem, H] at hremEq; omega
            have hF := local_fold_step bd.b (orbit bd.b N0 t) pos (bd.LP + K) P.hb hNpos hpos_ge hfold_eq
            dsimp only at hF
            obtain ⟨hdFold_eq, _, hmidF, _⟩ := hF
            have hparF : decide (D.length % 2 = 1) = false := by simp [hDlenE]
            have hgtF : decide ((norm bd.b S 0).2 = 1) = true := by simp [hγ1]
            dsimp only [D, S] at hparF hgtF
            simp only [hparF, hgtF, Bool.not_true, Bool.not_false, Bool.false_eq_true, if_true, if_false] at hmidF hdFold_eq
            have hdRight_eq : dRight = rL.2 := by
              simpa only [D, S, pos, sin, ← hwin_eq, ← hcIn, rL, midSeg, rM, dRight] using hdFold_eq
            have hmid_eq : D'.getD H' 0 =
                (norm bd.b sin.reverse dRight).1.reverse.getLastD
                  (dhAt bd ((t % bd.P) % bd.T) (modSub (ψ % bd.m) (bd.LP + 1) bd.m)) := by
              rw [← hdhPrev]
              have hrM_eq : (norm bd.b ((S.drop (pos + (bd.LP + K))).take
                  (S.length - 2 * (pos + (bd.LP + K))))
                  (norm bd.b ((S.drop pos).take (bd.LP + K)) (norm bd.b (S.take pos) 0).2).2).2 =
                  (norm bd.b ((S.drop pos).take (bd.LP + K)) (norm bd.b (S.take pos) 0).2).2 := by
                simpa only [D, S, pos, hwin_rL, midSeg, rM, dRight] using hdRight_eq
              have hwin_rev : sin.reverse = ((S.drop pos).take (bd.LP + K)).reverse := by
                dsimp only [sin]; rw [← hwin_eq]
              have hrL_eq : (norm bd.b ((S.drop pos).take (bd.LP + K)) (norm bd.b (S.take pos) 0).2).2 = dRight := by
                rw [hwin_rL, hdRight_eq]
              rw [hrM_eq, hwin_rev, ← hrL_eq]
              simpa only [D, S, D', H', orbit_succ] using hmidF
            dsimp only [sin, S, D, D', H', ψ] at hmid_eq hD'lenO
            simp only [Bool.not_true, Bool.false_eq_true, if_false, List.mem_singleton]
            simp only [decide_eq_true hD'lenO, if_true, htail, hnp_eq, hnrho, hrem'Eq, hmid_eq]
  · -- FOLD CASE at time `t` (`rem < K`)
    simp only [hBulk, if_false]
    have hfold_eq : pos + (bd.LP + rem) = D.length / 2 := by dsimp only [rem, H]; omega
    have hwin_eq : (S.drop pos).take (bd.LP + rem) =
        bandPad bd ((t % bd.P) % bd.T) (ψ % bd.m) bd.LP ++ (S.drop (h.x0 + ψ)).take rem := by
      rw [← hpad]
      apply List.ext_getElem
      · simp [hSlen]; omega
      · intro i hi1 hi2
        rw [List.getElem_take, List.getElem_drop]
        by_cases hi : i < bd.LP
        · rw [List.getElem_append_left (by simp [hSlen]; omega), List.getElem_take, List.getElem_drop]
        · rw [List.getElem_append_right (by simp [hSlen]; omega), List.getElem_take, List.getElem_drop]
          congr 1; simp [hSlen]; omega
    have hF := local_fold_step bd.b (orbit bd.b N0 t) pos (bd.LP + rem) P.hb hNpos hpos_ge hfold_eq
    dsimp only at hF
    obtain ⟨hdFold_eq, hparF, hmidF, hsoutF⟩ := hF
    obtain ⟨hdOutW, hdhPrev⟩ := hCarryAndDh rem (by omega)
    let sin := bandPad bd ((t % bd.P) % bd.T) (ψ % bd.m) bd.LP ++ (S.drop (h.x0 + ψ)).take rem
    let rL := norm bd.b sin (cAt bd ((t % bd.P) % bd.T) (modSub (ψ % bd.m) bd.LP bd.m))
    let par := decide (D.length % 2 = 1)
    let mid := if par then D.getD H 0 else 0
    let dMidOut := if par then (2 * mid + rL.2) % bd.b else 0
    let dFold := if par then (2 * mid + rL.2) / bd.b else rL.2
    let rH := norm bd.b sin.reverse dFold
    let dh := rH.1.reverse
    let dhPrev := dhAt bd ((t % bd.P) % bd.T) (modSub (ψ % bd.m) (bd.LP + 1) bd.m)
    let lastDh := dh.getLastD dhPrev
    let gt := bd.g.getD ((t % bd.P) % bd.T) false
    let soutBase := combineWindow gt dhPrev rL.1 dh
    let sout := if !gt then soutBase else if !par then soutBase else soutBase ++ [dMidOut + lastDh]
    let npar := if !gt then par else !par
    let nmid := if !gt then (if par then dMidOut else 0) else if !par then lastDh else 0
    have hwin_rL : norm bd.b ((S.drop pos).take (bd.LP + rem)) (norm bd.b (S.take pos) 0).2 = rL := by
      dsimp only [rL, sin]; rw [← hwin_eq, ← hcIn]
    have hdFold_match : (norm bd.b ((S.drop (pos + (bd.LP + rem))).take
        (S.length - 2 * (pos + (bd.LP + rem))))
        (norm bd.b ((S.drop pos).take (bd.LP + rem)) (norm bd.b (S.take pos) 0).2).2).2 = dFold := by
      simpa only [D, S, H, pos, hwin_rL, par, mid, dFold] using hdFold_eq
    have hrH_raw : norm bd.b ((S.drop pos).take (bd.LP + rem)).reverse dFold = rH := by
      dsimp only [rH, sin]; rw [← hwin_eq]
    have hdhPrev_match : (S[pos - 1]'(by rw [hSlen]; omega) + rH.2) % bd.b = dhPrev := by
      rw [← hrH_raw, ← hdFold_match]; exact hdhPrev
    have hwire_ok : (bd.isWire && decide (rH.2 ≠ dAt bd ((t % bd.P) % bd.T) 0)) = false := by
      cases hw : bd.isWire with
      | false => rfl
      | true =>
          have h1 := hdOutW hw
          rw [hdFold_match, hrH_raw] at h1
          simp [h1]
    have hpar_eq : decide (D'.length % 2 = 1) = npar := by
      have h1 : decide (D'.length % 2 = 1) = if !decide ((norm bd.b S 0).2 = 1) then par else !par := hparF
      rw [hgt_eq] at h1; exact h1
    have hmid_eq : (if decide (D'.length % 2 = 1) then D'.getD H' 0 else 0) = nmid := by
      rw [hpar_eq]
      have h1 : (if npar then D'.getD H' 0 else 0) =
          if !decide ((norm bd.b S 0).2 = 1) then
            (if par then dMidOut else 0)
          else if !par then
            (norm bd.b ((S.drop pos).take (bd.LP + rem)).reverse dFold).1.reverse.getLastD
              ((S[pos - 1]'(by rw [hSlen]; omega) + (norm bd.b ((S.drop pos).take (bd.LP + rem)).reverse dFold).2) % bd.b)
          else 0 := by
        simpa only [D, S, D', orbit_succ, H, H', pos, hwin_rL, par, mid, dMidOut, dFold, hgt_eq, npar] using hmidF
      rw [hgt_eq, hrH_raw, hdhPrev_match] at h1
      exact h1
    have hsout_eq : (S'.drop pos).take (H' - pos) = sout := by
      have h1 : (S'.drop pos).take (H' - pos) =
          if !decide ((norm bd.b S 0).2 = 1) then
            combineWindow (decide ((norm bd.b S 0).2 = 1))
              ((S[pos - 1]'(by rw [hSlen]; omega) + (norm bd.b ((S.drop pos).take (bd.LP + rem)).reverse dFold).2) % bd.b)
              (norm bd.b ((S.drop pos).take (bd.LP + rem)) (norm bd.b (S.take pos) 0).2).1
              (norm bd.b ((S.drop pos).take (bd.LP + rem)).reverse dFold).1.reverse
          else if !par then
            combineWindow (decide ((norm bd.b S 0).2 = 1))
              ((S[pos - 1]'(by rw [hSlen]; omega) + (norm bd.b ((S.drop pos).take (bd.LP + rem)).reverse dFold).2) % bd.b)
              (norm bd.b ((S.drop pos).take (bd.LP + rem)) (norm bd.b (S.take pos) 0).2).1
              (norm bd.b ((S.drop pos).take (bd.LP + rem)).reverse dFold).1.reverse
          else
            combineWindow (decide ((norm bd.b S 0).2 = 1))
              ((S[pos - 1]'(by rw [hSlen]; omega) + (norm bd.b ((S.drop pos).take (bd.LP + rem)).reverse dFold).2) % bd.b)
              (norm bd.b ((S.drop pos).take (bd.LP + rem)) (norm bd.b (S.take pos) 0).2).1
              (norm bd.b ((S.drop pos).take (bd.LP + rem)).reverse dFold).1.reverse ++
            [(if par then (2 * mid + (norm bd.b ((S.drop pos).take (bd.LP + rem)) (norm bd.b (S.take pos) 0).2).2) % bd.b else 0) +
              (norm bd.b ((S.drop pos).take (bd.LP + rem)).reverse dFold).1.reverse.getLastD
                ((S[pos - 1]'(by rw [hSlen]; omega) + (norm bd.b ((S.drop pos).take (bd.LP + rem)).reverse dFold).2) % bd.b)] := by
        simpa only [D, S, D', S', orbit_succ, H, H', pos, hwin_rL, par, mid, dFold] using hsoutF
      rw [hgt_eq, hwin_rL, hrH_raw, hdhPrev_match] at h1
      exact h1
    have hH'_sub : H' - pos = bd.LP + (H' - (h.x0 + ψ)) := by omega
    have htake_ok : decide (sout.take bd.LP ≠
        bandPad bd (((t % bd.P + 1) % bd.P) % bd.T) (ψ % bd.m) bd.LP) = false := by
      rw [← hsout_eq, List.take_take, Nat.min_eq_left (by omega), hpad']
      simp
    have hwinOut_eq : sout.drop bd.LP = (S'.drop (h.x0 + ψ)).take (H' - (h.x0 + ψ)) := by
      rw [← hsout_eq, hH'_sub]
      apply List.ext_getElem
      · simp [hS'len]; omega
      · intro i hi1 hi2
        simp only [List.getElem_drop, List.getElem_take]
        congr 1; omega
    have hwinOut_len : (sout.drop bd.LP).length = H' - (h.x0 + ψ) := by
      rw [hwinOut_eq]; simp [hS'len]; omega
    have htrp : (if !gt then (soutBase, par, if par then dMidOut else 0)
        else if !par then (soutBase, true, lastDh)
        else (soutBase ++ [dMidOut + lastDh], false, 0)) = (sout, npar, nmid) := by
      dsimp only [sout, npar, nmid]
      cases gt <;> cases par <;> rfl
    unfold unifiedEdges
    dsimp only
    simp only [Bool.not_true, Bool.false_eq_true, if_false]
    change _ ∈ (if bd.isWire && decide (rH.2 ≠ dAt bd ((t % bd.P) % bd.T) 0) then [] else
      let x := (if !gt then (soutBase, par, if par then dMidOut else 0)
        else if !par then (soutBase, true, lastDh)
        else (soutBase ++ [dMidOut + lastDh], false, 0))
      if decide (x.1.take bd.LP ≠ bandPad bd (((t % bd.P + 1) % bd.P) % bd.T) (ψ % bd.m) bd.LP) then []
      else
        let winOut := x.1.drop bd.LP
        let dst0 : UnifiedState := if winOut.length = K then ⟨(t % bd.P + 1) % bd.P, ψ % bd.m, false, false, 0, winOut⟩
          else ⟨(t % bd.P + 1) % bd.P, ψ % bd.m, true, x.2.1, x.2.2, winOut⟩
        let e0 : List (UnifiedState × Bool) := [(dst0, false)]
        let e1 : List (UnifiedState × Bool) :=
          if bd.A.getD (t % bd.P) false && decide (winOut.length ≥ 1) &&
              decide (winOut.head? = some (rowAt bd (((t % bd.P + 1) % bd.P) % bd.T) (ψ % bd.m))) then
            [(⟨(t % bd.P + 1) % bd.P, (ψ % bd.m + 1) % bd.m, true, x.2.1, x.2.2, winOut.tail⟩, true)]
          else []
        e0 ++ e1)
    rw [htrp]
    dsimp only
    simp only [hwire_ok, htake_ok, Bool.false_eq_true, if_false]
    rcases hψ'_cases with hstay | hinc
    · -- `a = false` (`ψ' = ψ`): `rem' = H' - (h.x0 + ψ) ≤ rem + 1 ≤ K`
      have haF : decide (ψ' = ψ + 1) = false := by simp [hstay]
      have hrem'_le : rem' ≤ K := by
        have hH'le : H' ≤ H + 1 := by
          have : (norm bd.b S 0).2 ≤ 1 := by rw [hγclk]; unfold bNat; split <;> omega
          omega
        dsimp only [rem, rem'] at hBulk ⊢
        rw [hstay]; omega
      have haFU : decide (psi h.x bd.A (t + 1) = psi h.x bd.A t + 1) = false := haF
      simp only [haFU, List.mem_append, List.mem_singleton]
      left
      by_cases hBulk' : K ≤ rem'
      · have hlenK : (sout.drop bd.LP).length = K := by
          rw [hwinOut_len]; dsimp only [rem'] at hBulk' hrem'_le; rw [hstay] at hBulk' hrem'_le; omega
        have hrem'K : (digits bd.b (orbit bd.b N0 (t + 1))).length / 2 - (h.x0 + psi h.x bd.A t) = K := by
          dsimp only [rem', H', D'] at hBulk' hrem'_le; rw [hstay] at hBulk' hrem'_le; omega
        dsimp only [S', D', H', ψ', ψ] at hwinOut_eq hstay
        simp only [hBulk', if_true, hlenK]
        rw [hwinOut_eq, hstay, hnp_eq, hrem'K]
      · have hlenNeK : (sout.drop bd.LP).length ≠ K := by
          rw [hwinOut_len]; dsimp only [rem'] at hBulk'; rw [hstay] at hBulk'; omega
        dsimp only [S', D', H', ψ', ψ] at hwinOut_eq hstay hpar_eq hmid_eq
        simp only [hBulk', if_false, hlenNeK]
        rw [hwinOut_eq, hstay, hnp_eq, hmid_eq, hpar_eq]
    · -- `a = true` (`ψ' = ψ + 1`): `rem' = H' - (h.x0 + ψ + 1) ≤ rem < K`
      have haT : decide (ψ' = ψ + 1) = true := by simp [hinc]
      have hall : bd.A.getD (t % bd.P) false = true := ha1_allow hinc
      have hH'le : H' ≤ H + 1 := by
        have : (norm bd.b S 0).2 ≤ 1 := by rw [hγclk]; unfold bNat; split <;> omega
        omega
      have hFold' : ¬ K ≤ rem' := by dsimp only [rem, rem'] at hBulk ⊢; omega
      have hlenGe1 : 1 ≤ (sout.drop bd.LP).length := by
        rw [hwinOut_len]; omega
      have hhead : (sout.drop bd.LP).head? =
          some (rowAt bd (((t % bd.P + 1) % bd.P) % bd.T) (ψ % bd.m)) := by
        rw [hwinOut_eq, List.head?_eq_getElem?, List.getElem?_eq_getElem (by
          rw [← hwinOut_eq]; exact hlenGe1)]
        congr 1
        simp only [List.getElem_take, List.getElem_drop, Nat.add_zero]
        have hget : S'[h.x0 + ψ]'(by rw [hS'len]; omega) = S'.getD (h.x0 + ψ) 0 :=
          (getD_eq_getElem S' (h.x0 + ψ) (by rw [hS'len]; omega)).symm
        rw [hget, h.hBand (t + 1) ψ (by omega)]
        rw [← hnp_eq, mod_mod_of_dvd _ bd.P bd.T P.hPT, rowAt_mod]
      have htail_raw : ((S'.drop (h.x0 + ψ)).take (H' - (h.x0 + ψ))).tail = (S'.drop (h.x0 + ψ')).take rem' := by
        dsimp only [rem']
        rw [hinc, ← Nat.add_assoc]
        exact tail_take_drop_succ S' (h.x0 + ψ) H' (by rw [hS'len]; omega)
      have htail : (sout.drop bd.LP).tail = (S'.drop (h.x0 + ψ')).take rem' := by
        rw [hwinOut_eq]; exact htail_raw
      have hnrho : ψ' % bd.m = (ψ % bd.m + 1) % bd.m := by
        rw [hinc]; exact (Nat.mod_add_mod ψ bd.m 1).symm
      have haTU : decide (psi h.x bd.A (t + 1) = psi h.x bd.A t + 1) = true := haT
      dsimp only [S', D', H', ψ', rem'] at htail hnrho hpar_eq hmid_eq
      simp only [haTU, hFold', if_false, hall, decide_eq_true hlenGe1, hhead, decide_true,
        Bool.and_self, if_true, List.mem_append, List.mem_singleton]
      right
      rw [htail, hnp_eq, hnrho, hmid_eq, hpar_eq]

/-- Construct the exact `UnifiedOrbitTrace bd` from any concrete base-`bd.b` RAA orbit hosting `bd`. -/
noncomputable def raa_orbit_to_trace (bd : BandSpec) (hbd : bandSpecOK bd = true)
    (N0 : Nat) (h : LeftBandOrbit bd N0) : UnifiedOrbitTrace bd :=
  let P := bandSpecOK_props hbd
  { x := h.x
    H := fun t => (digits bd.b (orbit bd.b N0 t)).length / 2 - h.x0
    stateAt := extractUnifiedState bd N0 h
    hLe := fun t => by have := h.hXle t; omega
    hHBound := by
      obtain ⟨C, hC⟩ := half_length_bound bd.b N0 bd.T bd.g P.hb h.hN0 P.hT P.hgLen h.hClk
      refine ⟨C, fun t => ?_⟩
      have hsub : (digits bd.b (orbit bd.b N0 t)).length / 2 - h.x0 ≤
          (digits bd.b (orbit bd.b N0 t)).length / 2 := Nat.sub_le _ _
      have h1 := Nat.mul_le_mul_left (2 * bd.T) hsub
      have h2 := hC t
      omega
    hInit := fun t => by
      unfold extractUnifiedState
      simp
    hProj := fun K t hK => extractUnifiedState_proj bd N0 h K t hK
    hBnd := fun K t v hv => by
      have hcan := digits_canonical bd.b _ P.hb (orbit_pos bd.b N0 h.hN0 t)
      have hSbnd := pairs_bound bd.b _ hcan.1
      unfold extractUnifiedState at hv
      dsimp only at hv
      split at hv <;> {
        have hmem : v ∈ pairs (digits bd.b (orbit bd.b N0 t)) :=
          List.mem_of_mem_drop (List.mem_of_mem_take hv)
        have := hSbnd v hmem
        have := P.hb
        omega
      }
    hMid := fun K t hF hP => by
      unfold extractUnifiedState at hF hP ⊢
      dsimp only at hF hP ⊢
      split at hF
      · simp at hF
      · rename_i hlt
        simp only [hlt, if_false] at hP ⊢
        simp only [hP, if_true]
        have hcan := digits_canonical bd.b _ P.hb (orbit_pos bd.b N0 h.hN0 t)
        have hDlen : 0 < (digits bd.b (orbit bd.b N0 t)).length :=
          List.length_pos_iff.mpr (digits_ne_nil bd.b _ (orbit_pos bd.b N0 h.hN0 t))
        rw [getD_eq_getElem _ _ (by omega)]
        exact hcan.1 _ (List.getElem_mem _)
    hMid0 := fun K t hF hP => by
      unfold extractUnifiedState at hF hP ⊢
      dsimp only at hF hP ⊢
      split at hF
      · simp at hF
      · rename_i hlt
        simp only [hlt, if_false] at hP ⊢
        simp [hP]
    hBulk := fun K t hNF => by
      unfold extractUnifiedState at hNF ⊢
      dsimp only at hNF ⊢
      split at hNF
      · rename_i hle
        simp only [hle, if_true]
        refine ⟨trivial, trivial, ?_⟩
        rw [List.length_take, List.length_drop, pairs_length]
        omega
      · simp at hNF
    hFold := fun K t hF => by
      unfold extractUnifiedState at hF ⊢
      dsimp only at hF ⊢
      split at hF
      · simp at hF
      · rename_i hlt
        simp only [hlt, if_false]
        rw [List.length_take, List.length_drop, pairs_length]
        omega
    hFront := fun K t hK hhit => by
      unfold extractUnifiedState isFrontUnified
      dsimp only
      have hSlen : (pairs (digits bd.b (orbit bd.b N0 t))).length = (digits bd.b (orbit bd.b N0 t)).length :=
        pairs_length _
      have hXle := h.hXle t
      by_cases hle : K ≤ (digits bd.b (orbit bd.b N0 t)).length / 2 - (h.x0 + psi h.x bd.A t)
      · simp only [hle, if_true]
        have hlenK : (((pairs (digits bd.b (orbit bd.b N0 t))).drop (h.x0 + psi h.x bd.A t)).take K).length = K := by
          simp [hSlen]; omega
        cases hw : ((pairs (digits bd.b (orbit bd.b N0 t))).drop (h.x0 + psi h.x bd.A t)).take K with
        | nil => rw [hw] at hlenK; simp at hlenK; omega
        | cons w0 ws =>
            simp only [decide_eq_true_eq]
            have hw0 : w0 = (pairs (digits bd.b (orbit bd.b N0 t))).getD (h.x0 + h.x t) 0 := by
              have h0 := congrArg (fun l => l[0]?) hw
              dsimp only at h0
              rw [List.getElem?_take_of_lt hK, List.getElem?_drop,
                List.getElem?_eq_getElem (by rw [hSlen]; omega)] at h0
              have := Option.some.inj h0
              rw [getD_eq_getElem _ _ (by rw [hSlen]; omega)]
              have hidx : h.x0 + psi h.x bd.A t + 0 = h.x0 + h.x t := by omega
              rw [← this]; congr 1
            rw [hw0, mod_mod_of_dvd t bd.P bd.T P.hPT, hhit, rowAt_mod]
            exact h.hFront t (by omega)
      · simp only [hle, if_false]
        cases hw : ((pairs (digits bd.b (orbit bd.b N0 t))).drop (h.x0 + psi h.x bd.A t)).take
            ((digits bd.b (orbit bd.b N0 t)).length / 2 - (h.x0 + psi h.x bd.A t)) with
        | nil => rfl
        | cons w0 ws =>
            simp only [decide_eq_true_eq]
            have hrem_pos : 0 < (digits bd.b (orbit bd.b N0 t)).length / 2 - (h.x0 + psi h.x bd.A t) := by
              have := congrArg List.length hw
              simp [hSlen] at this; omega
            have hw0 : w0 = (pairs (digits bd.b (orbit bd.b N0 t))).getD (h.x0 + h.x t) 0 := by
              have h0 := congrArg (fun l => l[0]?) hw
              dsimp only at h0
              rw [List.getElem?_take_of_lt hrem_pos, List.getElem?_drop,
                List.getElem?_eq_getElem (by rw [hSlen]; omega)] at h0
              have := Option.some.inj h0
              rw [getD_eq_getElem _ _ (by rw [hSlen]; omega)]
              have hidx : h.x0 + psi h.x bd.A t + 0 = h.x0 + h.x t := by omega
              rw [← this]; congr 1
            rw [hw0, mod_mod_of_dvd t bd.P bd.T P.hPT, hhit, rowAt_mod]
            exact h.hFront t (by omega)
    hEdge := fun K t hK => extractUnifiedState_step P h K t hK }

/-- **End-to-End Total No-Go Theorem on `Nat`**:
    A kernel-checked `iterNoGoCertOK false c = true` rules out EVERY ordinary base-`c.bd.b`
    reverse-and-add orbit `orbit c.bd.b N0 t` hosting `c.bd` (arbitrary period or aperiodic,
    arbitrary width, arbitrary quotient, arbitrary centre). -/
theorem no_raa_orbit_of_iterCert (c : IterNoGoCert) (h : iterNoGoCertOK false c = true)
    (N0 : Nat) : ¬ HasLeftBandOrbit c.bd N0 := by
  rintro ⟨hOrb⟩
  have hbd : bandSpecOK c.bd = true := by
    unfold iterNoGoCertOK at h
    simp only [Bool.and_eq_true] at h
    exact h.1.1.1
  exact no_trace_of_iterCert c h (raa_orbit_to_trace c.bd hbd N0 hOrb)

/-- **End-to-End Growth No-Go Theorem on `Nat`**:
    A kernel-checked `iterNoGoCertOK true c = true` proves that NO ordinary base-`c.bd.b`
    reverse-and-add orbit `orbit c.bd.b N0 t` hosting `c.bd` can have unbounded band width
    `liminf x(t) = ∞`. -/
theorem no_growing_raa_orbit_of_iterCert (c : IterNoGoCert) (h : iterNoGoCertOK true c = true)
    (N0 : Nat) (hOrb : LeftBandOrbit c.bd N0)
    (hGrow : ∀ B, ∃ t0, ∀ t, t0 ≤ t → B ≤ hOrb.x t) : False := by
  have hbd : bandSpecOK c.bd = true := by
    unfold iterNoGoCertOK at h
    simp only [Bool.and_eq_true] at h
    exact h.1.1.1
  exact no_growing_trace_of_iterCert c h (raa_orbit_to_trace c.bd hbd N0 hOrb) hGrow

end MultiCounterJunction.NoGo

#print axioms MultiCounterJunction.NoGo.local_window_step
#print axioms MultiCounterJunction.NoGo.local_fold_step
#print axioms MultiCounterJunction.NoGo.raa_orbit_to_trace
#print axioms MultiCounterJunction.NoGo.no_raa_orbit_of_iterCert
#print axioms MultiCounterJunction.NoGo.no_growing_raa_orbit_of_iterCert


