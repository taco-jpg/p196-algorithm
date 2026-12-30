import P196.Bands.MultiCounterJunction.Cert

/-!
# Exact two-ended carry-transducer soundness, finite-semigroup lifting, and quotient VASS theorem

This module formalizes three general soundness pillars for the multi-counter junction format:

1. **Two-ended carry transducer (`transducer_sound`)**:
   For an arbitrary base `b ≥ 2`, the `8b`-state relation `(a, h, z, e)` of AgentN01 / N09 scans
   a folded pair-coefficient word `P = H ++ opt(c) ++ H.reverse` inward from the least-significant
   end, guessing the upper incoming carry `r ∈ {0, 1}` and checking the central carry-matching
   equation.  We prove that any accepting run with `e = true` implies exact reverse-and-add
   `step b (val b P) = val b P'` and strict non-palindromicity `¬ IsPal b (val b P)`.

2. **Finite-semigroup power periodicity lifting (`semigroup_power_lift`, `idempotent_lift`)**:
   If a relation/matrix `M` satisfies `M^(μ + p) = M^μ` with `p > 0` (in particular idempotence
   `M^2 = M`, where `μ = 1, p = 1`), then every power `M^r` (`r ≥ 0`) equals `M^r'` for some
   `r' < μ + p`.  Checking the finite prefix `r < μ + p` (just `r = 0, 1` for idempotent bands)
   therefore certifies all `r ∈ ℕ`.

3. **Quotient / Regular-Language VASS soundness (`lychrel_of_quotient_vass`)**:
   When junction words are quotiented into abstract states `q : Q` (e.g., regular languages / DFAs
   or carry-equivalence classes), any nonempty VASS cycle whose edges preserve quotient membership,
   witness `¬ IsPal`, and have nonnegative net drift on every counter certifies `Lychrel b N` for
   every `N` in the initial quotient state above the minimum counter thresholds.
-/

namespace MultiCounterJunction

open Agent120.Neutral LatticeBand

/-! ## 1. Exact two-ended carry transducer -/

/-- Transducer state `(a, h, z, e)` where:
    * `a ∈ {0, 1}` is the low carry entering the next column from the outside;
    * `h ∈ {0, 1}` is the high carry exiting the mirrored upper column toward the outside;
    * `z < b` is the previous upper digit (used when `γ = 1`);
    * `e : Bool` records whether a mirrored digit mismatch has been witnessed. -/
structure TState where
  a : Nat
  h : Nat
  z : Nat
  e : Bool
  deriving DecidableEq, Repr

/-- Single-column transition of the two-ended carry transducer for overflow bit `γ ∈ {0, 1}`. -/
def TStep (b γ x y : Nat) (s s' : TState) : Prop :=
  ∃ r, r ≤ 1 ∧
    (x + r) / b = s.h ∧
    let dl := (x + s.a) % b
    let dh := (x + r) % b
    let u := if γ = 0 then dh else s.z
    y = dl + u ∧
    s' = ⟨(x + s.a) / b, r, dh, s.e || decide (dl ≠ u)⟩

/-- Multi-column transducer run along equal-length input/output half-words `(xs, ys)`. -/
def TRun (b γ : Nat) : List Nat → List Nat → TState → TState → Prop
  | [], [], s0, s1 => s0 = s1
  | x :: xs, y :: ys, s0, s2 => ∃ s1, TStep b γ x y s0 s1 ∧ TRun b γ xs ys s1 s2
  | _, _, _, _ => False

/-- Inductive invariant of a transducer run: it constructs exact low and high digit words `dlW`,
    `dhW` matching `norm b xs s0.a` and `norm b xs.reverse s1.h`, such that `ys` equals their
    pointwise sum (shifted by `s0.z` when `γ = 1`), and `s1.e` tracks mismatch. -/
theorem trun_witness (b γ : Nat) (hb : 2 ≤ b) :
    ∀ (xs ys : List Nat) (s0 s1 : TState),
      TRun b γ xs ys s0 s1 →
      ∃ (dlW dhW : List Nat),
        norm b xs s0.a = (dlW, s1.a) ∧
        norm b xs.reverse s1.h = (dhW, s0.h) ∧
        (γ = 0 →
          ys = List.zipWith (· + ·) dlW dhW.reverse ∧
          (s1.e = true ↔ s0.e = true ∨ dlW ≠ dhW.reverse)) ∧
        (γ ≠ 0 →
          let sh := shift1 s0.z dhW.reverse
          ys = List.zipWith (· + ·) dlW sh.1 ∧
          sh.2 = s1.z ∧
          (s1.e = true ↔ s0.e = true ∨ dlW ≠ sh.1))
  | [], [], s0, s1, hrun => by
      simp only [TRun] at hrun; subst hrun
      refine ⟨[], [], rfl, rfl, ?_, ?_⟩
      · intro _; exact ⟨rfl, by simp⟩
      · intro _; exact ⟨rfl, rfl, by simp [shift1]⟩
  | [], _ :: _, _, _, hrun => by simp [TRun] at hrun
  | _ :: _, [], _, _, hrun => by simp [TRun] at hrun
  | x :: xs, y :: ys, s0, s2, hrun => by
      obtain ⟨s1, ⟨r, _, hhr, hy, hs1⟩, hrest⟩ := hrun
      obtain ⟨dlT, dhT, hnormL, hnormH, h0, h1⟩ := trun_witness b γ hb xs ys s1 s2 hrest
      have hlenDL : dlT.length = xs.length := by
        have := norm_length b xs s1.a; rw [hnormL] at this; exact this
      have hlenDH : dhT.length = xs.length := by
        have := norm_length b xs.reverse s2.h; rw [hnormH] at this; simpa using this
      let dl0 := (x + s0.a) % b
      let dh0 := (x + r) % b
      refine ⟨dl0 :: dlT, dhT ++ [dh0], ?_, ?_, ?_, ?_⟩
      · rw [norm_cons]
        have ha : (x + s0.a) / b = s1.a := by rw [hs1]
        rw [ha, hnormL]
      · rw [List.reverse_cons, norm_append, hnormH]
        have hr : s1.h = r := by rw [hs1]
        rw [hr, norm_cons, norm_nil, hhr]
      · intro hg0
        obtain ⟨hys, he⟩ := h0 hg0
        simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.singleton_append]
        have hy0 : y = dl0 + dh0 := by simpa [hg0, dl0, dh0] using hy
        have hse : s1.e = (s0.e || decide (dl0 ≠ dh0)) := by rw [hs1]; simp [hg0, dl0, dh0]
        refine ⟨by rw [hy0, hys]; rfl, ?_⟩
        rw [he, hse, Bool.or_eq_true, decide_eq_true_eq]
        constructor
        · rintro ((h | h) | h)
          · exact Or.inl h
          · exact Or.inr (fun heq => h (List.cons.inj heq).1)
          · exact Or.inr (fun heq => h (List.cons.inj heq).2)
        · rintro (h | h)
          · exact Or.inl (Or.inl h)
          · by_cases hhd : dl0 = dh0
            · right; intro htl; exact h (by rw [hhd, htl])
            · exact Or.inl (Or.inr hhd)
      · intro hgn0
        obtain ⟨hys, hz, he⟩ := h1 hgn0
        simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.singleton_append, shift1]
        have hz1 : s1.z = dh0 := by rw [hs1]
        have hy0 : y = dl0 + s0.z := by simpa [hgn0, dl0] using hy
        have hse : s1.e = (s0.e || decide (dl0 ≠ s0.z)) := by rw [hs1]; simp [hgn0, dl0]
        rw [hz1] at hys hz he
        refine ⟨by rw [hy0, hys]; rfl, hz, ?_⟩
        rw [he, hse, Bool.or_eq_true, decide_eq_true_eq]
        constructor
        · rintro ((h | h) | h)
          · exact Or.inl h
          · exact Or.inr (fun heq => h (List.cons.inj heq).1)
          · exact Or.inr (fun heq => h (List.cons.inj heq).2)
        · rintro (h | h)
          · exact Or.inl (Or.inl h)
          · by_cases hhd : dl0 = s0.z
            · right; intro htl; exact h (by rw [hhd, htl])
            · exact Or.inl (Or.inr hhd)

/-- Terminal acceptance condition of the two-ended carry transducer at the centre of the word.
    `outExtra` is:
    * for `γ = 0, cIn = none`: `none` (even → even);
    * for `γ = 0, cIn = some c`: `some (2*d)` (odd → odd, centre `2*d`);
    * for `γ = 1, cIn = none`: `some (2*z)` (even → odd, centre `2*z`);
    * for `γ = 1, cIn = some c`: `some (d + z)` (odd → even, appended to end of target half-word!). -/
def TAccept (b γ : Nat) (cIn cOut : Option Nat) (s : TState) (requireNonPal : Bool) : Prop :=
  match cIn with
  | none =>
      s.a = s.h ∧
      (if γ = 0 then cOut = none else cOut = some (2 * s.z)) ∧
      (requireNonPal = true → s.e = true)
  | some c =>
      (c + s.a) / b = s.h ∧
      let d := (c + s.a) % b
      (if γ = 0 then cOut = some (2 * d) else cOut = some (d + s.z)) ∧
      (requireNonPal = true → (s.e = true ∨ (γ ≠ 0 ∧ d ≠ s.z)))

/-- Target palindromic pair-word constructed from `(H', cOut)` according to parity and `γ`. -/
def targetWord (γ : Nat) (cIn cOut : Option Nat) (H' : List Nat) : List Nat :=
  match cIn, cOut with
  | some _, some m =>
      if γ = 0 then H' ++ ([m] ++ H'.reverse)
      else (H' ++ [m]) ++ (H' ++ [m]).reverse
  | _, _ => H' ++ (optList cOut ++ H'.reverse)

/-- Soundness of the exact two-ended carry transducer: an accepted run on `(H, H')` certifies the
    exact base-`b` reverse-and-add step and (when `requireNonPal = true`) non-palindromicity. -/
theorem transducer_sound {b γ : Nat} {H H' : List Nat} {cIn cOut : Option Nat} {sEnd : TState}
    (hb : 2 ≤ b) (hγ : γ ≤ 1)
    (hHne : H ≠ []) (hHext : H.head? ≠ some 0)
    (hrun : TRun b γ H H' ⟨0, γ, γ, false⟩ sEnd)
    (hacc : TAccept b γ cIn cOut sEnd true) :
    let P := H ++ (optList cIn ++ H.reverse)
    ¬ IsPal b (val b P) ∧ step b (val b P) = val b (targetWord γ cIn cOut H') := by
  dsimp only
  obtain ⟨dlW, dhW, hnormL, hnormH, h0, h1⟩ := trun_witness b γ hb H H' ⟨0, γ, γ, false⟩ sEnd hrun
  have hlenDL : dlW.length = H.length := by
    have := norm_length b H 0; rw [hnormL] at this; exact this
  have hlenDH : dhW.length = H.length := by
    have := norm_length b H.reverse sEnd.h; rw [hnormH] at this; simpa using this
  have hlenEq : dlW.length = dhW.reverse.length := by simp [hlenDL, hlenDH]
  -- Assemble full normalization of P = H ++ optList cIn ++ H.reverse
  have hnormFull : ∃ dMid : Option Nat,
      norm b (H ++ (optList cIn ++ H.reverse)) 0 = (dlW ++ (optList dMid ++ dhW), γ) ∧
      (cIn = none → dMid = none ∧ sEnd.a = sEnd.h) ∧
      (∀ c, cIn = some c → dMid = some ((c + sEnd.a) % b) ∧ (c + sEnd.a) / b = sEnd.h) := by
    cases hc : cIn with
    | none =>
        simp only [TAccept, hc] at hacc
        refine ⟨none, ?_, fun _ => ⟨rfl, hacc.1⟩, fun _ h => by cases h⟩
        rw [optList, List.nil_append, norm_append, hnormL]
        dsimp only
        rw [hacc.1, hnormH]
        simp [optList]
    | some c =>
        simp only [TAccept, hc] at hacc
        refine ⟨some ((c + sEnd.a) % b), ?_, (fun h => by cases h), fun c' h => ?_⟩
        · rw [optList, List.singleton_append, norm_append, hnormL]
          dsimp only
          rw [norm_cons]
          dsimp only
          rw [hacc.1, hnormH]
          simp [optList, List.append_assoc]
        · cases h; exact ⟨rfl, hacc.1⟩
  obtain ⟨dMid, hnormP, hMidNone, hMidSome⟩ := hnormFull
  have hlast : γ = 0 → (dlW ++ (optList dMid ++ dhW)).getLast? ≠ some 0 := by
    intro hg0
    obtain ⟨a, ha⟩ : ∃ a, H.head? = some a := by
      cases hst : H with
      | nil => exact absurd hst hHne
      | cons x xs => exact ⟨x, rfl⟩
    have ha0 : a ≠ 0 := by intro h; subst h; exact hHext ha
    have hra : H.reverse.getLast? = some a := by rw [List.getLast?_reverse]; exact ha
    have hnormH0 : (norm b H.reverse sEnd.h).2 = 0 := by rw [hnormH, hg0]
    obtain ⟨d, hd, had⟩ := norm_getLast?_ge b (by omega) H.reverse sEnd.h a hra hnormH0
    rw [hnormH] at hd
    simp only [List.getLast?_append, hd, Option.some_or]
    intro hd0; simp only [Option.some.injEq] at hd0; omega
  have hdig := digits_of_norm b hb (H ++ (optList cIn ++ H.reverse)) _ γ hnormP hγ hlast
  by_cases hg : γ = 0
  · subst hg
    obtain ⟨hH', hne⟩ := h0 rfl
    have hdig0 : digits b (val b (H ++ (optList cIn ++ H.reverse))) = dlW ++ (optList dMid ++ dhW) := by
      simpa using hdig
    have hrev0 : (dlW ++ (optList dMid ++ dhW)).reverse = dhW.reverse ++ (optList dMid ++ dlW.reverse) := by
      cases dMid <;> simp [optList, List.reverse_append, List.append_assoc]
    have hse : sEnd.e = true := by
      cases hc : cIn with
      | none => simp only [TAccept, hc] at hacc; exact hacc.2.2 trivial
      | some c =>
          simp only [TAccept, hc] at hacc
          rcases hacc.2.2 trivial with h | ⟨h, _⟩
          · exact h
          · exact absurd rfl h
    have hneW : dlW ≠ dhW.reverse := by
      rcases hne.mp hse with h | h
      · exact absurd h Bool.false_ne_true
      · exact h
    refine ⟨?_, ?_⟩
    · unfold IsPal; rw [hdig0, hrev0]; intro hpal
      exact hneW (List.append_inj hpal hlenEq).1
    · rw [step_eq_val_pairs b hb, hdig0]
      congr 1
      unfold pairs
      rw [hrev0, List.zipWith_append hlenEq, List.zipWith_append (rfl : (optList dMid).length = (optList dMid).length)]
      have hswap : List.zipWith (· + ·) dhW dlW.reverse = (List.zipWith (· + ·) dlW dhW.reverse).reverse := by
        have h := zipWith_add_reverse_swap dlW dhW.reverse hlenEq
        simpa using h
      rw [hswap, ← hH']
      cases hc : cIn with
      | none =>
          obtain ⟨hd, _⟩ := hMidNone hc
          simp only [TAccept, hc, if_true] at hacc
          rw [hd, hacc.2.1]; rfl
      | some c =>
          obtain ⟨hd, _⟩ := hMidSome c hc
          simp only [TAccept, hc, if_true] at hacc
          rw [hd, hacc.2.1]
          simp [targetWord, optList]; omega
  · have hg1 : γ = 1 := by omega
    subst hg1
    obtain ⟨hH', hzEnd, hne⟩ := h1 (by omega)
    let sh := shift1 1 dhW.reverse
    have hshSpec : 1 :: dhW.reverse = sh.1 ++ [sEnd.z] := by
      have h := shift1_spec 1 dhW.reverse
      rw [hzEnd] at h; exact h
    have hrevH : dhW ++ [1] = sEnd.z :: sh.1.reverse := by
      have h := congrArg List.reverse hshSpec
      simpa [List.reverse_append] using h
    have hlenSh : dlW.length = sh.1.length := by rw [hlenEq, shift1_length]
    have hswap : List.zipWith (· + ·) sh.1.reverse dlW.reverse = (List.zipWith (· + ·) dlW sh.1).reverse :=
      zipWith_add_reverse_swap dlW sh.1 hlenSh
    have hdig1 : digits b (val b (H ++ (optList cIn ++ H.reverse))) = (dlW ++ (optList dMid ++ dhW)) ++ [1] := by
      simpa using hdig
    cases hc : cIn with
    | none =>
        obtain ⟨hd, _⟩ := hMidNone hc
        simp only [TAccept, hc, Nat.one_ne_zero, if_false] at hacc
        rw [hc] at hdig1
        have hse : sEnd.e = true := hacc.2.2 trivial
        have hneW : dlW ≠ sh.1 := by
          rcases hne.mp hse with h | h
          · exact absurd h Bool.false_ne_true
          · exact h
        have hD : digits b (val b (H ++ (optList none ++ H.reverse))) = dlW ++ ([sEnd.z] ++ sh.1.reverse) := by
          rw [hdig1, hd]
          simp only [optList, List.nil_append, List.append_assoc]
          rw [hrevH]; rfl
        have hDrev : (dlW ++ ([sEnd.z] ++ sh.1.reverse)).reverse = sh.1 ++ ([sEnd.z] ++ dlW.reverse) := by
          simp [List.reverse_append, List.append_assoc]
        refine ⟨?_, ?_⟩
        · unfold IsPal; rw [hD, hDrev]; intro hpal
          exact hneW (List.append_inj hpal hlenSh).1
        · rw [step_eq_val_pairs b hb, hD]
          congr 1; unfold pairs
          rw [hDrev, List.zipWith_append hlenSh, List.zipWith_append (by simp : [sEnd.z].length = [sEnd.z].length)]
          rw [hswap, ← hH', hacc.2.1]
          simp [targetWord, optList]; omega
    | some c =>
        obtain ⟨hd, _⟩ := hMidSome c hc
        simp only [TAccept, hc, Nat.one_ne_zero, if_false] at hacc
        rw [hc] at hdig1
        let dm := (c + sEnd.a) % b
        have hD : digits b (val b (H ++ (optList (some c) ++ H.reverse))) =
            (dlW ++ [dm]) ++ (sEnd.z :: sh.1.reverse) := by
          rw [hdig1, hd]
          simp only [optList, List.append_assoc]
          change dlW ++ ([dm] ++ (dhW ++ [1])) = _
          rw [hrevH]
        have hDrev : ((dlW ++ [dm]) ++ (sEnd.z :: sh.1.reverse)).reverse =
            (sh.1 ++ [sEnd.z]) ++ (dm :: dlW.reverse) := by
          simp [List.reverse_append, List.append_assoc]
        have hneW : dlW ++ [dm] ≠ sh.1 ++ [sEnd.z] := by
          intro heq
          have hsp := List.append_inj heq hlenSh
          rcases hacc.2.2 trivial with hse | ⟨_, hdm⟩
          · rcases hne.mp hse with h | h
            · exact absurd h Bool.false_ne_true
            · exact h hsp.1
          · exact hdm (by simpa [dm] using hsp.2)
        refine ⟨?_, ?_⟩
        · unfold IsPal; rw [hD, hDrev]; intro hpal
          exact hneW (List.append_inj hpal (by simp [hlenSh])).1
        · rw [step_eq_val_pairs b hb, hD]
          congr 1; unfold pairs
          rw [hDrev, List.zipWith_append (by simp [hlenSh])]
          have hfront : List.zipWith (· + ·) (dlW ++ [dm]) (sh.1 ++ [sEnd.z]) = H' ++ [dm + sEnd.z] := by
            rw [List.zipWith_append hlenSh, ← hH']; simp
          have hback : List.zipWith (· + ·) (sEnd.z :: sh.1.reverse) (dm :: dlW.reverse) =
              (H' ++ [dm + sEnd.z]).reverse := by
            simp only [List.zipWith_cons_cons, List.reverse_append]
            rw [hswap, ← hH', Nat.add_comm sEnd.z dm]; simp
          rw [hfront, hback, hacc.2.1]
          simp [targetWord, dm]

/-! ## 2. Finite-semigroup power periodicity lifting (idempotent band matrices) -/

/-- Repeated multiplication in a monoid/semigroup `(α, one, mul)`. -/
def spow {α : Type} (one : α) (mul : α → α → α) (x : α) : Nat → α
  | 0 => one
  | n + 1 => mul x (spow one mul x n)

theorem spow_add {α : Type} {one : α} {mul : α → α → α}
    (h1 : ∀ a, mul one a = a) (hass : ∀ a b c, mul (mul a b) c = mul a (mul b c))
    (x : α) : ∀ m n, spow one mul x (m + n) = mul (spow one mul x m) (spow one mul x n)
  | 0, n => by simp [spow, h1]
  | m + 1, n => by
      rw [Nat.succ_add, spow, spow, spow_add h1 hass x m n, hass]

/-- Finite-semigroup power periodicity: if `x^(μ + p) = x^μ` with `p > 0`, then every power `x^r`
    equals `x^r'` for some `r' < μ + p`. -/
theorem semigroup_power_lift {α : Type} {one : α} {mul : α → α → α}
    (h1 : ∀ a, mul one a = a) (hass : ∀ a b c, mul (mul a b) c = mul a (mul b c))
    {x : α} {μ p : Nat} (hp : 0 < p) (hper : spow one mul x (μ + p) = spow one mul x μ) :
    ∀ r, ∃ r', r' < μ + p ∧ spow one mul x r = spow one mul x r' := by
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
      by_cases hlt : r < μ + p
      · exact ⟨r, hlt, rfl⟩
      · have hle : μ + p ≤ r := by omega
        have hsub : r - p < r := by omega
        obtain ⟨r', hr', heq⟩ := ih (r - p) hsub
        refine ⟨r', hr', ?_⟩
        have hsplit : r = (μ + p) + (r - (μ + p)) := by omega
        have hsplit2 : r - p = μ + (r - (μ + p)) := by omega
        calc spow one mul x r
            = spow one mul x ((μ + p) + (r - (μ + p))) := by rw [← hsplit]
          _ = mul (spow one mul x (μ + p)) (spow one mul x (r - (μ + p))) := spow_add h1 hass x _ _
          _ = mul (spow one mul x μ) (spow one mul x (r - (μ + p))) := by rw [hper]
          _ = spow one mul x (μ + (r - (μ + p))) := (spow_add h1 hass x _ _).symm
          _ = spow one mul x (r - p) := by rw [← hsplit2]
          _ = spow one mul x r' := heq

/-- Idempotent specialization (`M^2 = M`, i.e., `μ = 1, p = 1`): checking `r = 0` and `r = 1`
    certifies every `r ∈ ℕ` (as in AgentN01's two-band checker). -/
theorem idempotent_lift {α : Type} {one : α} {mul : α → α → α}
    (h1 : ∀ a, mul one a = a) (h1r : ∀ a, mul a one = a)
    (hass : ∀ a b c, mul (mul a b) c = mul a (mul b c))
    {x : α} (hidem : mul x x = x) (P : α → Prop)
    (h0 : P one) (h1p : P x) :
    ∀ r, P (spow one mul x r) := by
  have hper : spow one mul x (1 + 1) = spow one mul x 1 := by
    simp [spow, h1r, hidem]
  intro r
  obtain ⟨r', hr', heq⟩ := semigroup_power_lift h1 hass (by omega : 0 < 1) hper r
  rw [heq]
  rcases (by omega : r' = 0 ∨ r' = 1) with rfl | rfl
  · exact h0
  · simpa [spow, h1r] using h1p

/-! ## 3. Quotient / regular-language VASS soundness theorem -/

/-- A quotient VASS edge on abstract states `Q` with `d` counters (representing a finite set of
    junction quotients or regular languages `InState q ns N`). -/
structure QEdge (Q : Type) where
  src : Q
  dst : Q
  sub : List Nat
  add : List Nat

def qApplyEdge (ns : List Nat) {Q : Type} (e : QEdge Q) : List Nat :=
  List.zipWith (· + ·) (List.zipWith (· - ·) ns e.sub) e.add

def qApplyChain {Q : Type} : List (QEdge Q) → List Nat → List Nat
  | [], ns => ns
  | e :: es, ns => qApplyChain es (qApplyEdge ns e)

def qMinCounts {Q : Type} (d : Nat) : List (QEdge Q) → List Nat
  | [] => List.replicate d 0
  | e :: es => minStep e.sub e.add (qMinCounts d es)

def qSumSub {Q : Type} (d : Nat) : List (QEdge Q) → List Nat
  | [] => List.replicate d 0
  | e :: es => vecAdd e.sub (qSumSub d es)

def qSumAdd {Q : Type} (d : Nat) : List (QEdge Q) → List Nat
  | [] => List.replicate d 0
  | e :: es => vecAdd e.add (qSumAdd d es)

def qEndState {Q : Type} : List (QEdge Q) → Q → Q
  | [], q => q
  | e :: es, _ => qEndState es e.dst

/-- Inductive chain soundness for a quotient VASS: every edge preserves quotient membership,
    tracks the counter update `qApplyEdge`, and witnesses non-palindromicity. -/
def QChainSound (b d : Nat) {Q : Type} (InState : Q → List Nat → Nat → Prop) :
    List (QEdge Q) → Q → Prop
  | [], _ => True
  | e :: es, q =>
      e.src = q ∧ e.sub.length = d ∧ e.add.length = d ∧
      (∀ ns N, vecLe e.sub ns → InState q ns N →
        ¬ IsPal b N ∧ InState e.dst (qApplyEdge ns e) (step b N)) ∧
      QChainSound b d InState es e.dst

theorem qChain_lengths {b d : Nat} {Q : Type} {InState : Q → List Nat → Nat → Prop} :
    ∀ (es : List (QEdge Q)) (q : Q), QChainSound b d InState es q →
      (qMinCounts d es).length = d ∧ (qSumSub d es).length = d ∧ (qSumAdd d es).length = d
  | [], _, _ => by simp [qMinCounts, qSumSub, qSumAdd]
  | e :: es, q, ⟨_, hsub, hadd, _, hrest⟩ => by
      obtain ⟨hm, hs, ha⟩ := qChain_lengths es e.dst hrest
      exact ⟨(length_minStep e.sub e.add (qMinCounts d es) (by omega) (by omega)).trans hm,
        (length_vecAdd e.sub (qSumSub d es) (by omega)).trans hsub,
        (length_vecAdd e.add (qSumAdd d es) (by omega)).trans hadd⟩

theorem qChain_run {b d : Nat} {Q : Type} {InState : Q → List Nat → Nat → Prop} :
    ∀ (es : List (QEdge Q)) (q : Q) (ns : List Nat) (N : Nat),
      QChainSound b d InState es q →
      vecLe (qMinCounts d es) ns →
      InState q ns N →
      (∀ k, k < es.length → ¬ IsPal b (orbit b N k)) ∧
      InState (qEndState es q) (qApplyChain es ns) (orbit b N es.length) ∧
      (qApplyChain es ns).length = d ∧
      vecAdd (qApplyChain es ns) (qSumSub d es) = vecAdd ns (qSumAdd d es)
  | [], q, ns, N, _, hle, hin => by
      have hlen : ns.length = d := by
        have := vecLe_length hle; simp [qMinCounts] at this; omega
      refine ⟨fun k hk => by simp at hk, hin, hlen, ?_⟩
      simp [qApplyChain, qSumSub, qSumAdd]
  | e :: es, q, ns, N, ⟨hsrc, hsub, hadd, hedge, hrest⟩, hle, hin => by
      subst hsrc
      obtain ⟨hm, hs, ha⟩ := qChain_lengths es e.dst hrest
      have hlenMin : (qMinCounts d (e :: es)).length = d :=
        (length_minStep e.sub e.add (qMinCounts d es) (by omega) (by omega)).trans hm
      have hlenNs : ns.length = d := by
        have h1 := vecLe_length hle; omega
      have hsubLe : vecLe e.sub ns :=
        minStep_ge_sub e.sub e.add (qMinCounts d es) ns (by omega) (by omega) hle
      obtain ⟨hnp, hnextIn⟩ := hedge ns N hsubLe hin
      have hnextLe : vecLe (qMinCounts d es) (qApplyEdge ns e) := by
        have hstep : ∀ (s a m xs : List Nat), s.length = a.length → a.length = m.length →
            vecLe (minStep s a m) xs →
            vecLe m (List.zipWith (· + ·) (List.zipWith (· - ·) xs s) a) := by
          intro s a m xs
          induction s generalizing a m xs with
          | nil => cases a <;> cases m <;> cases xs <;> simp [minStep, vecLe]
          | cons u us ih =>
              cases a with
              | nil => intro h; simp at h
              | cons v vs =>
                  cases m with
                  | nil => intro _ h; simp at h
                  | cons w ws =>
                      cases xs with
                      | nil => intro _ _ h; simp [minStep, vecLe] at h
                      | cons x xs =>
                          intro h1 h2 ⟨hx, hr⟩
                          simp only [minStep, vecLe, List.zipWith_cons_cons] at hx ⊢
                          exact ⟨by omega, ih vs ws xs (by simpa using h1) (by simpa using h2) hr⟩
        exact hstep e.sub e.add (qMinCounts d es) ns (by omega) (by omega) hle
      obtain ⟨ihp, ihIn, ihlen, ihbal⟩ := qChain_run es e.dst (qApplyEdge ns e) (step b N) hrest hnextLe hnextIn
      have hbalE : vecAdd (qApplyEdge ns e) e.sub = vecAdd ns e.add :=
        applyEdge_balance e.sub e.add ns (by omega) hsubLe
      have hlenAE : (qApplyEdge ns e).length = d := by
        unfold qApplyEdge; simp [hlenNs, hsub, hadd]
      refine ⟨?_, ?_, ihlen, ?_⟩
      · intro k hk
        cases k with
        | zero => simpa [orbit] using hnp
        | succ k =>
            have hk' : k < es.length := by simpa using hk
            have := ihp k hk'
            rwa [show k + 1 = 1 + k by omega, orbit_add]
      · have hlen' : (e :: es).length = 1 + es.length := by simp; omega
        rw [hlen', orbit_add]
        exact ihIn
      · simp only [qApplyChain, qSumSub, qSumAdd]
        calc vecAdd (qApplyChain es (qApplyEdge ns e)) (vecAdd e.sub (qSumSub d es))
            = vecAdd (qApplyChain es (qApplyEdge ns e)) (vecAdd (qSumSub d es) e.sub) := by
                rw [vecAdd_comm e.sub (qSumSub d es) (by omega)]
          _ = vecAdd (vecAdd (qApplyChain es (qApplyEdge ns e)) (qSumSub d es)) e.sub := by
                rw [← vecAdd_assoc _ _ _ (by omega) (by omega)]
          _ = vecAdd (vecAdd (qApplyEdge ns e) (qSumAdd d es)) e.sub := by rw [ihbal]
          _ = vecAdd (qApplyEdge ns e) (vecAdd (qSumAdd d es) e.sub) := by
                rw [vecAdd_assoc _ _ _ (by omega) (by omega)]
          _ = vecAdd (qApplyEdge ns e) (vecAdd e.sub (qSumAdd d es)) := by
                rw [vecAdd_comm (qSumAdd d es) e.sub (by omega)]
          _ = vecAdd (vecAdd (qApplyEdge ns e) e.sub) (qSumAdd d es) := by
                rw [← vecAdd_assoc _ _ _ (by omega) (by omega)]
          _ = vecAdd (vecAdd ns e.add) (qSumAdd d es) := by rw [hbalE]
          _ = vecAdd ns (vecAdd e.add (qSumAdd d es)) := by
                rw [vecAdd_assoc _ _ _ (by omega) (by omega)]

/-- Quotient VASS soundness theorem: any nonempty closed sound cycle over quotient states `Q`
    with nonnegative net drift in every counter certifies `Lychrel b N` for every `N` belonging
    to `InState q0 ns` with `vecLe (qMinCounts d es) ns`. -/
theorem lychrel_of_quotient_vass {b d : Nat} {Q : Type} (InState : Q → List Nat → Nat → Prop)
    (es : List (QEdge Q)) (q0 : Q)
    (hne : es ≠ [])
    (hsound : QChainSound b d InState es q0)
    (hend : qEndState es q0 = q0)
    (hnonneg : vecLe (qSumSub d es) (qSumAdd d es))
    (ns : List Nat) (hmin : vecLe (qMinCounts d es) ns)
    (N : Nat) (hIn : InState q0 ns N) :
    Lychrel b N := by
  have hlen : 0 < es.length := List.length_pos_iff.mpr hne
  obtain ⟨hm, hs, _⟩ := qChain_lengths es q0 hsound
  have rounds : ∀ q : Nat, ∃ cur, vecLe (qMinCounts d es) cur ∧
      InState q0 cur (orbit b N (q * es.length)) := by
    intro q
    induction q with
    | zero => exact ⟨ns, hmin, by simpa [orbit] using hIn⟩
    | succ q ih =>
        obtain ⟨cur, hcur, hcurIn⟩ := ih
        obtain ⟨_, hnextIn, hlenNext, hbal⟩ := qChain_run es q0 cur (orbit b N (q * es.length)) hsound hcur hcurIn
        have hlenCur : cur.length = d := by
          have h1 := vecLe_length hcur; omega
        have hgrow : vecLe cur (qApplyChain es cur) :=
          vecLe_of_balance cur (qApplyChain es cur) (qSumSub d es) (qSumAdd d es)
            (by omega) (by omega) hbal hnonneg
        refine ⟨qApplyChain es cur, vecLe_trans hcur hgrow, ?_⟩
        rw [Nat.succ_mul, orbit_add]
        rwa [hend] at hnextIn
  intro t
  have hdiv := Nat.div_add_mod t es.length
  obtain ⟨cur, hcur, hcurIn⟩ := rounds (t / es.length)
  have hr : t % es.length < es.length := Nat.mod_lt _ hlen
  obtain ⟨hnp, _⟩ := qChain_run es q0 cur (orbit b N (t / es.length * es.length)) hsound hcur hcurIn
  have := hnp (t % es.length) hr
  rw [← hdiv, Nat.mul_comm, orbit_add]
  exact this

end MultiCounterJunction

#print axioms MultiCounterJunction.transducer_sound
#print axioms MultiCounterJunction.semigroup_power_lift
#print axioms MultiCounterJunction.idempotent_lift
#print axioms MultiCounterJunction.lychrel_of_quotient_vass
