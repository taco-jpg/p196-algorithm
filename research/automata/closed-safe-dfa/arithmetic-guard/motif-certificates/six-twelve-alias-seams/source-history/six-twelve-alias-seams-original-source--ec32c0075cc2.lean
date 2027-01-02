import P196.OriginalMotifCarryBudget
import P196.OriginalMotifWidthBudget

/-!
An exceptional growth seam in a positive full returned singleton6/12 path.
The conclusion retains the literal input/output prefix factorization and
the actual exceptional prefix state. No right cap, true center, complete
edge, or overflow calendar is replaced by a free scalar schedule.

The scalar6/12 frontier-debt paper at commit 6649c913 identifies the alias
coefficients 15 and 3 at paper level. This module proves the full original
returned-path witness. Generic path/finite-cycle adapters are literal
reuse of the separately authored EighteenObstruction source 13ab85e2
(and its credited qualified donors); its eighteen argument is not reused.
The power_snoc adapter is literal qualified PowerReduction reuse.
SOURCE_ONLY_UNCOMPILED.
-/
namespace P196.OriginalMotifSixTwelveAliasSeam

open Agent107.FoldedTransducer
open P196.OriginalForwardImage
open P196.OriginalMotifCertificate
open P196.OriginalMotifPrefixCycle
open P196.OriginalMotifCycleBudget
open P196.OriginalMotifCarryBudget
open P196.OriginalMotifWidthBudget

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private def scalarPort (h q : Nat) : State :=
  if q = 6 then ⟨h, 0, 0, if h = 0 then -1 else 6, true⟩
  else ⟨h, 1, 1, if h = 0 then -1 else 3, true⟩

private theorem path_overflow {s t : State} {xs ys : List Nat}
    (hp : PairPath s xs ys t) :
    t.overflow = s.overflow := by
  induction hp with
  | nil s => rfl
  | @cons s t u q xs ys he ht ih =>
    have hnext := congrArg State.overflow he.2.2.2.2
    change t.overflow = s.overflow at hnext
    exact ih.trans hnext

private theorem path_length {s t : State} {xs ys : List Nat}
    (h : PairPath s xs ys t) : ys.length = xs.length := by
  induction h with
  | nil s => rfl
  | cons he ht ih =>
    simpa only [List.length_cons] using congrArg Nat.succ ih

private theorem path_started {s t : State} {xs ys : List Nat}
    (hp : PairPath s xs ys t) :
    s.started = true → t.started = true := by
  induction hp with
  | nil s =>
    intro hs
    exact hs
  | cons he ht ih =>
    intro _
    apply ih
    have hs := congrArg State.started he.2.2.2.2
    change _ = true at hs
    exact hs

private theorem path_delay_bounds {s t : State} {xs ys : List Nat}
    (hp : PairPath s xs ys t) :
    s.delay.toNat ≤ 9 → (s.overflow = 0 → s.delay = -1) →
    t.delay.toNat ≤ 9 ∧ (t.overflow = 0 → t.delay = -1) := by
  induction hp with
  | nil s =>
    intro hd hz
    exact ⟨hd, hz⟩
  | @cons s t u q xs ys he ht ih =>
    intro _ _
    have hd := congrArg State.delay he.2.2.2.2
    change t.delay =
      (if s.overflow = 0 then -1 else Int.ofNat ((q + t.high) % 10)) at hd
    have hto := congrArg State.overflow he.2.2.2.2
    change t.overflow = s.overflow at hto
    apply ih
    · rw [hd]
      split
      · decide
      · change (q + t.high) % 10 ≤ 9
        omega
    · intro hz
      have hs : s.overflow = 0 := hto.symm.trans hz
      rw [hd, if_pos hs]

private theorem initial_path_bounds {h : Nat} {s : State}
    {xs ys : List Nat} (hp : PairPath (initial h) xs ys s) :
    s.low ≤ 1 ∧ s.delay.toNat ≤ 9 ∧
      (h = 0 → s.delay = -1) ∧ s.overflow = h := by
  obtain ⟨_, _, _, _, hl⟩ :=
    path_charge_budget hp (by exact Nat.zero_le 1)
  have hd : (initial h).delay.toNat ≤ 9 := by
    by_cases hz : h = 0
    · simp only [initial, if_pos hz] <;> decide
    · simp only [initial, if_neg hz] <;> decide
  have hz : (initial h).overflow = 0 → (initial h).delay = -1 := by
    intro hh
    change h = 0 at hh
    change (if h = 0 then (-1 : Int) else 1) = -1
    rw [if_pos hh]
  obtain ⟨hd', hz'⟩ := path_delay_bounds hp hd hz
  have ho := path_overflow hp
  change s.overflow = h at ho
  exact ⟨hl, hd', fun hh => hz' (ho.trans hh), ho⟩

private theorem path_snoc {s u : State} {xs ys : List Nat} {a b : Nat}
    (hp : PairPath s (xs ++ [a]) (ys ++ [b]) u)
    (hlen : xs.length = ys.length) :
    ∃ t : State, PairPath s xs ys t ∧ Transition t a u ∧
      emit t a u.high = b := by
  induction xs generalizing s ys with
  | nil =>
    have hn : ys = [] := List.length_eq_zero.mp (by
      simp only [List.length_nil] at hlen
      omega)
    subst ys
    cases hp with
    | cons he ht =>
      cases ht
      exact ⟨s, PairPath.nil s, he, rfl⟩
  | cons x xs ih =>
    cases ys with
    | nil =>
      simp only [List.length_cons, List.length_nil] at hlen
      omega
    | cons y ys =>
      have hlen' : xs.length = ys.length := by
        simp only [List.length_cons] at hlen
        omega
      cases hp with
      | cons he ht =>
        obtain ⟨v, hp', hf, hem⟩ := ih ht hlen'
        exact ⟨v, PairPath.cons he hp', hf, hem⟩

private theorem path_nil_end {s t : State} {ys : List Nat}
    (hp : PairPath s [] ys t) : t = s := by
  cases hp
  rfl

private theorem last_decompose (xs : List Nat) (hne : xs ≠ []) :
    xs = xs.dropLast ++ [xs.getLastD 0] := by
  have he : xs.getLastD 0 = xs.getLast hne := by
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_getLast hne]
    rfl
  rw [he]
  exact (List.dropLast_concat_getLast hne).symm

private theorem backward_through (p : Nat) (P : Nat → Prop)
    (hstep : ∀ j, j < p → P (j + 1) → P j) :
    ∀ n, n ≤ p → P n → ∀ j, j ≤ n → P j := by
  intro n
  induction n with
  | zero =>
    intro _ hzero j hj
    have hj0 : j = 0 := by omega
    subst j
    exact hzero
  | succ n ih =>
    intro hn hnext j hj
    by_cases hjn : j ≤ n
    · exact ih (by omega) (hstep n (by omega) hnext) j hjn
    · have he : j = n + 1 := by omega
      subst j
      exact hnext

private theorem path_started_nonempty {h : Nat} {s : State}
    {xs ys : List Nat} (hp : PairPath (initial h) xs ys s)
    (hne : xs ≠ []) : s.started = true := by
  cases hp with
  | nil => exact False.elim (hne rfl)
  | cons he ht =>
    apply path_started ht
    have hs := congrArg State.started he.2.2.2.2
    change _ = true at hs
    exact hs

private theorem int_eq_of_toNat_pos {z : Int} {n : Nat}
    (h : z.toNat = n) (hn : 0 < n) : z = Int.ofNat n := by
  cases z with
  | ofNat k =>
    change k = n at h
    exact congrArg Int.ofNat h
  | negSucc k =>
    change 0 = n at h
    omega

private theorem scalar_loop_state {h q : Nat} {s : State}
    {ys : List Nat} (hp : PairPath s [q] ys s)
    (hq : q = 6 ∨ q = 12) (hlow : s.low ≤ 1)
    (hoverflow : s.overflow = h) :
    s = scalarPort h q ∧ ys = [18 - q] := by
  cases hp with
  | cons he ht =>
    cases ht
    have hlo := congrArg State.low he.2.2.2.2
    change s.low = (q + s.low) / 10 at hlo
    have hhi := he.2.2.1
    have hh := he.2.2.2.1
    rcases hq with rfl | rfl
    · have hslo : s.low = 0 := by omega
      have hshi : s.high = 0 := by omega
      have hs : s = scalarPort h 6 := by
        calc
          s = nextState s 6 s.high := he.2.2.2.2
          _ = scalarPort h 6 := by
            simp only [nextState, scalarPort, if_pos rfl,
              hoverflow, hslo, hshi] <;> rfl
      refine ⟨hs, ?_⟩
      rw [hs]
      by_cases hz : h = 0
      · simp only [emit, scalarPort, if_pos rfl, if_pos hz] <;> rfl
      · simp only [emit, scalarPort, if_pos rfl, if_neg hz] <;> rfl
    · have hslo : s.low = 1 := by omega
      have hshi : s.high = 1 := by omega
      have hne : ¬ (12 : Nat) = 6 := by decide
      have hs : s = scalarPort h 12 := by
        calc
          s = nextState s 12 s.high := he.2.2.2.2
          _ = scalarPort h 12 := by
            simp only [nextState, scalarPort, if_neg hne,
              hoverflow, hslo, hshi] <;> rfl
      refine ⟨hs, ?_⟩
      rw [hs]
      by_cases hz : h = 0
      · simp only [emit, scalarPort, if_neg hne, if_pos hz] <;> rfl
      · simp only [emit, scalarPort, if_neg hne, if_neg hz] <;> rfl

private theorem edge_scalar_port {a b : Frame} (e : MotifEdge a b)
    (q : Nat) (hq : q = 6 ∨ q = 12) (hm : a.motif = [q]) :
    e.port = scalarPort e.overflow q := by
  have hb := initial_path_bounds e.prefixPath
  have hp : PairPath e.port [q] e.outMotif e.port := by
    simpa only [hm] using e.loop
  exact (scalar_loop_state hp hq hb.1 hb.2.2.2).1

private theorem edge_scalar_target {a b : Frame} (e : MotifEdge a b)
    (q : Nat) (hq : q = 6 ∨ q = 12) (hm : a.motif = [q]) :
    b.motif = [18 - q] := by
  have hl := edge_motif_length e
  rw [hm] at hl
  change b.motif.length = 1 at hl
  have hnot : (9 : Nat) ∉ a.motif := by
    rw [hm]
    rcases hq with rfl | rfl <;> simp
  have hmass := motif_edge_charge_no_nine e hnot
  cases hb : b.motif with
  | nil =>
    simp only [hb, List.length_nil] at hl
    omega
  | cons r rs =>
    have hrs : rs = [] := List.length_eq_zero.mp (by
      simp only [hb, List.length_cons] at hl
      omega)
    rw [hm, hb, hrs] at hmass
    rcases hq with rfl | rfl
    · change r + 0 + 9 * 0 = 2 * (6 + 0) at hmass
      have hr : r = 12 := by omega
      simp only [hb, hrs, hr]
    · change r + 0 + 9 * 2 = 2 * (12 + 0) at hmass
      have hr : r = 6 := by omega
      simp only [hb, hrs, hr]

private theorem predecessor_input_scalar {h q r : Nat} {s : State}
    (he : Transition s r (scalarPort h q))
    (hq : q = 6 ∨ q = 12) (hl : s.low ≤ 1)
    (ho : s.overflow = h)
    (hcase : h = 1 ∨ emit s r (scalarPort h q).high = 18 - q) :
    r = q := by
  have hr := he.1
  have hlo := congrArg State.low he.2.2.2.2
  have hd := congrArg State.delay he.2.2.2.2
  rcases hq with rfl | rfl
  · change 0 = (r + s.low) / 10 at hlo
    by_cases hz : h = 0
    · have hem : emit s r (scalarPort h 6).high = 12 := by
        rcases hcase with hh | hh
        · omega
        · exact hh
      change (if s.overflow = 0 then (r + s.low) % 10 + r % 10
        else (r + s.low) % 10 + s.delay.toNat) = 12 at hem
      rw [ho, if_pos hz] at hem
      omega
    · change (if h = 0 then (-1 : Int) else 6) =
        (if s.overflow = 0 then -1 else Int.ofNat (r % 10)) at hd
      simp only [ho, if_neg hz] at hd
      have hn := congrArg Int.toNat hd
      change 6 = r % 10 at hn
      omega
  · change 1 = (r + s.low) / 10 at hlo
    by_cases hz : h = 0
    · have hem : emit s r (scalarPort h 12).high = 6 := by
        rcases hcase with hh | hh
        · omega
        · exact hh
      change (if s.overflow = 0 then
        (r + s.low) % 10 + (r + 1) % 10
        else (r + s.low) % 10 + s.delay.toNat) = 6 at hem
      rw [ho, if_pos hz] at hem
      omega
    · change (if h = 0 then (-1 : Int) else 3) =
        (if s.overflow = 0 then -1 else Int.ofNat ((r + 1) % 10)) at hd
      simp only [ho, if_neg hz] at hd
      have hn := congrArg Int.toNat hd
      change 3 = (r + 1) % 10 at hn
      omega

private theorem prefix_last_scalar {h q r z : Nat}
    {xs ys : List Nat}
    (hp : PairPath (initial h) (xs ++ [r]) (ys ++ [z]) (scalarPort h q))
    (hq : q = 6 ∨ q = 12) (hcase : h = 1 ∨ z = 18 - q) :
    r = q := by
  have hlen : xs.length = ys.length := by
    have hh := path_length hp
    simp only [List.length_append, List.length_cons, List.length_nil] at hh
    omega
  obtain ⟨v, hv, he, hem⟩ := path_snoc hp hlen
  have hb := initial_path_bounds hv
  apply predecessor_input_scalar he hq hb.1 hb.2.2.2
  rcases hcase with hh | hh
  · exact Or.inl hh
  · exact Or.inr (hem.trans hh)

private theorem growth_matching_prefix_nonempty {q : Nat}
    {xs ys : List Nat} {s : State}
    (hp : PairPath (initial 1) xs ys s)
    (he : Transition s q (scalarPort 1 q))
    (hem : emit s q (scalarPort 1 q).high = 18 - q)
    (hq : q = 6 ∨ q = 12) : xs ≠ [] := by
  intro hn
  rw [hn] at hp
  have hs := path_nil_end hp
  rw [hs] at he hem
  rcases hq with rfl | rfl
  · have hh : ¬ Transition (initial 1) 6 (scalarPort 1 6) := by decide
    exact hh he
  · have hh : emit (initial 1) 12 (scalarPort 1 12).high ≠ 6 := by decide
    exact hh hem

private theorem predecessor_scalar_state {h q : Nat} {s : State}
    {xs ys : List Nat} (hp : PairPath (initial h) xs ys s)
    (hne : xs ≠ []) (hbound : h ≤ 1)
    (he : Transition s q (scalarPort h q))
    (hem : emit s q (scalarPort h q).high = 18 - q)
    (hq : q = 6 ∨ q = 12) :
    s = scalarPort h q ∨
      (h = 1 ∧ ((q = 6 ∧ s = (⟨1,1,0,5,true⟩ : State)) ∨
        (q = 12 ∧ s = (⟨1,0,1,4,true⟩ : State)))) := by
  have hb := initial_path_bounds hp
  have hl := hb.1
  have hd := hb.2.1
  have ho := hb.2.2.2
  have hstarted := path_started_nonempty hp hne
  have hh := he.2.2.2.1
  rcases hq with rfl | rfl
  · have hhigh : s.high = 0 := by
      change (6 + 0) / 10 = s.high at hh
      omega
    change (if s.overflow = 0 then (6 + s.low) % 10 + 6 % 10
      else (6 + s.low) % 10 + s.delay.toNat) = 12 at hem
    by_cases hz : h = 0
    · have hlow : s.low = 0 := by
        rw [ho, if_pos hz] at hem
        omega
      have hdelay := hb.2.2.1 hz
      left
      change s = ⟨h,0,0,if h = 0 then -1 else 6,true⟩
      rw [if_pos hz]
      have hs : s = ⟨s.overflow,s.low,s.high,s.delay,s.started⟩ := rfl
      rw [ho, hlow, hhigh, hdelay, hstarted] at hs
      exact hs
    · have hone : h = 1 := by omega
      rw [ho, if_neg hz] at hem
      by_cases hlow : s.low = 0
      · have hn : s.delay.toNat = 6 := by omega
        have hdelay := int_eq_of_toNat_pos hn (by decide : 0 < 6)
        left
        change s = ⟨h,0,0,if h = 0 then -1 else 6,true⟩
        rw [if_neg hz]
        have hs : s = ⟨s.overflow,s.low,s.high,s.delay,s.started⟩ := rfl
        rw [ho, hlow, hhigh, hdelay, hstarted] at hs
        exact hs
      · have hlow' : s.low = 1 := by omega
        have hn : s.delay.toNat = 5 := by omega
        have hdelay := int_eq_of_toNat_pos hn (by decide : 0 < 5)
        right
        refine ⟨hone, Or.inl ⟨rfl, ?_⟩⟩
        have hs : s = ⟨s.overflow,s.low,s.high,s.delay,s.started⟩ := rfl
        rw [ho, hone, hlow', hhigh, hdelay, hstarted] at hs
        exact hs
  · have hhigh : s.high = 1 := by
      change (12 + 1) / 10 = s.high at hh
      omega
    change (if s.overflow = 0 then
      (12 + s.low) % 10 + (12 + 1) % 10
      else (12 + s.low) % 10 + s.delay.toNat) = 6 at hem
    by_cases hz : h = 0
    · have hlow : s.low = 1 := by
        rw [ho, if_pos hz] at hem
        omega
      have hdelay := hb.2.2.1 hz
      left
      change s = ⟨h,1,1,if h = 0 then -1 else 3,true⟩
      rw [if_pos hz]
      have hs : s = ⟨s.overflow,s.low,s.high,s.delay,s.started⟩ := rfl
      rw [ho, hlow, hhigh, hdelay, hstarted] at hs
      exact hs
    · have hone : h = 1 := by omega
      rw [ho, if_neg hz] at hem
      by_cases hlow : s.low = 1
      · have hn : s.delay.toNat = 3 := by omega
        have hdelay := int_eq_of_toNat_pos hn (by decide : 0 < 3)
        left
        change s = ⟨h,1,1,if h = 0 then -1 else 3,true⟩
        rw [if_neg hz]
        have hs : s = ⟨s.overflow,s.low,s.high,s.delay,s.started⟩ := rfl
        rw [ho, hlow, hhigh, hdelay, hstarted] at hs
        exact hs
      · have hlow' : s.low = 0 := by omega
        have hn : s.delay.toNat = 4 := by omega
        have hdelay := int_eq_of_toNat_pos hn (by decide : 0 < 4)
        right
        refine ⟨hone, Or.inr ⟨rfl, ?_⟩⟩
        have hs : s = ⟨s.overflow,s.low,s.high,s.delay,s.started⟩ := rfl
        rw [ho, hone, hlow', hhigh, hdelay, hstarted] at hs
        exact hs

private theorem exceptional_prefix_tail {xs ys : List Nat} {s : State}
    (hp : PairPath (initial 1) xs ys s)
    (hs : s = (⟨1,1,0,5,true⟩ : State) ∨
      s = (⟨1,0,1,4,true⟩ : State)) :
    ∃ A : List Nat,
      (s = (⟨1,1,0,5,true⟩ : State) ∧ xs = A ++ [15]) ∨
      (s = (⟨1,0,1,4,true⟩ : State) ∧ xs = A ++ [3]) := by
  have hne : xs ≠ [] := by
    intro hn
    rw [hn] at hp
    have hh := path_nil_end hp
    have ht := congrArg State.started hh
    rcases hs with hs | hs <;> rw [hs] at ht <;> cases ht
  have hyne : ys ≠ [] := by
    have hl := path_length hp
    intro hn
    rw [hn] at hl
    have hx := List.length_pos_iff.mpr hne
    simp only [List.length_nil] at hl
    omega
  have hx := last_decompose xs hne
  have hy := last_decompose ys hyne
  have hp' := hp
  rw [hx, hy] at hp'
  have hlen : xs.dropLast.length = ys.dropLast.length := by
    have hl := path_length hp
    simp only [List.length_dropLast]
    omega
  obtain ⟨v, hv, he, _⟩ := path_snoc hp' hlen
  have hb := initial_path_bounds hv
  have hr := he.1
  rcases hs with hs | hs
  · rw [hs] at he
    have hlo := congrArg State.low he.2.2.2.2
    change 1 = (xs.getLastD 0 + v.low) / 10 at hlo
    have hd := congrArg State.delay he.2.2.2.2
    change (5 : Int) = (if v.overflow = 0 then -1
      else Int.ofNat (xs.getLastD 0 % 10)) at hd
    rw [hb.2.2.2, if_neg (by decide : ¬ (1 : Nat) = 0)] at hd
    have hn := congrArg Int.toNat hd
    change 5 = xs.getLastD 0 % 10 at hn
    have hlast : xs.getLastD 0 = 15 := by
      have hl := hb.1
      omega
    exact ⟨xs.dropLast, Or.inl ⟨hs, by simpa only [hlast] using hx⟩⟩
  · rw [hs] at he
    have hlo := congrArg State.low he.2.2.2.2
    change 0 = (xs.getLastD 0 + v.low) / 10 at hlo
    have hd := congrArg State.delay he.2.2.2.2
    change (4 : Int) = (if v.overflow = 0 then -1
      else Int.ofNat ((xs.getLastD 0 + 1) % 10)) at hd
    rw [hb.2.2.2, if_neg (by decide : ¬ (1 : Nat) = 0)] at hd
    have hn := congrArg Int.toNat hd
    change 4 = (xs.getLastD 0 + 1) % 10 at hn
    have hlast : xs.getLastD 0 = 3 := by
      have hl := hb.1
      omega
    exact ⟨xs.dropLast, Or.inr ⟨hs, by simpa only [hlast] using hx⟩⟩

private def aliasWitness (h q : Nat) (xs ys : List Nat) : Prop :=
  h = 1 ∧ ∃ A Y : List Nat, ∃ k : Nat, 0 < k ∧
    ((q = 6 ∧ xs = (A ++ [15]) ++ motifPower [6] k ∧
        ys = Y ++ motifPower [12] k ∧
        PairPath (initial 1) (A ++ [15]) Y
          (⟨1,1,0,5,true⟩ : State)) ∨
     (q = 12 ∧ xs = (A ++ [3]) ++ motifPower [12] k ∧
        ys = Y ++ motifPower [6] k ∧
        PairPath (initial 1) (A ++ [3]) Y
          (⟨1,0,1,4,true⟩ : State)))

private theorem prefix_strip_or_alias {h q : Nat} {xs ys : List Nat}
    (hp : PairPath (initial h) (xs ++ [q]) (ys ++ [18 - q])
      (scalarPort h q))
    (hne : xs ≠ []) (hbound : h ≤ 1) (hq : q = 6 ∨ q = 12) :
    PairPath (initial h) xs ys (scalarPort h q) ∨
      aliasWitness h q (xs ++ [q]) (ys ++ [18 - q]) := by
  have hlen : xs.length = ys.length := by
    have hh := path_length hp
    simp only [List.length_append, List.length_cons, List.length_nil] at hh
    omega
  obtain ⟨v, hv, he, hem⟩ := path_snoc hp hlen
  rcases predecessor_scalar_state hv hne hbound he hem hq with hs | hs
  · left
    rw [hs] at hv
    exact hv
  · obtain ⟨hone, hs⟩ := hs
    subst h
    right
    rcases hs with ⟨hq6, hv6⟩ | ⟨hq12, hv12⟩
    · subst q
      obtain ⟨A, hA⟩ := exceptional_prefix_tail hv (Or.inl hv6)
      have hxs : xs = A ++ [15] := by
        rcases hA with ⟨_, hh⟩ | ⟨hh, _⟩
        · exact hh
        · have hb := congrArg State.low (hv6.symm.trans hh)
          change (1 : Nat) = 0 at hb
          omega
      rw [hxs, hv6] at hv
      refine ⟨rfl, A, ys, 1, by decide, Or.inl ⟨rfl, ?_, ?_, hv⟩⟩
      · simpa only [motifPower, List.append_nil] using
          congrArg (fun z : List Nat => z ++ [6]) hxs
      · rfl
    · subst q
      obtain ⟨A, hA⟩ := exceptional_prefix_tail hv (Or.inr hv12)
      have hxs : xs = A ++ [3] := by
        rcases hA with ⟨hh, _⟩ | ⟨_, hh⟩
        · have hb := congrArg State.low (hv12.symm.trans hh)
          change (0 : Nat) = 1 at hb
          omega
        · exact hh
      rw [hxs, hv12] at hv
      refine ⟨rfl, A, ys, 1, by decide, Or.inr ⟨rfl, ?_, ?_, hv⟩⟩
      · simpa only [motifPower, List.append_nil] using
          congrArg (fun z : List Nat => z ++ [12]) hxs
      · rfl

private theorem power_snoc (B : List Nat) (n : Nat) :
    motifPower B (n+1) = motifPower B n ++ B := by
  induction n with
  | zero => simp [motifPower]
  | succ n ih =>
    change B ++ motifPower B (n+1) = (B ++ motifPower B n) ++ B
    rw [ih, List.append_assoc]

private theorem alias_append (h q : Nat) (xs ys : List Nat)
    (ha : aliasWitness h q xs ys) :
    aliasWitness h q (xs ++ [q]) (ys ++ [18 - q]) := by
  obtain ⟨hone, A, Y, k, hk, ha⟩ := ha
  refine ⟨hone, A, Y, k + 1, by omega, ?_⟩
  rcases ha with ⟨hq, hx, hy, hp⟩ | ⟨hq, hx, hy, hp⟩
  · subst q
    refine Or.inl ⟨rfl, ?_, ?_, hp⟩
    · rw [hx, power_snoc, List.append_assoc]
    · change ys ++ [12] = Y ++ motifPower [12] (k + 1)
      rw [hy, power_snoc, List.append_assoc]
  · subst q
    refine Or.inr ⟨rfl, ?_, ?_, hp⟩
    · rw [hx, power_snoc, List.append_assoc]
    · change ys ++ [6] = Y ++ motifPower [6] (k + 1)
      rw [hy, power_snoc, List.append_assoc]

private theorem prefix_cycle_alias (L : Nat) :
    ∀ (p : Nat) (q h : Nat → Nat) (xs : Nat → List Nat),
      (∀ j, j ≤ p → q j = 6 ∨ q j = 12) →
      (∀ j, j < p → q (j + 1) = 18 - q j) →
      q p = q 0 →
      (∀ j, j < p → h j ≤ 1) →
      (∀ j, j < p → PairPath (initial (h j)) (xs j) (xs (j + 1))
        (scalarPort (h j) (q j))) →
      xs p = xs 0 →
      (∀ j, j ≤ p → (xs j).length = L) →
      (∃ j, j < p ∧ h j = 1) →
      ∃ j, j < p ∧ aliasWitness (h j) (q j) (xs j) (xs (j + 1)) := by
  classical
  induction L using Nat.strongRecOn with
  | ind L ih =>
    intro p q h xs hq hnext hqreturn hh hpath hreturn hlen hgrowth
    by_cases halias : ∃ j, j < p ∧
        aliasWitness (h j) (q j) (xs j) (xs (j + 1))
    · exact halias
    · obtain ⟨g, hg, hgone⟩ := hgrowth
      have hp : 0 < p := by omega
      have hne : ∀ j, j < p → xs j ≠ [] := by
        intro j hj hn
        have hs := hpath j hj
        rw [hn] at hs
        have he := path_nil_end hs
        have ht := congrArg State.started he
        rcases hq j (by omega) with h6 | h12
        · rw [h6] at ht
          change true = false at ht
          cases ht
        · rw [h12] at ht
          change true = false at ht
          cases ht
      have hL : 0 < L := by
        have hn := List.length_pos_iff.mpr (hne 0 hp)
        rw [hlen 0 (by omega)] at hn
        exact hn
      have hallne : ∀ j, j ≤ p → xs j ≠ [] := by
        intro j hj
        apply List.length_pos_iff.mp
        rw [hlen j hj]
        exact hL
      let r : Nat → Nat := fun j => (xs j).getLastD 0
      have hdecomp : ∀ j, j ≤ p →
          xs j = (xs j).dropLast ++ [r j] := by
        intro j hj
        exact last_decompose _ (hallne j hj)
      have hlast : ∀ j, j < p →
          h j = 1 ∨ r (j + 1) = q (j + 1) → r j = q j := by
        intro j hj hcase
        have hs := hpath j hj
        rw [hdecomp j (by omega), hdecomp (j + 1) (by omega)] at hs
        apply prefix_last_scalar hs (hq j (by omega))
        rcases hcase with hgrow | hr
        · exact Or.inl hgrow
        · exact Or.inr (hr.trans (hnext j hj))
      have hback : ∀ j, j < p →
          r (j + 1) = q (j + 1) → r j = q j := by
        intro j hj hr
        exact hlast j hj (Or.inr hr)
      have hfirst : r 0 = q 0 :=
        backward_through p (fun j => r j = q j) hback
          g (by omega) (hlast g hg (Or.inl hgone)) 0 (Nat.zero_le g)
      have hfinal : r p = q p := by
        change (xs p).getLastD 0 = q p
        rw [hreturn, hqreturn]
        exact hfirst
      have hmatched : ∀ j, j ≤ p → r j = q j :=
        backward_through p (fun j => r j = q j) hback
          p (Nat.le_refl p) hfinal
      have hcut : ∀ j, j ≤ p →
          xs j = (xs j).dropLast ++ [q j] := by
        intro j hj
        simpa only [hmatched j hj] using hdecomp j hj
      have hshortg : (xs g).dropLast ≠ [] := by
        have hs := hpath g hg
        rw [hcut g (by omega), hcut (g + 1) (by omega),
          hnext g hg, hgone] at hs
        have heq : (xs g).dropLast.length = (xs (g + 1)).dropLast.length := by
          simp only [List.length_dropLast, hlen g (by omega),
            hlen (g + 1) (by omega)]
        obtain ⟨v, hv, he, hem⟩ := path_snoc hs heq
        exact growth_matching_prefix_nonempty hv he hem (hq g (by omega))
      have hLtwo : 2 ≤ L := by
        have hz := List.length_pos_iff.mpr hshortg
        rw [List.length_dropLast, hlen g (by omega)] at hz
        omega
      let xs' : Nat → List Nat := fun j => (xs j).dropLast
      have hshort : ∀ j, j ≤ p → xs' j ≠ [] := by
        intro j hj
        apply List.length_pos_iff.mp
        change 0 < (xs j).dropLast.length
        rw [List.length_dropLast, hlen j hj]
        omega
      have hpath' : ∀ j, j < p →
          PairPath (initial (h j)) (xs' j) (xs' (j + 1))
            (scalarPort (h j) (q j)) := by
        intro j hj
        have hs := hpath j hj
        rw [hcut j (by omega), hcut (j + 1) (by omega), hnext j hj] at hs
        rcases prefix_strip_or_alias hs (hshort j (by omega))
          (hh j hj) (hq j (by omega)) with hs' | ha
        · exact hs'
        · exfalso
          apply halias
          refine ⟨j, hj, ?_⟩
          rw [hcut j (by omega), hcut (j + 1) (by omega), hnext j hj]
          exact ha
      have hreturn' : xs' p = xs' 0 := congrArg List.dropLast hreturn
      have hlen' : ∀ j, j ≤ p → (xs' j).length = L - 1 := by
        intro j hj
        change (xs j).dropLast.length = L - 1
        rw [List.length_dropLast, hlen j hj]
      obtain ⟨j, hj, ha⟩ := ih (L - 1) (by omega)
        p q h xs' hq hnext hqreturn hh hpath' hreturn' hlen'
          ⟨g, hg, hgone⟩
      refine ⟨j, hj, ?_⟩
      rw [hcut j (by omega), hcut (j + 1) (by omega), hnext j hj]
      exact alias_append (h j) (q j) (xs' j) (xs' (j + 1)) ha

private def targetEdge {a b c : Frame} (e : MotifEdge a b)
    (h : b = c) : MotifEdge a c := h ▸ e

private theorem targetEdge_overflow {a b c : Frame}
    (e : MotifEdge a b) (h : b = c) :
    (targetEdge e h).overflow = e.overflow := by
  cases h
  rfl

private def cycleNext (t : Nat) (ht : 0 < t) (j : Fin t) : Fin t :=
  if hj : j.val + 1 < t then ⟨j.val + 1, hj⟩ else ⟨0, ht⟩

private theorem cycle_target_eq (t : Nat) (ht : 0 < t)
    (f : Nat → Frame) (hreturn : f t = f 0) (j : Fin t) :
    f (j.val + 1) = f (cycleNext t ht j).val := by
  by_cases hj : j.val + 1 < t
  · simp only [cycleNext, dif_pos hj]
  · have hlast : j.val + 1 = t := by
      have hb := j.isLt
      omega
    simpa only [cycleNext, dif_neg hj, hlast, dif_neg (Nat.lt_irrefl t)]
      using hreturn

/- The finite-cycle carrier is the existing PrimitiveTwo/Eighteen adapter,
with its final target equality made explicit to expose the unchanged
overflow field. The two phase-index proofs below remain literal. -/
private def cycleDynamics
    (t : Nat) (ht : 0 < t) (f : Nat → Frame)
    (e : ∀ j, j < t → MotifEdge (f j) (f (j + 1)))
    (hreturn : f t = f 0) : MotifDynamics t where
  frame := fun j => f j.val
  next := cycleNext t ht
  edge := fun j => targetEdge (e j.val j.isLt)
    (cycle_target_eq t ht f hreturn j)

private theorem cycle_edge_overflow
    (t : Nat) (ht : 0 < t) (f : Nat → Frame)
    (e : ∀ j, j < t → MotifEdge (f j) (f (j + 1)))
    (hreturn : f t = f 0) (j : Fin t) :
    ((cycleDynamics t ht f e hreturn).edge j).overflow =
      (e j.val j.isLt).overflow :=
  targetEdge_overflow (e j.val j.isLt)
    (cycle_target_eq t ht f hreturn j)

private theorem cycle_phase_at
    (t : Nat) (ht : 0 < t) (f : Nat → Frame)
    (e : ∀ j, j < t → MotifEdge (f j) (f (j + 1)))
    (hreturn : f t = f 0) (j : Nat) (hj : j < t) :
    (certificateState (cycleDynamics t ht f e hreturn)
      ⟨0, ht⟩ 2 j).1 = ⟨j, hj⟩ := by
  revert hj
  induction j with
  | zero =>
    intro hj
    apply Fin.ext
    rfl
  | succ j ih =>
    intro hj
    have hj0 : j < t := by omega
    have hs := ih hj0
    change (cycleDynamics t ht f e hreturn).next
      (certificateState (cycleDynamics t ht f e hreturn) ⟨0, ht⟩ 2 j).1 =
        ⟨j + 1, hj⟩
    rw [hs]
    change (if h : j + 1 < t then (⟨j + 1, h⟩ : Fin t) else ⟨0, ht⟩) =
      ⟨j + 1, hj⟩
    rw [dif_pos hj]

private theorem cycle_phase_return
    (t : Nat) (ht : 0 < t) (f : Nat → Frame)
    (e : ∀ j, j < t → MotifEdge (f j) (f (j + 1)))
    (hreturn : f t = f 0) :
    (certificateState (cycleDynamics t ht f e hreturn)
      ⟨0, ht⟩ 2 t).1 = ⟨0, ht⟩ := by
  have hlast : t - 1 + 1 = t := by omega
  have hb : t - 1 < t := by omega
  have hs := cycle_phase_at t ht f e hreturn (t - 1) hb
  calc
    (certificateState (cycleDynamics t ht f e hreturn) ⟨0, ht⟩ 2 t).1 =
        (certificateState (cycleDynamics t ht f e hreturn)
          ⟨0, ht⟩ 2 ((t - 1) + 1)).1 := by rw [hlast]
    _ = (cycleDynamics t ht f e hreturn).next ⟨t - 1, hb⟩ := by
      change (cycleDynamics t ht f e hreturn).next
        (certificateState (cycleDynamics t ht f e hreturn)
          ⟨0, ht⟩ 2 (t - 1)).1 = _
      rw [hs]
    _ = ⟨0, ht⟩ := by
      change (if h : t - 1 + 1 < t then
          (⟨t - 1 + 1, h⟩ : Fin t) else ⟨0, ht⟩) = ⟨0, ht⟩
      rw [dif_neg (by omega : ¬ t - 1 + 1 < t)]

private theorem edge_terminal_zero {a b : Frame} (e : MotifEdge a b)
    (he : e.overflow = 0) :
    (terminalExtra e.finish a.center).toList.length = 0 := by
  have hp := path_overflow e.prefixPath
  change e.port.overflow = e.overflow at hp
  have hs := path_overflow e.suffix
  have hz : e.finish.overflow = 0 := hs.trans (hp.trans he)
  simp only [terminalExtra, hz, if_pos rfl, ite_true, Option.toList, List.length_nil]

private theorem returned_path_growth
    (p : Nat) (hp : 0 < p) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j + 1)))
    (hreturn : f p = f 0) :
    ∃ j, ∃ hj : j < p, (e j hj).overflow = 1 := by
  classical
  apply Classical.byContradiction
  intro hn
  have hz : ∀ j (hj : j < p), (e j hj).overflow = 0 := by
    intro j hj
    have hb := (e j hj).start_valid
    by_cases he : (e j hj).overflow = 0
    · exact he
    · exact False.elim (hn ⟨j, hj, by omega⟩)
  let C := cycleDynamics p hp f e hreturn
  let i : Fin p := ⟨0, hp⟩
  have hphase : (certificateState C i 2 p).1 = i :=
    cycle_phase_return p hp f e hreturn
  let x : Nat → Nat := fun j =>
    (terminalExtra (C.edge (certificateState C i 2 j).1).finish
      (C.frame (certificateState C i 2 j).1).center).toList.length
  have hpositive := (motif_phase_terminal_frequency C i p hp hphase x
    (fun _ _ => rfl)).1
  have hx : ∀ j, j < p → x j = 0 := by
    intro j hj
    let s := (certificateState C i 2 j).1
    have ho : (C.edge s).overflow = 0 :=
      (cycle_edge_overflow p hp f e hreturn s).trans (hz s.val s.isLt)
    exact edge_terminal_zero (C.edge s) ho
  have hsum : ∀ n, n ≤ p → budgetSum x n = 0 := by
    intro n
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih =>
      intro hn
      rw [budgetSum, ih (by omega), hx n (by omega)]
  have hzero := hsum p (Nat.le_refl p)
  omega

/-- A positive complete returned singleton6/12 path must expose an
exceptional growth seam. The suffix consists of a genuine preceding
15 followed by positive copies of 6, or a genuine preceding 3 followed
by positive copies of 12. The output cap has the matching alternating
suffix, and the exact exceptional prefix state is exhibited.
No right-cap bound, fixed calendar, safety or actual196 premise is used. -/
theorem returned_six_twelve_growth_alias
    (p : Nat) (hp : 0 < p) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j + 1)))
    (hreturn : f p = f 0)
    (hinitial : (f 0).motif = [6] ∨ (f 0).motif = [12]) :
    (∀ j, j ≤ p → (f j).motif = [6] ∨ (f j).motif = [12]) ∧
    ∃ j, ∃ hj : j < p, ∃ A Y : List Nat, ∃ k : Nat,
      0 < k ∧ (e j hj).overflow = 1 ∧
      (((f j).motif = [6] ∧ (f (j + 1)).motif = [12] ∧
          (f j).left = (A ++ [15]) ++ motifPower [6] k ∧
          (f (j + 1)).left = Y ++ motifPower [12] k ∧
          PairPath (initial 1) (A ++ [15]) Y
            (⟨1,1,0,5,true⟩ : State)) ∨
       ((f j).motif = [12] ∧ (f (j + 1)).motif = [6] ∧
          (f j).left = (A ++ [3]) ++ motifPower [12] k ∧
          (f (j + 1)).left = Y ++ motifPower [6] k ∧
          PairPath (initial 1) (A ++ [3]) Y
            (⟨1,0,1,4,true⟩ : State))) := by
  classical
  have hm : ∀ j, j ≤ p →
      (f j).motif = [6] ∨ (f j).motif = [12] := by
    intro j
    induction j with
    | zero => exact fun _ => hinitial
    | succ j ih =>
      intro hj
      rcases ih (by omega) with h6 | h12
      · exact Or.inr (edge_scalar_target (e j (by omega))
          6 (Or.inl rfl) h6)
      · exact Or.inl (edge_scalar_target (e j (by omega))
          12 (Or.inr rfl) h12)
  let q : Nat → Nat := fun j => (f j).motif.getD 0 0
  let h : Nat → Nat := fun j => if hj : j < p then (e j hj).overflow else 0
  let xs : Nat → List Nat := fun j => (f j).left
  have hq : ∀ j, j ≤ p → q j = 6 ∨ q j = 12 := by
    intro j hj
    change (f j).motif.getD 0 0 = 6 ∨ (f j).motif.getD 0 0 = 12
    rcases hm j hj with hh | hh
    · rw [hh]
      exact Or.inl rfl
    · rw [hh]
      exact Or.inr rfl
  have hmq : ∀ j, j ≤ p → (f j).motif = [q j] := by
    intro j hj
    change (f j).motif = [(f j).motif.getD 0 0]
    rcases hm j hj with hh | hh <;> rw [hh] <;> rfl
  have hnext : ∀ j, j < p → q (j + 1) = 18 - q j := by
    intro j hj
    have hs := edge_scalar_target (e j hj) (q j)
      (hq j (by omega)) (hmq j (by omega))
    have he := congrArg (fun B : List Nat => B.getD 0 0) hs
    exact he
  have hqreturn : q p = q 0 :=
    congrArg (fun a : Frame => a.motif.getD 0 0) hreturn
  have hh : ∀ j, j < p → h j ≤ 1 := by
    intro j hj
    simpa only [h, dif_pos hj] using (e j hj).start_valid
  have hpath : ∀ j, j < p →
      PairPath (initial (h j)) (xs j) (xs (j + 1))
        (scalarPort (h j) (q j)) := by
    intro j hj
    have hr := returning_cycle_rigid_left p f e hreturn j hj
    have hnonempty : (f (j + 1)).motif ≠ [] := by
      rw [hmq (j + 1) (by omega)]
      intro hnil
      cases hnil
    have hout := (e j hj).left_layout
    rw [hr.2.2.1 hnonempty, hr.2.1] at hout
    simp only [motifPower, List.append_nil] at hout
    have hs := (e j hj).prefixPath
    rw [hout, edge_scalar_port (e j hj) (q j)
      (hq j (by omega)) (hmq j (by omega))] at hs
    simpa only [h, dif_pos hj, xs] using hs
  have hxreturn : xs p = xs 0 := congrArg Frame.left hreturn
  have hlen : ∀ j, j ≤ p → (xs j).length = (f 0).left.length := by
    intro j
    induction j with
    | zero => exact fun _ => rfl
    | succ j ih =>
      intro hj
      exact (returning_cycle_rigid_left p f e hreturn j
        (by omega)).1.trans (ih (by omega))
  obtain ⟨g, hg, hgone⟩ := returned_path_growth p hp f e hreturn
  have hgrowth : ∃ j, j < p ∧ h j = 1 := by
    refine ⟨g, hg, ?_⟩
    simpa only [h, dif_pos hg] using hgone
  obtain ⟨j, hj, ha⟩ := prefix_cycle_alias (f 0).left.length
    p q h xs hq hnext hqreturn hh hpath hxreturn hlen hgrowth
  obtain ⟨hone, A, Y, k, hk, ha⟩ := ha
  have ho : (e j hj).overflow = 1 := by
    simpa only [h, dif_pos hj] using hone
  refine ⟨hm, j, hj, A, Y, k, hk, ho, ?_⟩
  rcases ha with ⟨h6, hx, hy, hs⟩ | ⟨h12, hx, hy, hs⟩
  · have hin : (f j).motif = [6] := by
      simpa only [h6] using hmq j (by omega)
    have hout := edge_scalar_target (e j hj) 6 (Or.inl rfl) hin
    exact Or.inl ⟨hin, hout, hx, hy, hs⟩
  · have hin : (f j).motif = [12] := by
      simpa only [h12] using hmq j (by omega)
    have hout := edge_scalar_target (e j hj) 12 (Or.inr rfl) hin
    exact Or.inr ⟨hin, hout, hx, hy, hs⟩

#print axioms P196.OriginalMotifSixTwelveAliasSeam.returned_six_twelve_growth_alias

end P196.OriginalMotifSixTwelveAliasSeam
