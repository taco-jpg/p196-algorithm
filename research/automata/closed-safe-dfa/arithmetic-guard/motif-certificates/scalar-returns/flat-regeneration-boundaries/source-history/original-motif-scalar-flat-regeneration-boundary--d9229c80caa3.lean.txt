import P196.OriginalMotifSixTwelveAliasPredecessors

/-!
Two additional flat predecessors at a scalar growth frontier.

The qualified two-flat matching theorem already gives 8 -> 17 -> 15
or 10 -> 1 -> 3 before a growth seam. This module addresses only the
preceding two flat clocks: they force 6 -> 13 -> 8 or 12 -> 5 -> 10.
The earlier input therefore has one additional literal scalar copy.

Every complete-edge statement retains the actual Frames, both supplied
edges, and the literal output-left alignment. Right caps and true centers
are unrestricted. No return existence, no mod-9 reset, no bound on later
alias regeneration, and no actual196 exclusion is asserted.

All generic and scalar private adapters are literal qualified
OriginalMotifSixTwelveAliasPredecessors e48bde8 reuse.
No finite grid or compiler invocation is used. SOURCE_ONLY_UNCOMPILED.
-/
namespace P196.OriginalMotifScalarFlatRegenerationBoundary

open Agent107.FoldedTransducer
open P196.OriginalForwardImage
open P196.OriginalMotifCertificate
open P196.OriginalMotifCycleBudget
open P196.OriginalMotifCarryBudget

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
      · simp only [emit, scalarPort, if_pos rfl, ite_true, if_pos hz] <;> rfl
      · simp only [emit, scalarPort, if_pos rfl, ite_true, if_neg hz] <;> rfl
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

private theorem power_snoc (B : List Nat) (n : Nat) :
    motifPower B (n+1) = motifPower B n ++ B := by
  induction n with
  | zero => simp [motifPower]
  | succ n ih =>
    change B ++ motifPower B (n+1) = (B ++ motifPower B n) ++ B
    rw [ih, List.append_assoc]

private theorem path_output_snoc {s t : State} {xs ys : List Nat} {z : Nat}
    (hp : PairPath s xs (ys ++ [z]) t) :
    ∃ A : List Nat, ∃ r : Nat, ∃ u : State,
      xs = A ++ [r] ∧ PairPath s A ys u ∧
      Transition u r t ∧ emit u r t.high = z := by
  have hlen := path_length hp
  have hne : xs ≠ [] := by
    intro hn
    rw [hn] at hlen
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen
    omega
  have hx := last_decompose xs hne
  have hp' := hp
  rw [hx] at hp'
  have hl : xs.dropLast.length = ys.length := by
    simp only [List.length_dropLast]
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen
    omega
  obtain ⟨u, hu, he, hem⟩ := path_snoc hp' hl
  exact ⟨xs.dropLast, xs.getLastD 0, u, hx, hu, he, hem⟩

private theorem flat_scalar_predecessor {q : Nat} {s : State}
    {xs ys : List Nat} (hp : PairPath (initial 0) xs ys s)
    (hne : xs ≠ []) (hq : q = 6 ∨ q = 12)
    (he : Transition s q (scalarPort 0 q))
    (hem : emit s q (scalarPort 0 q).high = 18-q) :
    s = scalarPort 0 q := by
  have hb := initial_path_bounds hp
  have hstarted := path_started_nonempty hp hne
  have hdelay : s.delay = -1 := hb.2.2.1 rfl
  have ho : s.overflow = 0 := hb.2.2.2
  have hlow := hb.1
  have hhigh := he.2.2.2.1
  rcases hq with rfl | rfl
  · change (6 + 0) / 10 = s.high at hhigh
    change (if s.overflow = 0 then (6+s.low)%10+6%10
      else (6+s.low)%10+s.delay.toNat) = 12 at hem
    rw [ho, if_pos rfl] at hem
    have hl : s.low = 0 := by omega
    have hh : s.high = 0 := by omega
    have hs : s = ⟨s.overflow,s.low,s.high,s.delay,s.started⟩ := rfl
    rw [ho, hl, hh, hdelay, hstarted] at hs
    exact hs
  · change (12 + 1) / 10 = s.high at hhigh
    change (if s.overflow = 0 then (12+s.low)%10+(12+1)%10
      else (12+s.low)%10+s.delay.toNat) = 6 at hem
    rw [ho, if_pos rfl] at hem
    have hl : s.low = 1 := by omega
    have hh : s.high = 1 := by omega
    have hs : s = ⟨s.overflow,s.low,s.high,s.delay,s.started⟩ := rfl
    rw [ho, hl, hh, hdelay, hstarted] at hs
    exact hs

private theorem flat_suffix_preimage
    (q : Nat) (hq : q = 6 ∨ q = 12) (A : List Nat) (z k : Nat)
    {xs : List Nat}
    (hp : PairPath (initial 0) xs
      ((A ++ [z]) ++ motifPower [18-q] k) (scalarPort 0 q)) :
    ∃ X : List Nat, ∃ r : Nat, ∃ s : State,
      xs = (X ++ [r]) ++ motifPower [q] k ∧
      PairPath (initial 0) X A s ∧ Transition s r (scalarPort 0 q) ∧
      emit s r (scalarPort 0 q).high = z := by
  induction k generalizing xs with
  | zero =>
    simp only [motifPower, List.append_nil] at hp ⊢
    exact path_output_snoc hp
  | succ k ih =>
    have hp' : PairPath (initial 0) xs
        (((A ++ [z]) ++ motifPower [18-q] k) ++ [18-q])
        (scalarPort 0 q) := by
      simpa only [power_snoc, List.append_assoc] using hp
    obtain ⟨Y, r, u, hxs, hu, he, hem⟩ := path_output_snoc hp'
    have hb := initial_path_bounds hu
    have hr : r = q := predecessor_input_scalar he hq hb.1 hb.2.2.2 (Or.inr hem)
    rw [hr] at hxs he hem
    have hne : Y ≠ [] := by
      intro hn
      have hh := path_length hu
      rw [hn] at hh
      simp only [List.length_append, List.length_cons, List.length_nil] at hh
      omega
    have hs := flat_scalar_predecessor hu hne hq he hem
    rw [hs] at hu
    obtain ⟨X, z', v, hY, hv, hf, hem'⟩ := ih hu
    refine ⟨X, z', v, ?_, hv, hf, hem'⟩
    rw [hxs, hY, power_snoc, List.append_assoc]

private theorem flat_six_emission {s : State} {r z : Nat}
    (he : Transition s r (scalarPort 0 6))
    (hl : s.low ≤ 1) (ho : s.overflow = 0)
    (hem : emit s r (scalarPort 0 6).high = z) :
    2*r+s.low = z := by
  have hr := he.1
  have hlo := congrArg State.low he.2.2.2.2
  change 0 = (r+s.low)/10 at hlo
  change (if s.overflow = 0 then (r+s.low)%10+r%10
    else (r+s.low)%10+s.delay.toNat) = z at hem
  rw [ho, if_pos rfl] at hem
  omega

private theorem flat_twelve_emission {s : State} {r z : Nat}
    (he : Transition s r (scalarPort 0 12))
    (hl : s.low ≤ 1) (ho : s.overflow = 0)
    (hem : emit s r (scalarPort 0 12).high = z) (hz : 0 < z) :
    2*r+s.low = z+19 := by
  have hr := he.1
  have hlo := congrArg State.low he.2.2.2.2
  change 1 = (r+s.low)/10 at hlo
  change (if s.overflow = 0 then (r+s.low)%10+(r+1)%10
    else (r+s.low)%10+s.delay.toNat) = z at hem
  rw [ho, if_pos rfl] at hem
  omega

private theorem flat_reached_state {X Y : List Nat} {s : State}
    (hp : PairPath (initial 0) X Y s) (l h : Nat)
    (hl : s.low = l) (hh : s.high = h) (hne : l = 1 ∨ h = 1) :
    s = (⟨0,l,h,-1,true⟩ : State) := by
  have hb := initial_path_bounds hp
  have hX : X ≠ [] := by
    intro hn
    have hp' := hp
    rw [hn] at hp'
    have hs := path_nil_end hp'
    have hlow := congrArg State.low hs
    have hhigh := congrArg State.high hs
    change s.low = 0 at hlow
    change s.high = 0 at hhigh
    omega
  have ht := path_started_nonempty hp hX
  have hd := hb.2.2.1 rfl
  have ho := hb.2.2.2
  have hs : s = ⟨s.overflow,s.low,s.high,s.delay,s.started⟩ := rfl
  rw [ho, hl, hh, hd, ht] at hs
  exact hs

private theorem two_flats_before_six_eight
    (A : List Nat) (k : Nat) {xs1 xs0 : List Nat}
    (hp1 : PairPath (initial 0) xs1
      ((A ++ [8]) ++ motifPower [6] k) (scalarPort 0 12))
    (hp0 : PairPath (initial 0) xs0 xs1 (scalarPort 0 6)) :
    ∃ A0 A1 : List Nat,
      xs0 = (A0 ++ [6]) ++ motifPower [6] k ∧
      xs1 = (A1 ++ [13]) ++ motifPower [12] k ∧
      PairPath (initial 0) A0 A1 (⟨0,1,0,-1,true⟩ : State) ∧
      PairPath (initial 0) A1 A (⟨0,1,1,-1,true⟩ : State) := by
  obtain ⟨A1, r1, s1, hx1, hs1, he1, hem1⟩ :=
    flat_suffix_preimage 12 (Or.inr rfl) A 8 k hp1
  have hb1 := initial_path_bounds hs1
  have hmass1 := flat_twelve_emission he1 hb1.1 hb1.2.2.2 hem1 (by decide)
  have hr1 : r1 = 13 := by omega
  have hl1 : s1.low = 1 := by omega
  rw [hr1] at hx1 he1
  have hh1 := he1.2.2.2.1
  change (13 + 1) / 10 = s1.high at hh1
  have hhigh1 : s1.high = 1 := by omega
  have hstate1 := flat_reached_state hs1 1 1 hl1 hhigh1 (Or.inl rfl)
  rw [hstate1] at hs1
  rw [hx1] at hp0
  obtain ⟨A0, r0, s0, hx0, hs0, he0, hem0⟩ :=
    flat_suffix_preimage 6 (Or.inl rfl) A1 13 k hp0
  have hb0 := initial_path_bounds hs0
  have hmass0 := flat_six_emission he0 hb0.1 hb0.2.2.2 hem0
  have hr0 : r0 = 6 := by omega
  have hl0 : s0.low = 1 := by omega
  rw [hr0] at hx0 he0
  have hh0 := he0.2.2.2.1
  change (6 + 0) / 10 = s0.high at hh0
  have hhigh0 : s0.high = 0 := by omega
  have hstate0 := flat_reached_state hs0 1 0 hl0 hhigh0 (Or.inl rfl)
  rw [hstate0] at hs0
  exact ⟨A0, A1, hx0, hx1, hs0, hs1⟩

private theorem two_flats_before_twelve_ten
    (A : List Nat) (k : Nat) {xs1 xs0 : List Nat}
    (hp1 : PairPath (initial 0) xs1
      ((A ++ [10]) ++ motifPower [12] k) (scalarPort 0 6))
    (hp0 : PairPath (initial 0) xs0 xs1 (scalarPort 0 12)) :
    ∃ A0 A1 : List Nat,
      xs0 = (A0 ++ [12]) ++ motifPower [12] k ∧
      xs1 = (A1 ++ [5]) ++ motifPower [6] k ∧
      PairPath (initial 0) A0 A1 (⟨0,0,1,-1,true⟩ : State) ∧
      PairPath (initial 0) A1 A (⟨0,0,0,-1,true⟩ : State) := by
  obtain ⟨A1, r1, s1, hx1, hs1, he1, hem1⟩ :=
    flat_suffix_preimage 6 (Or.inl rfl) A 10 k hp1
  have hb1 := initial_path_bounds hs1
  have hmass1 := flat_six_emission he1 hb1.1 hb1.2.2.2 hem1
  have hr1 : r1 = 5 := by omega
  have hl1 : s1.low = 0 := by omega
  rw [hr1] at hx1 he1
  have hh1 := he1.2.2.2.1
  change (5 + 0) / 10 = s1.high at hh1
  have hhigh1 : s1.high = 0 := by omega
  rw [hx1] at hp0
  obtain ⟨A0, r0, s0, hx0, hs0, he0, hem0⟩ :=
    flat_suffix_preimage 12 (Or.inr rfl) A1 5 k hp0
  have hb0 := initial_path_bounds hs0
  have hmass0 := flat_twelve_emission he0 hb0.1 hb0.2.2.2 hem0 (by decide)
  have hr0 : r0 = 12 := by omega
  have hl0 : s0.low = 0 := by omega
  rw [hr0] at hx0 he0
  have hh0 := he0.2.2.2.1
  change (12 + 1) / 10 = s0.high at hh0
  have hhigh0 : s0.high = 1 := by omega
  have hstate0 := flat_reached_state hs0 0 1 hl0 hhigh0 (Or.inr rfl)
  have hA0 : A0 ≠ [] := by
    intro hnil
    have hz := hs0
    rw [hnil] at hz
    have hstate := path_nil_end hz
    have hhigh := congrArg State.high hstate
    change s0.high = 0 at hhigh
    omega
  have hA1 : A1 ≠ [] := by
    intro hnil
    have hlen := path_length hs0
    rw [hnil] at hlen
    have hz : A0.length = 0 := by
      simpa only [List.length_nil] using hlen.symm
    exact hA0 (List.length_eq_zero.mp hz)
  have hstarted1 := path_started_nonempty hs1 hA1
  have hdelay1 := hb1.2.2.1 rfl
  have ho1 := hb1.2.2.2
  have hstate1 : s1 = (⟨0,0,0,-1,true⟩ : State) := by
    have hs : s1 = ⟨s1.overflow,s1.low,s1.high,s1.delay,s1.started⟩ := rfl
    rw [ho1, hl1, hhigh1, hdelay1, hstarted1] at hs
    exact hs
  rw [hstate0] at hs0
  rw [hstate1] at hs1
  exact ⟨A0, A1, hx0, hx1, hs0, hs1⟩

/-- Two additional complete flat edges before the 8,17,15 history
force one more literal six in the earlier left cap. -/
theorem scalar_flat_history_before_six_eight
    {a b c : Frame} (e0 : MotifEdge a b) (e1 : MotifEdge b c)
    (hm0 : a.motif = [6]) (hm1 : b.motif = [12])
    (hflat0 : e0.overflow = 0) (hflat1 : e1.overflow = 0)
    (hleft0 : e0.outLeft = b.left) (hleft1 : e1.outLeft = c.left)
    (A : List Nat) (k : Nat)
    (htail : c.left = (A ++ [8]) ++ motifPower [6] k) :
    ∃ A0 A1 : List Nat,
      a.left = (A0 ++ [6]) ++ motifPower [6] k ∧
      b.left = (A1 ++ [13]) ++ motifPower [12] k ∧
      PairPath (initial 0) A0 A1 (⟨0,1,0,-1,true⟩ : State) ∧
      PairPath (initial 0) A1 A (⟨0,1,1,-1,true⟩ : State) := by
  have hport0 := edge_scalar_port e0 6 (Or.inl rfl) hm0
  have hport1 := edge_scalar_port e1 12 (Or.inr rfl) hm1
  rw [hflat0] at hport0
  rw [hflat1] at hport1
  have hp0 : PairPath (initial 0) a.left b.left (scalarPort 0 6) := by
    simpa only [hflat0, hport0, hleft0] using e0.prefixPath
  have hp1 : PairPath (initial 0) b.left
      ((A ++ [8]) ++ motifPower [6] k) (scalarPort 0 12) := by
    simpa only [hflat1, hport1, hleft1, htail] using e1.prefixPath
  exact two_flats_before_six_eight A k hp1 hp0

/-- The symmetric two-flat history forces one more literal twelve.
The all-zero second cut is reached by a nonempty actual prefix. -/
theorem scalar_flat_history_before_twelve_ten
    {a b c : Frame} (e0 : MotifEdge a b) (e1 : MotifEdge b c)
    (hm0 : a.motif = [12]) (hm1 : b.motif = [6])
    (hflat0 : e0.overflow = 0) (hflat1 : e1.overflow = 0)
    (hleft0 : e0.outLeft = b.left) (hleft1 : e1.outLeft = c.left)
    (A : List Nat) (k : Nat)
    (htail : c.left = (A ++ [10]) ++ motifPower [12] k) :
    ∃ A0 A1 : List Nat,
      a.left = (A0 ++ [12]) ++ motifPower [12] k ∧
      b.left = (A1 ++ [5]) ++ motifPower [6] k ∧
      PairPath (initial 0) A0 A1 (⟨0,0,1,-1,true⟩ : State) ∧
      PairPath (initial 0) A1 A (⟨0,0,0,-1,true⟩ : State) := by
  have hport0 := edge_scalar_port e0 12 (Or.inr rfl) hm0
  have hport1 := edge_scalar_port e1 6 (Or.inl rfl) hm1
  rw [hflat0] at hport0
  rw [hflat1] at hport1
  have hp0 : PairPath (initial 0) a.left b.left (scalarPort 0 12) := by
    simpa only [hflat0, hport0, hleft0] using e0.prefixPath
  have hp1 : PairPath (initial 0) b.left
      ((A ++ [10]) ++ motifPower [12] k) (scalarPort 0 6) := by
    simpa only [hflat1, hport1, hleft1, htail] using e1.prefixPath
  exact two_flats_before_twelve_ten A k hp1 hp0

end P196.OriginalMotifScalarFlatRegenerationBoundary

#print axioms P196.OriginalMotifScalarFlatRegenerationBoundary.scalar_flat_history_before_six_eight
#print axioms P196.OriginalMotifScalarFlatRegenerationBoundary.scalar_flat_history_before_twelve_ten
