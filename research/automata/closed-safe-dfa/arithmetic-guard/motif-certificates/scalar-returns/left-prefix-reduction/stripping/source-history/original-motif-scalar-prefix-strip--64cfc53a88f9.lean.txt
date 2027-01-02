import P196.OriginalMotifScalarTwoPrefixObstruction
import P196.OriginalMotifSquare

/-!
Original scalar6/12 left-prefix stripping with the exact exceptional growth seam.
This is distinct from right-cap peeling and from the scalar-core projection.
The complete edge and return adapters retain original right caps, true centers,
overflow, ports, finish, bridge and all gains. They shorten the left prefix;
no original196 entry, safety, or all-length termination claim is transported.

Ten private declarations are literal qualified adapters: scalarPort,
scalar_loop_state and edge_scalar_target from ScalarTwoPrefixObstruction
bad2754a; the seven path/stripLeft adapters from EighteenObstruction42ae994a.
The new predecessor arguments use original Transition and emit directly.
Qualified ScalarAliasChargeOrigin74a96a supplies a finite F-F-G countersegment,
not this general stripping rule; its one-stock growth seam is retained here.
SOURCE_ONLY_UNCOMPILED. No finite-prefix enumeration or compiler execution.
-/
namespace P196.OriginalMotifScalarPrefixStrip

open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalForwardImage P196.OriginalMotifCertificate
open P196.OriginalMotifCycleBudget P196.OriginalMotifCarryBudget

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

private def stripLeft (a : Frame) : Frame :=
  ⟨a.left.dropLast, a.motif, a.right, a.center⟩

private theorem path_started_nonempty {s t : State} {xs ys : List Nat}
    (hp : PairPath s xs ys t) (hne : xs ≠ []) :
    t.started = true := by
  cases xs with
  | nil => exact False.elim (hne rfl)
  | cons q xs =>
    cases hp with
    | cons he ht =>
      apply path_started ht
      have hs := congrArg State.started he.2.2.2.2
      change _ = true at hs
      exact hs

private theorem flat_scalar_predecessor {q : Nat} {xs ys : List Nat}
    {s : State} (hq : q = 6 ∨ q = 12)
    (hp : PairPath (initial 0) xs ys s) (hne : xs ≠ [])
    (he : Transition s q (scalarPort 0 q))
    (hem : emit s q (scalarPort 0 q).high = 18-q) :
    s = scalarPort 0 q := by
  have hb := initial_path_bounds hp
  have hstarted := path_started_nonempty hp hne
  have ho : s.overflow = 0 := hb.2.2.2
  have hd : s.delay = -1 := hb.2.2.1 rfl
  have hh := he.2.2.2.1
  have hLowBound := hb.1
  rcases hq with rfl | rfl
  · change (6+0)/10 = s.high at hh
    have hhi : s.high = 0 := by omega
    have hlo : s.low = 0 := by
      simp only [emit, ho, if_pos rfl, scalarPort, if_pos rfl] at hem
      change (6+s.low)%10 + (6+0)%10 = 12 at hem
      omega
    calc
      s = ⟨s.overflow, s.low, s.high, s.delay, s.started⟩ := rfl
      _ = scalarPort 0 6 := by
        rw [ho, hlo, hhi, hd, hstarted] <;> rfl
  · change (12+1)/10 = s.high at hh
    have hhi : s.high = 1 := by omega
    have hlo : s.low = 1 := by
      have hne12 : ¬ (12 : Nat) = 6 := by decide
      simp only [emit, ho, if_pos rfl, scalarPort, if_neg hne12] at hem
      change (12+s.low)%10 + (12+1)%10 = 6 at hem
      omega
    calc
      s = ⟨s.overflow, s.low, s.high, s.delay, s.started⟩ := rfl
      _ = scalarPort 0 12 := by
        rw [ho, hlo, hhi, hd, hstarted] <;> rfl

private theorem growth_scalar_predecessor {q : Nat} {xs ys : List Nat}
    {s : State} (hq : q = 6 ∨ q = 12)
    (hp : PairPath (initial 1) (xs ++ [q]) ys s)
    (he : Transition s q (scalarPort 1 q)) :
    s = scalarPort 1 q := by
  obtain ⟨u, X, Y, hY, hX, hLast⟩ :=
    P196.OriginalMotifSquare.pairPath_split hp
  have hu := initial_path_bounds hX
  have hh := he.2.2.2.1
  have hLowBound := hu.1
  cases hLast with
  | cons hlast ht =>
    cases ht
    rcases hq with rfl | rfl
    · change (6+0)/10 = s.high at hh
      have hhi : s.high = 0 := by omega
      have hlo : (6+u.low)/10 = 0 := by omega
      calc
        s = nextState u 6 s.high := hlast.2.2.2.2
        _ = scalarPort 1 6 := by
          simp only [nextState, hu.2.2.2, hhi, hlo, scalarPort,
            if_pos rfl, if_neg (by decide : ¬ (1 : Nat) = 0)] <;> rfl
    · change (12+1)/10 = s.high at hh
      have hhi : s.high = 1 := by omega
      have hlo : (12+u.low)/10 = 1 := by omega
      have hne12 : ¬ (12 : Nat) = 6 := by decide
      calc
        s = nextState u 12 s.high := hlast.2.2.2.2
        _ = scalarPort 1 12 := by
          simp only [nextState, hu.2.2.2, hhi, hlo, scalarPort,
            if_neg hne12, if_neg (by decide : ¬ (1 : Nat) = 0)] <;> rfl

/-- A flat scalar prefix may lose its final matching scalar while keeping
the original loop port, provided the shortened prefix is nonempty. -/
theorem scalar_flat_prefix_strip {q : Nat} {xs ys : List Nat} {s : State}
    (hq : q = 6 ∨ q = 12)
    (hp : PairPath (initial 0) (xs ++ [q]) (ys ++ [18-q]) s)
    (hloop : PairPath s [q] [18-q] s) (hne : xs ≠ []) :
    PairPath (initial 0) xs ys s := by
  have hb := initial_path_bounds hp
  have hs := (scalar_loop_state hloop hq hb.1 hb.2.2.2).1
  have hlen : xs.length = ys.length := by
    have hh := path_length hp
    simp only [List.length_append, List.length_cons, List.length_nil] at hh
    omega
  obtain ⟨u, hu, he, hem⟩ := path_snoc hp hlen
  rw [hs] at he hem
  have heq : u = s :=
    (flat_scalar_predecessor hq hu hne he hem).trans hs.symm
  rw [heq] at hu
  exact hu

/-- Two final input scalars suffice to remove one on a growth prefix,
retaining the exact original loop port and emitted shortened prefix. -/
theorem scalar_growth_prefix_strip {q : Nat} {xs ys : List Nat} {s : State}
    (hq : q = 6 ∨ q = 12)
    (hp : PairPath (initial 1) ((xs ++ [q]) ++ [q])
      (ys ++ [18-q]) s)
    (hloop : PairPath s [q] [18-q] s) :
    PairPath (initial 1) (xs ++ [q]) ys s := by
  have hb := initial_path_bounds hp
  have hs := (scalar_loop_state hloop hq hb.1 hb.2.2.2).1
  have hlen : (xs ++ [q]).length = ys.length := by
    have hh := path_length hp
    simp only [List.length_append, List.length_cons, List.length_nil] at hh ⊢
    omega
  obtain ⟨u, hu, he, hem⟩ := path_snoc hp hlen
  rw [hs] at he
  have heq : u = s :=
    (growth_scalar_predecessor hq hu he).trans hs.symm
  rw [heq] at hu
  exact hu

/-- Removing one final scalar from both left caps preserves the complete
original edge when flat, or when the growth input has one more final scalar.
All original right caps, centers, ports, gains and residual output are kept. -/
theorem scalar_edge_prefix_strip {a b : Frame} (e : MotifEdge a b)
    (q : Nat) (hq : q = 6 ∨ q = 12) (hm : a.motif = [q])
    (xs ys : List Nat) (ha : a.left = xs ++ [q])
    (hb : b.left = ys ++ [18-q])
    (hbridge : e.bridge = []) (hleft : e.leftAdded = 0)
    (hroom : xs ≠ [])
    (hGrowth : e.overflow = 1 → ∃ zs : List Nat, xs = zs ++ [q]) :
    ∃ e' : MotifEdge
        (⟨xs, a.motif, a.right, a.center⟩ : Frame)
        (⟨ys, b.motif, b.right, b.center⟩ : Frame),
      e'.overflow = e.overflow ∧ e'.port = e.port ∧
      e'.finish = e.finish ∧ e'.outMotif = e.outMotif ∧
      e'.outRight = e.outRight ∧ e'.bridge = e.bridge ∧
      e'.added = e.added ∧ e'.leftAdded = e.leftAdded ∧
      e'.rightAdded = e.rightAdded := by
  have hBounds := initial_path_bounds e.prefixPath
  have hLoopInput : PairPath e.port [q] e.outMotif e.port := by
    simpa only [hm] using e.loop
  have hLoopData :=
    scalar_loop_state hLoopInput hq hBounds.1 hBounds.2.2.2
  have hloop : PairPath e.port [q] [18-q] e.port := by
    simpa only [hLoopData.2] using hLoopInput
  have hout : e.outLeft = b.left := by
    have h := e.left_layout
    rw [hleft, hbridge] at h
    simpa only [motifPower, List.append_nil] using h
  have hp := e.prefixPath
  rw [ha, hout, hb] at hp
  have hCases : e.overflow = 0 ∨ e.overflow = 1 := by
    have hBound := e.start_valid
    omega
  have hp' : PairPath (initial e.overflow) xs ys e.port := by
    rcases hCases with hZero | hOne
    · have hP0 : PairPath (initial 0) (xs ++ [q])
          (ys ++ [18-q]) e.port := by
        simpa only [hZero] using hp
      have hStrip := scalar_flat_prefix_strip hq hP0 hloop hroom
      simpa only [hZero] using hStrip
    · obtain ⟨zs, hxs⟩ := hGrowth hOne
      have hP1 : PairPath (initial 1) ((zs ++ [q]) ++ [q])
          (ys ++ [18-q]) e.port := by
        simpa only [hOne, hxs] using hp
      have hStrip := scalar_growth_prefix_strip hq hP1 hloop
      simpa only [hOne, hxs] using hStrip
  refine ⟨{
    overflow := e.overflow
    port := e.port
    finish := e.finish
    outLeft := ys
    outMotif := e.outMotif
    outRight := e.outRight
    bridge := e.bridge
    added := e.added
    leftAdded := e.leftAdded
    rightAdded := e.rightAdded
    added_split := e.added_split
    start_valid := e.start_valid
    prefixPath := hp'
    loop := e.loop
    suffix := e.suffix
    terminal := e.terminal
    left_layout := ?_
    bridge_layout := e.bridge_layout
    right_layout := e.right_layout
    center_layout := e.center_layout
  }, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  change ys = (ys ++ motifPower b.motif e.leftAdded) ++ e.bridge
  rw [hleft, hbridge]
  simp only [motifPower, List.append_nil]

/-- Exact whole-return reduction. The exceptional growth phase with only
one final scalar is deliberately excluded by hGrowth. This theorem does
not assert that every scalar return satisfies that extra hypothesis. -/
theorem returned_scalar_prefix_strip
    (p : Nat) (hp : 0 < p) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j+1)))
    (hreturn : f p = f 0)
    (hscalar : ∀ j, j ≤ p → (f j).motif = [6] ∨ (f j).motif = [12])
    (hLast : ∀ j, j ≤ p →
      (f j).left = (f j).left.dropLast ++ (f j).motif)
    (hRoom : ∀ j, j < p → (f j).left.dropLast ≠ [])
    (hGrowth : ∀ j (hj : j < p), (e j hj).overflow = 1 →
      ∃ xs : List Nat, (f j).left.dropLast = xs ++ (f j).motif) :
    ∃ (g : Nat → Frame)
      (v : ∀ j, j < p → MotifEdge (g j) (g (j+1))),
      g p = g 0 ∧
      (∀ j, g j =
        (⟨(f j).left.dropLast, (f j).motif, (f j).right,
          (f j).center⟩ : Frame)) ∧
      (g 0).left.length < (f 0).left.length ∧
      ∀ j (hj : j < p),
        (v j hj).overflow = (e j hj).overflow ∧
        (v j hj).port = (e j hj).port ∧
        (v j hj).finish = (e j hj).finish ∧
        (v j hj).outMotif = (e j hj).outMotif ∧
        (v j hj).outRight = (e j hj).outRight ∧
        (v j hj).bridge = (e j hj).bridge ∧
        (v j hj).added = (e j hj).added ∧
        (v j hj).leftAdded = (e j hj).leftAdded ∧
        (v j hj).rightAdded = (e j hj).rightAdded := by
  classical
  let g : Nat → Frame := fun j => stripLeft (f j)
  have each : ∀ j (hj : j < p),
      ∃ u : MotifEdge (g j) (g (j+1)),
        u.overflow = (e j hj).overflow ∧
        u.port = (e j hj).port ∧ u.finish = (e j hj).finish ∧
        u.outMotif = (e j hj).outMotif ∧
        u.outRight = (e j hj).outRight ∧
        u.bridge = (e j hj).bridge ∧
        u.added = (e j hj).added ∧
        u.leftAdded = (e j hj).leftAdded ∧
        u.rightAdded = (e j hj).rightAdded := by
    intro j hj
    have hr := returning_cycle_rigid_left p f e hreturn j hj
    have htarget : (f (j+1)).motif ≠ [] := by
      rcases hscalar (j+1) (by omega) with h6 | h12
      · rw [h6]
        exact List.cons_ne_nil 6 []
      · rw [h12]
        exact List.cons_ne_nil 12 []
    have hleft := hr.2.2.1 htarget
    have localStep : ∀ q : Nat, (q = 6 ∨ q = 12) →
        (f j).motif = [q] →
        ∃ u : MotifEdge (g j) (g (j+1)),
          u.overflow = (e j hj).overflow ∧
          u.port = (e j hj).port ∧ u.finish = (e j hj).finish ∧
          u.outMotif = (e j hj).outMotif ∧
          u.outRight = (e j hj).outRight ∧
          u.bridge = (e j hj).bridge ∧
          u.added = (e j hj).added ∧
          u.leftAdded = (e j hj).leftAdded ∧
          u.rightAdded = (e j hj).rightAdded := by
      intro q hq hm
      have hnext := edge_scalar_target (e j hj) q hq hm
      have ha : (f j).left = (f j).left.dropLast ++ [q] := by
        simpa only [hm] using hLast j (by omega)
      have hb : (f (j+1)).left =
          (f (j+1)).left.dropLast ++ [18-q] := by
        simpa only [hnext] using hLast (j+1) (by omega)
      have hg : (e j hj).overflow = 1 →
          ∃ xs : List Nat, (f j).left.dropLast = xs ++ [q] := by
        intro h
        simpa only [hm] using hGrowth j hj h
      exact scalar_edge_prefix_strip (e j hj) q hq hm
        (f j).left.dropLast (f (j+1)).left.dropLast
        ha hb hr.2.1 hleft (hRoom j hj) hg
    rcases hscalar j (by omega) with h6 | h12
    · exact localStep 6 (Or.inl rfl) h6
    · exact localStep 12 (Or.inr rfl) h12
  let v : ∀ j, j < p → MotifEdge (g j) (g (j+1)) :=
    fun j hj => Classical.choose (each j hj)
  refine ⟨g, v, congrArg stripLeft hreturn, (fun _ => rfl), ?_, ?_⟩
  · have hpos := List.length_pos_iff.mpr (hRoom 0 hp)
    change (f 0).left.dropLast.length < (f 0).left.length
    rw [List.length_dropLast] at hpos ⊢
    omega
  · intro j hj
    exact Classical.choose_spec (each j hj)

/-- The excluded single-stock growth seam has the exact opposite-carry
alias port. The supplied original prefix and both last transitions remain
visible; this is a boundary classification, not a return exclusion. -/
theorem scalar_growth_single_stock_boundary
    {q r : Nat} {xs ys : List Nat} {s : State}
    (hq : q = 6 ∨ q = 12) (hr : r ≠ q)
    (hp : PairPath (initial 1) ((xs ++ [r]) ++ [q])
      (ys ++ [18-q]) s)
    (hloop : PairPath s [q] [18-q] s) :
    ∃ v : State,
      PairPath (initial 1) (xs ++ [r]) ys v ∧
      Transition v q s ∧
      ((q = 6 ∧ r = 15 ∧ v = (⟨1,1,0,5,true⟩ : State)) ∨
       (q = 12 ∧ r = 3 ∧ v = (⟨1,0,1,4,true⟩ : State))) := by
  have hb := initial_path_bounds hp
  have hs := (scalar_loop_state hloop hq hb.1 hb.2.2.2).1
  have hlen : (xs ++ [r]).length = ys.length := by
    have hh := path_length hp
    simp only [List.length_append, List.length_cons, List.length_nil] at hh ⊢
    omega
  obtain ⟨v, hv, he, hem⟩ := path_snoc hp hlen
  have heActual := he
  have hvBounds := initial_path_bounds hv
  have hvOverflow : v.overflow = 1 := hvBounds.2.2.2
  rw [hs] at he hem
  obtain ⟨u, X, Y, hY, hX, hLast⟩ :=
    P196.OriginalMotifSquare.pairPath_split hv
  have huBounds := initial_path_bounds hX
  have huOverflow : u.overflow = 1 := huBounds.2.2.2
  cases hLast with
  | cons hPrev ht =>
    cases ht
    have hLow := congrArg State.low hPrev.2.2.2.2
    change v.low = (r+u.low)/10 at hLow
    have hDelay : v.delay = Int.ofNat ((r+v.high)%10) := by
      have h := congrArg State.delay hPrev.2.2.2.2
      change v.delay =
        (if u.overflow = 0 then -1 else Int.ofNat ((r+v.high)%10)) at h
      simpa only [huOverflow, if_neg (by decide : ¬ (1 : Nat) = 0)] using h
    have hStarted := congrArg State.started hPrev.2.2.2.2
    change v.started = true at hStarted
    have hHigh := he.2.2.2.1
    have hInputBound := hPrev.1
    have huLow := huBounds.1
    have hvLow := hvBounds.1
    rcases hq with rfl | rfl
    · change (6+0)/10 = v.high at hHigh
      have hh : v.high = 0 := by omega
      simp only [emit, hvOverflow,
        if_neg (by decide : ¬ (1 : Nat) = 0), hDelay] at hem
      change (6+v.low)%10 + (r+v.high)%10 = 12 at hem
      rw [hh] at hem
      have hr15 : r = 15 := by
        have arithmetic : ∀ (r' a b : Nat),
            r' ≤ 18 → a ≤ 1 → b ≤ 1 → b = (r'+a)/10 →
            (6+b)%10 + (r'+0)%10 = 12 → r' ≠ 6 → r' = 15 := by
          intro r' a b hBound hA hB hLow' hEmit' hNe
          have hb : b = 0 ∨ b = 1 := by omega
          rcases hb with rfl | rfl
          · change 6 + r' % 10 = 12 at hEmit'
            omega
          · change 7 + r' % 10 = 12 at hEmit'
            omega
        exact arithmetic r u.low v.low hInputBound huLow hvLow hLow hem hr
      have hl : v.low = 1 := by omega
      have hd : v.delay = 5 := by
        calc
          v.delay = Int.ofNat ((15+0)%10) := by
            simpa only [hr15, hh] using hDelay
          _ = 5 := by decide
      have hvEq : v = (⟨1,1,0,5,true⟩ : State) := by
        calc
          v = ⟨v.overflow, v.low, v.high, v.delay, v.started⟩ := rfl
          _ = ⟨1,1,0,5,true⟩ := by
            rw [hvOverflow, hl, hh, hd, hStarted]
      exact ⟨v, hv, heActual, Or.inl ⟨rfl, hr15, hvEq⟩⟩
    · change (12+1)/10 = v.high at hHigh
      have hh : v.high = 1 := by omega
      simp only [emit, hvOverflow,
        if_neg (by decide : ¬ (1 : Nat) = 0), hDelay] at hem
      change (12+v.low)%10 + (r+v.high)%10 = 6 at hem
      rw [hh] at hem
      have hr3 : r = 3 := by
        have arithmetic : ∀ (r' a b : Nat),
            r' ≤ 18 → a ≤ 1 → b ≤ 1 → b = (r'+a)/10 →
            (12+b)%10 + (r'+1)%10 = 6 → r' ≠ 12 → r' = 3 := by
          intro r' a b hBound hA hB hLow' hEmit' hNe
          have hb : b = 0 ∨ b = 1 := by omega
          rcases hb with rfl | rfl
          · change 2 + (r'+1) % 10 = 6 at hEmit'
            omega
          · change 3 + (r'+1) % 10 = 6 at hEmit'
            omega
        exact arithmetic r u.low v.low hInputBound huLow hvLow hLow hem hr
      have hl : v.low = 0 := by omega
      have hd : v.delay = 4 := by
        calc
          v.delay = Int.ofNat ((3+1)%10) := by
            simpa only [hr3, hh] using hDelay
          _ = 4 := by decide
      have hvEq : v = (⟨1,0,1,4,true⟩ : State) := by
        calc
          v = ⟨v.overflow, v.low, v.high, v.delay, v.started⟩ := rfl
          _ = ⟨1,0,1,4,true⟩ := by
            rw [hvOverflow, hl, hh, hd, hStarted]
      exact ⟨v, hv, heActual, Or.inr ⟨rfl, hr3, hvEq⟩⟩

#print axioms P196.OriginalMotifScalarPrefixStrip.scalar_flat_prefix_strip
#print axioms P196.OriginalMotifScalarPrefixStrip.scalar_growth_prefix_strip
#print axioms P196.OriginalMotifScalarPrefixStrip.scalar_edge_prefix_strip
#print axioms P196.OriginalMotifScalarPrefixStrip.returned_scalar_prefix_strip
#print axioms P196.OriginalMotifScalarPrefixStrip.scalar_growth_single_stock_boundary

end P196.OriginalMotifScalarPrefixStrip
