import P196.OriginalMotifCertificate

/-! A repeated input block cannot hide a nontrivial carry-port period.
The original low carry propagates monotonically forward and the high carry
monotonically backward. A double traversal returning to its exact port
therefore returns after the first block, including overflow, delay and
started. No scalar or no-nine assumption; this includes ambiguous 9 runs.
SOURCE_ONLY_UNCOMPILED. -/
namespace P196.OriginalMotifSquare
open Agent107.FoldedTransducer
open P196.OriginalForwardImage
open P196.OriginalMotifCertificate

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000

private def Trace (B : List Nat) (p : Nat → State) : Prop :=
  ∀ i, i < B.length → Transition (p i) (B.getD i 0) (p (i+1))

private theorem trace_low_mono (B : List Nat) (p r : Nat → State)
    (hp : Trace B p) (hr : Trace B r)
    (h0 : (p 0).low ≤ (r 0).low) :
    ∀ i, i ≤ B.length → (p i).low ≤ (r i).low := by
  intro i
  induction i with
  | zero => exact fun _ => h0
  | succ i ih =>
    intro hi
    have h := ih (by omega)
    have a := congrArg State.low (hp i (by omega)).2.2.2.2
    have b := congrArg State.low (hr i (by omega)).2.2.2.2
    change (p (i+1)).low = (B.getD i 0 + (p i).low) / 10 at a
    change (r (i+1)).low = (B.getD i 0 + (r i).low) / 10 at b
    omega

private theorem trace_high_mono_back (B : List Nat) (p r : Nat → State)
    (hp : Trace B p) (hr : Trace B r)
    (he : (p B.length).high ≤ (r B.length).high) :
    ∀ d, d ≤ B.length →
      (p (B.length-d)).high ≤ (r (B.length-d)).high := by
  intro d
  induction d with
  | zero => simpa only [Nat.sub_zero] using (fun _ : 0 ≤ B.length => he)
  | succ d ih =>
    intro hd
    have h := ih (by omega)
    let i := B.length-(d+1)
    have hi : i < B.length := by dsimp [i]; omega
    have hs : i+1 = B.length-d := by dsimp [i]; omega
    have a := (hp i hi).2.2.2.1
    have b := (hr i hi).2.2.2.1
    rw [hs] at a b
    change (p i).high ≤ (r i).high
    omega

private theorem trace_high_mono (B : List Nat) (p r : Nat → State)
    (hp : Trace B p) (hr : Trace B r)
    (he : (p B.length).high ≤ (r B.length).high)
    (i : Nat) (hi : i ≤ B.length) :
    (p i).high ≤ (r i).high := by
  have h := trace_high_mono_back B p r hp hr he (B.length-i) (by omega)
  rwa [show B.length-(B.length-i) = i by omega] at h

private theorem trace_overflow (B : List Nat) (p : Nat → State)
    (hp : Trace B p) :
    ∀ i, i ≤ B.length → (p i).overflow = (p 0).overflow := by
  intro i
  induction i with
  | zero => exact fun _ => rfl
  | succ i ih =>
    intro hi
    have h := congrArg State.overflow (hp i (by omega)).2.2.2.2
    change (p (i+1)).overflow = (p i).overflow at h
    exact h.trans (ih (by omega))

private theorem trace_agree (B : List Nat) (p r : Nat → State)
    (hp : Trace B p) (hr : Trace B r)
    (h0 : p 0 = r 0)
    (he : (p B.length).high = (r B.length).high) :
    ∀ i, i ≤ B.length → p i = r i := by
  have hh : ∀ i, i ≤ B.length → (p i).high = (r i).high := by
    intro i hi
    exact Nat.le_antisymm
      (trace_high_mono B p r hp hr (Nat.le_of_eq he) i hi)
      (trace_high_mono B r p hr hp (Nat.le_of_eq he.symm) i hi)
  intro i
  induction i with
  | zero => exact fun _ => h0
  | succ i ih =>
    intro hi
    have a := (hp i (by omega)).2.2.2.2
    have b := (hr i (by omega)).2.2.2.2
    rw [ih (by omega), hh (i+1) hi] at a
    exact a.trans b.symm

/-- Two identical, nonempty input blocks returning to the complete original
port must already return after one. Their exact output lists agree. -/
theorem two_block_return {B X Y : List Nat} {s t : State}
    (hne : B ≠ []) (h1 : PairPath s B X t) (h2 : PairPath t B Y s) :
    s = t ∧ X = Y := by
  obtain ⟨p, hp0, hpe, hp, hpx⟩ := h1.realization
  obtain ⟨r, hr0, hre, hr, hry⟩ := h2.realization
  have hL : s.low = t.low := by
    rcases Nat.le_total s.low t.low with h | h
    · have hh := trace_low_mono B p r hp hr
        (by rw [hp0, hr0]; exact h) B.length (Nat.le_refl _)
      rw [hpe, hre] at hh
      exact Nat.le_antisymm h hh
    · have hh := trace_low_mono B r p hr hp
        (by rw [hr0, hp0]; exact h) B.length (Nat.le_refl _)
      rw [hpe, hre] at hh
      exact Nat.le_antisymm hh h
  have hH : s.high = t.high := by
    rcases Nat.le_total s.high t.high with h | h
    · have hh := trace_high_mono B r p hr hp
        (by rw [hre, hpe]; exact h) 0 (Nat.zero_le _)
      rw [hr0, hp0] at hh
      exact Nat.le_antisymm h hh
    · have hh := trace_high_mono B p r hp hr
        (by rw [hpe, hre]; exact h) 0 (Nat.zero_le _)
      rw [hp0, hr0] at hh
      exact Nat.le_antisymm hh h
  have hO := trace_overflow B p hp B.length (Nat.le_refl _)
  rw [hpe, hp0] at hO
  have hpos : 0 < B.length := List.length_pos_iff.mpr hne
  let j := B.length-1
  have hj : j < B.length := by dsimp [j]; omega
  have hj1 : j+1 = B.length := by dsimp [j]; omega
  have ap := (hp j hj).2.2.2.2
  have ar := (hr j hj).2.2.2.2
  rw [hj1, hpe] at ap
  rw [hj1, hre] at ar
  have op := trace_overflow B p hp j (by omega)
  have orr := trace_overflow B r hr j (by omega)
  rw [hp0] at op
  rw [hr0] at orr
  have dp := congrArg State.delay ap
  have dr := congrArg State.delay ar
  change t.delay = (if (p j).overflow = 0 then -1
    else Int.ofNat ((B.getD j 0 + t.high)%10)) at dp
  change s.delay = (if (r j).overflow = 0 then -1
    else Int.ofNat ((B.getD j 0 + s.high)%10)) at dr
  rw [op] at dp
  rw [orr, hO, hH] at dr
  have hD : s.delay = t.delay := dr.trans dp.symm
  have sp := congrArg State.started ap
  have sr := congrArg State.started ar
  change t.started = true at sp
  change s.started = true at sr
  have hs : s = t := by
    cases s
    cases t
    simp_all
  refine ⟨hs, ?_⟩
  have hall := trace_agree B p r hp hr
    (hp0.trans (hs.trans hr0.symm))
    (by rw [hpe, hre, hH])
  rw [hpx, hry]
  congr 1
  funext i
  rw [hall i.val (by omega), hall (i.val+1) (by omega)]

/-- Split the literal original input list, retaining the intermediate state
and every emitted coefficient. -/
theorem pairPath_split {s t : State} {A B ys : List Nat}
    (hp : PairPath s (A ++ B) ys t) :
    ∃ u X Y, ys = X ++ Y ∧ PairPath s A X u ∧ PairPath u B Y t := by
  induction A generalizing s ys with
  | nil =>
    exact ⟨s, [], ys, rfl, PairPath.nil s, hp⟩
  | cons a A ih =>
    cases hp with
    | cons he ht =>
      obtain ⟨u, X, Y, hxy, hX, hY⟩ := ih ht
      refine ⟨u, _, Y, ?_, PairPath.cons he hX, hY⟩
      simp only [List.cons_append, hxy]

/-- A full square loop has a literal half-loop and square output, even
when the carry choices at 9 are not locally unique. -/
theorem square_loop {s : State} {B ys : List Nat}
    (hne : B ≠ []) (hp : PairPath s (B ++ B) ys s) :
    ∃ X, ys = X ++ X ∧ PairPath s B X s := by
  obtain ⟨t, X, Y, hxy, h1, h2⟩ := pairPath_split hp
  obtain ⟨hs, he⟩ := two_block_return hne h1 h2
  subst t
  exact ⟨X, by rw [hxy, ← he], h1⟩

/-- On the cyclic bridge-empty portion of the original motif contract,
square structure propagates exactly, with a genuine half-size port loop.
This is not yet a certificate minimization theorem: cap insertion and
the noBad monitor still need their own exact transport. -/
theorem motif_edge_square_output {a b : Frame} (e : MotifEdge a b)
    (B : List Nat) (hne : B ≠ [])
    (hB : a.motif = B ++ B) (hb : e.bridge = []) :
    ∃ X, b.motif = X ++ X ∧ PairPath e.port B X e.port := by
  have hp := e.loop
  rw [hB] at hp
  obtain ⟨X, hx, hloop⟩ := square_loop hne hp
  have h := e.bridge_layout
  rw [hb, List.append_nil, List.nil_append, hx] at h
  exact ⟨X, h, hloop⟩

/-- Reparameterization of the same original word by the half block. -/
def halfFrame (f : Frame) (B : List Nat) : Frame :=
  { f with motif := B }

private theorem double_power (B : List Nat) (n : Nat) :
    motifPower (B ++ B) n = motifPower B (2*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [motifPower, ih, show 2*(n+1) = (2*n+1)+1 by omega]
    simp only [motifPower, List.append_assoc]

theorem square_word_reparam (a : Frame) (B : List Nat) (k : Nat)
    (hB : a.motif = B ++ B) :
    (halfFrame a B).word (2*k+1) = a.word k := by
  unfold Frame.word halfFrame
  simp only
  rw [hB, double_power, show 2*(k+1) = 2*k+1+1 by omega]

/-- Exact half-size edge on the bridge-empty, left-gain-zero part of the
original contract. The original port, finish, real center and complete cap
paths are retained; only the loop and exponent units change. -/
theorem square_edge_halves {a b : Frame} (e : MotifEdge a b)
    (B : List Nat) (hne : B ≠ [])
    (hB : a.motif = B ++ B) (hb : e.bridge = [])
    (hl : e.leftAdded = 0) :
    ∃ X, b.motif = X ++ X ∧
      ∃ d : MotifEdge (halfFrame a B) (halfFrame b X),
        d.added = 2*e.added ∧ d.port = e.port ∧
        d.finish = e.finish := by
  obtain ⟨X, hX, hloop⟩ := motif_edge_square_output e B hne hB hb
  have hleft := e.left_layout
  rw [hl, hb] at hleft
  simp only [motifPower, List.append_nil] at hleft
  have hright := e.right_layout
  rw [hb, List.nil_append, hX, double_power] at hright
  let d : MotifEdge (halfFrame a B) (halfFrame b X) :=
    { overflow := e.overflow
      port := e.port
      finish := e.finish
      outLeft := e.outLeft
      outMotif := X
      outRight := e.outRight
      bridge := []
      added := 2*e.added
      leftAdded := 0
      rightAdded := 2*e.rightAdded
      added_split := by have hs := e.added_split; omega
      start_valid := e.start_valid
      prefixPath := e.prefixPath
      loop := hloop
      suffix := e.suffix
      terminal := e.terminal
      left_layout := by
        change e.outLeft = (b.left ++ motifPower X 0) ++ []
        simpa only [motifPower, List.append_nil] using hleft
      bridge_layout := by simp [halfFrame]
      right_layout := by
        change [] ++ (e.outRight ++
          (terminalExtra e.finish a.center).toList) =
          motifPower X (2*e.rightAdded) ++ b.right
        simpa only [List.nil_append] using hright
      center_layout := e.center_layout }
  exact ⟨X, hX, d, rfl, rfl, rfl⟩

#print axioms square_word_reparam
#print axioms square_edge_halves
#print axioms two_block_return
#print axioms pairPath_split
#print axioms square_loop
#print axioms motif_edge_square_output
end P196.OriginalMotifSquare
