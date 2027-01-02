import P196.OriginalMotifNineReturnSigns

/-!
Exact non-nine boundary transitions for a complete preserving-nine edge.
The four path/loop adapters are literal reuse from qualified NineReturnSigns.
The first suffix transition retains its actual next high carry. The empty
suffix retains the true even center and complete original Terminal.

The growth rule switches the strict right-anchor sector; the flat rule
retains the next-high bit rather than identifying it with the loop port.
These local interfaces do not assert a returned cycle or a global potential.
SOURCE_ONLY_UNCOMPILED. Native32 remains unchanged.
-/
namespace P196.OriginalMotifNineAnchorTransition

open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalForwardImage
open P196.OriginalMotifCertificate
open P196.OriginalMotifPortBalance (portDelay transition_mass_balance)
open P196.OriginalMotifGeometricValue
open P196.OriginalMotifNineReturnSigns

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem path_overflow {s t : State} {xs ys : List Nat}
    (hp : PairPath s xs ys t) :
    t.overflow = s.overflow := by
  induction hp with
  | nil s => rfl
  | @cons s t u q xs ys he ht ih =>
    have hnext := congrArg State.overflow he.2.2.2.2
    change t.overflow = s.overflow at hnext
    exact ih.trans hnext

private theorem singleton_loop_data {s : State} {q : Nat}
    {ys : List Nat} (hp : PairPath s [q] ys s) :
    Transition s q s ∧ ys = [emit s q s.high] := by
  cases hp with
  | cons hst htail =>
    cases htail
    exact ⟨hst, rfl⟩

private theorem singleton_nine_loop_carries {s : State}
    (hp : PairPath s [9] [9] s) :
    s.low + s.high = 1 := by
  obtain ⟨hstep, houtput⟩ := singleton_loop_data hp
  have hhead := congrArg (fun xs : List Nat => xs.getD 0 0) houtput
  change (9 : Nat) = emit s 9 s.high at hhead
  have hmass := transition_mass_balance hstep
  rw [← hhead] at hmass
  omega

private theorem nine_port_delay {s : State}
    (hp : PairPath s [9] [9] s) :
    portDelay s = if s.overflow = 0 then 0 else 9 * s.low := by
  have hc := singleton_nine_loop_carries hp
  obtain ⟨he, _⟩ := singleton_loop_data hp
  have hd := congrArg State.delay he.2.2.2.2
  change s.delay =
    (if s.overflow = 0 then -1 else Int.ofNat ((9 + s.high) % 10)) at hd
  by_cases ho : s.overflow = 0
  · simp only [portDelay, if_pos ho]
  · rw [if_neg ho] at hd
    have hn := congrArg Int.toNat hd
    change s.delay.toNat = (9 + s.high) % 10 at hn
    have hq : (9 + s.high) % 10 = 9 * s.low := by omega
    simp only [portDelay, if_neg ho, hn, hq]

private theorem head_data
    {s t : State} {q : Nat} {R Y : List Nat}
    (hp : PairPath s (q :: R) Y t) :
    ∃ u : State, ∃ Z : List Nat,
      Transition s q u ∧ Y = emit s q u.high :: Z := by
  cases hp with
  | cons he ht => exact ⟨_, _, he, rfl⟩

private theorem nine_loop {a b : Frame} (e : MotifEdge a b)
    (hInput : a.motif = [9]) (hOutput : e.outMotif = [9]) :
    PairPath e.port [9] [9] e.port := by
  simpa only [hInput, hOutput] using e.loop

/-- The first strict right anchor determines the literal central-defect sign.
The actual next high carry is bounded by the original Transition. -/
theorem nine_right_anchor_sign {a b : Frame} (e : MotifEdge a b)
    (hInput : a.motif = [9]) (hOutput : e.outMotif = [9])
    (q : Nat) (R : List Nat) (hright : a.right = q :: R)
    (hnine : q ≠ 9) :
    (0 < centralDefect a ↔ 10 ≤ q) ∧
      (centralDefect a < 0 ↔ q ≤ 8) := by
  have hs := e.suffix
  rw [hright] at hs
  obtain ⟨u, Z, he, hout⟩ := head_data hs
  have hq := he.1
  have hu := he.2.2.1
  have hh := he.2.2.2.1
  have hc := singleton_nine_loop_carries (nine_loop e hInput hOutput)
  have hsign := nine_preserving_port_defect_sign e hInput hOutput
  constructor
  · constructor
    · intro hpos
      have hl := hsign.1.mpr hpos
      omega
    · intro hlarge
      apply hsign.1.mp
      omega
  · constructor
    · intro hneg
      have hl := hsign.2.mpr hneg
      omega
    · intro hsmall
      apply hsign.2.mp
      omega

/-- An empty right cap forces a genuine even center. Its strict sector still
determines the defect sign; a missing center is incompatible with a nine loop. -/
theorem nine_empty_right_center_sign {a b : Frame} (e : MotifEdge a b)
    (hInput : a.motif = [9]) (hOutput : e.outMotif = [9])
    (hright : a.right = []) :
    ∃ v : Nat, a.center = some v ∧ v ≤ 18 ∧ v % 2 = 0 ∧
      (0 < centralDefect a ↔ 10 ≤ v) ∧
      (centralDefect a < 0 ↔ v ≤ 8) := by
  have hs := e.suffix
  rw [hright] at hs
  have hfinish : e.finish = e.port := by
    have empty_end : ∀ (s t : State) (Y : List Nat),
        PairPath s [] Y t → t = s := by
      intro s t Y h
      cases h
      rfl
    exact empty_end e.port e.finish e.outRight hs
  have hc := singleton_nine_loop_carries (nine_loop e hInput hOutput)
  have hsign := nine_preserving_port_defect_sign e hInput hOutput
  have ht := e.terminal
  rw [hfinish] at ht
  cases hcenter : a.center with
  | none =>
    rw [hcenter] at ht
    have heq : e.port.low = e.port.high := ht.2
    omega
  | some v =>
    rw [hcenter] at ht
    have hv : v ≤ 18 := ht.2.1
    have heven : v % 2 = 0 := ht.2.2.1
    have hh : (v + e.port.low) / 10 = e.port.high := ht.2.2.2
    refine ⟨v, rfl, hv, heven, ?_, ?_⟩
    · constructor
      · intro hpos
        have hl := hsign.1.mpr hpos
        omega
      · intro hlarge
        apply hsign.1.mp
        omega
    · constructor
      · intro hneg
        have hl := hsign.2.mpr hneg
        omega
      · intro hsmall
        apply hsign.2.mp
        omega

private theorem zero_gain_right_layout {a b : Frame} (e : MotifEdge a b)
    (hbridge : e.bridge = []) (hgain : e.rightAdded = 0) :
    e.outRight ++ (terminalExtra e.finish a.center).toList = b.right := by
  simpa only [hbridge, hgain, motifPower, List.nil_append] using e.right_layout

/-- A zero-right-gain growth clock translates the first strict right anchor by
ten to the opposite sector. The target remains a literal non-nine head. -/
theorem nine_zero_gain_growth_anchor {a b : Frame} (e : MotifEdge a b)
    (hInput : a.motif = [9]) (hOutput : e.outMotif = [9])
    (hbridge : e.bridge = []) (hgain : e.rightAdded = 0)
    (hgrowth : e.overflow = 1)
    (q : Nat) (R : List Nat) (hright : a.right = q :: R)
    (hnine : q ≠ 9) :
    ∃ q' : Nat, ∃ R' : List Nat, b.right = q' :: R' ∧ q' ≠ 9 ∧
      ((10 ≤ q ∧ q' + 10 = q) ∨ (q ≤ 8 ∧ q' = q + 10)) := by
  have hs := e.suffix
  rw [hright] at hs
  obtain ⟨u, Z, he, hout⟩ := head_data hs
  have hq := he.1
  have hu := he.2.2.1
  have hh := he.2.2.2.1
  have hloop := nine_loop e hInput hOutput
  have hc := singleton_nine_loop_carries hloop
  have hpo := path_overflow e.prefixPath
  change e.port.overflow = e.overflow at hpo
  have hpone : e.port.overflow = 1 := hpo.trans hgrowth
  have hpn : e.port.overflow ≠ 0 := by omega
  have hdelay := nine_port_delay hloop
  rw [if_neg hpn] at hdelay
  have hd : e.port.delay.toNat = 9 * e.port.low := by
    simpa only [portDelay, if_neg hpn] using hdelay
  have hr := zero_gain_right_layout e hbridge hgain
  have hb : b.right = emit e.port q u.high ::
      (Z ++ (terminalExtra e.finish a.center).toList) := by
    rw [← hr, hout] <;> rfl
  refine ⟨emit e.port q u.high,
    Z ++ (terminalExtra e.finish a.center).toList, hb, ?_, ?_⟩
  · simp only [emit, if_neg hpn, hd]
    by_cases hlarge : 10 ≤ q
    · have hl : e.port.low = 0 := by omega
      rw [hl]
      omega
    · have hl : e.port.low = 1 := by omega
      rw [hl]
      omega
  · simp only [emit, if_neg hpn, hd]
    by_cases hlarge : 10 ≤ q
    · have hl : e.port.low = 0 := by omega
      rw [hl]
      exact Or.inl ⟨hlarge, by omega⟩
    · have hl : e.port.low = 1 := by omega
      rw [hl]
      exact Or.inr ⟨by omega, by omega⟩

/-- At a flat zero-right-gain clock the next high bit remains explicit.
It controls the exact strict-anchor image and is not the loop high bit. -/
theorem nine_zero_gain_flat_anchor {a b : Frame} (e : MotifEdge a b)
    (hInput : a.motif = [9]) (hOutput : e.outMotif = [9])
    (hbridge : e.bridge = []) (hgain : e.rightAdded = 0)
    (hflat : e.overflow = 0)
    (q : Nat) (R : List Nat) (hright : a.right = q :: R)
    (hnine : q ≠ 9) :
    ∃ q' c : Nat, ∃ R' : List Nat, c ≤ 1 ∧ b.right = q' :: R' ∧
      ((q ≤ 8 ∧ q' = 2 * q + 1 + c) ∨
        (10 ≤ q ∧ q' + 20 = 2 * q + c)) := by
  have hs := e.suffix
  rw [hright] at hs
  obtain ⟨u, Z, he, hout⟩ := head_data hs
  have hq := he.1
  have hu := he.2.2.1
  have hh := he.2.2.2.1
  have hc := singleton_nine_loop_carries (nine_loop e hInput hOutput)
  have hpo := path_overflow e.prefixPath
  change e.port.overflow = e.overflow at hpo
  have hpzero : e.port.overflow = 0 := hpo.trans hflat
  have hr := zero_gain_right_layout e hbridge hgain
  have hb : b.right = emit e.port q u.high ::
      (Z ++ (terminalExtra e.finish a.center).toList) := by
    rw [← hr, hout] <;> rfl
  refine ⟨emit e.port q u.high, u.high,
    Z ++ (terminalExtra e.finish a.center).toList, hu, hb, ?_⟩
  simp only [emit, if_pos hpzero]
  by_cases hlarge : 10 ≤ q
  · have hl : e.port.low = 0 := by omega
    rw [hl]
    exact Or.inr ⟨hlarge, by omega⟩
  · have hl : e.port.low = 1 := by omega
    rw [hl]
    exact Or.inl ⟨by omega, by omega⟩

#print axioms P196.OriginalMotifNineAnchorTransition.nine_right_anchor_sign
#print axioms P196.OriginalMotifNineAnchorTransition.nine_empty_right_center_sign
#print axioms P196.OriginalMotifNineAnchorTransition.nine_zero_gain_growth_anchor
#print axioms P196.OriginalMotifNineAnchorTransition.nine_zero_gain_flat_anchor

end P196.OriginalMotifNineAnchorTransition
