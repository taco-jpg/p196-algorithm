import P196.OriginalMotifNineRightDefect

/-!
Exact input resources consumed by a flat singleton-nine stock birth.
Every gained nine comes from an original coefficient four, nine, or
fourteen. The input sum has an exact boundary-carry correction.
The complete edge adapter retains the entire residual cap, original
suffix path, full intermediate state, true center and all edge fields.
This supplies a local resource identity, not a full-return exclusion.

The path-overflow and singleton-loop adapters are literal credited
reuse of NineCoreBirth / qualified NineRightDefect constructions.
The flat preimage classification and its complete prefix consumer are new.
SOURCE_ONLY_UNCOMPILED. No actual196 attachment or global bound.
-/
namespace P196.OriginalMotifNineFlatPreimage

open Agent107.FoldedTransducer
open P196.OriginalForwardImage
open P196.OriginalMotifCertificate
open P196.OriginalMotifPortBalance

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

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
    (hp : PairPath s xs ys t) :
    xs.length = ys.length := by
  induction hp with
  | nil s => rfl
  | cons he ht ih => exact congrArg Nat.succ ih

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

private theorem flat_nine_step {s t : State} {q : Nat}
    (he : Transition s q t) (hf : s.overflow = 0)
    (hl : s.low ≤ 1) (ho : emit s q t.high = 9) :
    (q = 4 ∨ q = 9 ∨ q = 14) ∧ t.low ≤ 1 ∧
      q + 5 * s.low + 5 * t.high =
        9 + 5 * t.low + 5 * s.high := by
  have hq := he.1
  have hh := he.2.2.1
  have hhigh := he.2.2.2.1
  have hlow := congrArg State.low he.2.2.2.2
  change t.low = (q + s.low) / 10 at hlow
  have houtput : (q + s.low) % 10 + (q + t.high) % 10 = 9 := by
    simpa only [emit, if_pos hf] using ho
  refine ⟨?_, ?_, ?_⟩ <;> omega

/-- A complete original flat path whose every output is nine has this
exact source alphabet and input-sum boundary balance. The explicit
initial low-carry bound is propagated along the original transitions. -/
theorem flat_nine_preimage {s t : State} {xs ys : List Nat}
    (hp : PairPath s xs ys t) :
    s.overflow = 0 → s.low ≤ 1 →
    (∀ q, q ∈ ys → q = 9) →
    (∀ q, q ∈ xs → q = 4 ∨ q = 9 ∨ q = 14) ∧
      xs.sum + 5 * s.low + 5 * t.high =
        9 * xs.length + 5 * t.low + 5 * s.high := by
  induction hp with
  | nil s =>
    intro _ _ _
    constructor
    · intro q hq
      cases hq
    · simp only [List.sum_nil, List.length_nil, Nat.mul_zero,
        Nat.zero_add]
      omega
  | @cons s t u q xs ys he ht ih =>
    intro hf hl h9
    have hhead : emit s q t.high = 9 :=
      h9 (emit s q t.high) (by simp)
    have htail : ∀ r, r ∈ ys → r = 9 := by
      intro r hr
      exact h9 r (by simp only [List.mem_cons]; exact Or.inr hr)
    have hstep := flat_nine_step he hf hl hhead
    have hnext := congrArg State.overflow he.2.2.2.2
    change t.overflow = s.overflow at hnext
    obtain ⟨halphabet, hbalance⟩ := ih (hnext.trans hf) hstep.2.1 htail
    constructor
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hstep.1
      · exact halphabet r hr
    · have hlocal := hstep.2.2
      simp only [List.sum_cons, List.length_cons]
      omega

private theorem path_split_output {s t : State} {xs ys : List Nat}
    (hp : PairPath s xs ys t) :
    ∀ A B : List Nat, ys = A ++ B →
      ∃ u : State, ∃ X Y : List Nat,
        xs = X ++ Y ∧ PairPath s X A u ∧ PairPath u Y B t := by
  induction hp with
  | nil s =>
    intro A B hAB
    cases A with
    | nil =>
      change ([] : List Nat) = B at hAB
      subst B
      exact ⟨s, [], [], rfl, PairPath.nil s, PairPath.nil s⟩
    | cons a A =>
      change ([] : List Nat) = a :: (A ++ B) at hAB
      cases hAB
  | @cons s t u q xs ys he ht ih =>
    intro A B hAB
    cases A with
    | nil =>
      refine ⟨s, [], q :: xs, rfl, PairPath.nil s, ?_⟩
      change emit s q t.high :: ys = B at hAB
      rw [← hAB]
      exact PairPath.cons he ht
    | cons a A =>
      change emit s q t.high :: ys = a :: (A ++ B) at hAB
      have hh := (List.cons.inj hAB).1
      have hrest := (List.cons.inj hAB).2
      obtain ⟨v, X, Y, hxy, hpre, hsuf⟩ := ih A B hrest
      refine ⟨v, q :: X, Y, ?_, ?_, hsuf⟩
      · simpa only [List.cons_append] using congrArg (List.cons q) hxy
      · simpa only [hh] using PairPath.cons he hpre

private theorem nine_power_length (n : Nat) :
    (motifPower [9] n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (9 :: motifPower [9] n).length = n + 1
    simp only [List.length_cons, ih]

private theorem nine_power_members (n : Nat) :
    ∀ q, q ∈ motifPower [9] n → q = 9 := by
  induction n with
  | zero =>
    intro q hq
    cases hq
  | succ n ih =>
    intro q hq
    change q ∈ 9 :: motifPower [9] n at hq
    rcases List.mem_cons.mp hq with rfl | hq
    · rfl
    · exact ih q hq

/-- The exact literal prefix consumed by a flat nine-stock gain.
The residual suffix path reaches the same original finish state.
Every original center and overflow condition stays in the supplied edge.
No bound on the cap, prefix length, or gain is assumed. -/
theorem nine_flat_gain_preimage {a b : Frame} (e : MotifEdge a b)
    (hInput : a.motif = [9]) (hOutput : e.outMotif = [9])
    (hflat : e.overflow = 0) (hbridge : e.bridge = []) :
    ∃ u : State, ∃ P R : List Nat,
      a.right = P ++ R ∧
      P.length = e.rightAdded ∧
      PairPath e.port P (motifPower [9] e.rightAdded) u ∧
      PairPath u R b.right e.finish ∧
      (∀ q, q ∈ P → q = 4 ∨ q = 9 ∨ q = 14) ∧
      P.sum + 5 * e.port.low + 5 * u.high =
        9 * P.length + 5 * u.low + 5 * e.port.high := by
  have hport : e.port.overflow = 0 := by
    have hp := path_overflow e.prefixPath
    change e.port.overflow = e.overflow at hp
    exact hp.trans hflat
  have hfinish : e.finish.overflow = 0 :=
    (path_overflow e.suffix).trans hport
  have hextra : terminalExtra e.finish a.center = none := by
    unfold terminalExtra
    rw [hfinish] <;> rfl
  have hb : b.motif = [9] := by
    simpa only [hbridge, hOutput, List.append_nil, List.nil_append] using
      e.bridge_layout
  have hlayout : e.outRight = motifPower [9] e.rightAdded ++ b.right := by
    simpa only [hbridge, hb, hextra, Option.toList_none,
      List.nil_append, List.append_nil] using e.right_layout
  have hloop : PairPath e.port [9] [9] e.port := by
    simpa only [hInput, hOutput] using e.loop
  have hc := singleton_nine_loop_carries hloop
  obtain ⟨u, P, R, hright, hpre, hsuf⟩ :=
    path_split_output e.suffix (motifPower [9] e.rightAdded) b.right hlayout
  have hlen : P.length = e.rightAdded :=
    (path_length hpre).trans (nine_power_length e.rightAdded)
  have hresource := flat_nine_preimage hpre hport
    (by omega : e.port.low ≤ 1) (nine_power_members e.rightAdded)
  exact ⟨u, P, R, hright, hlen, hpre, hsuf, hresource⟩

#print axioms P196.OriginalMotifNineFlatPreimage.flat_nine_preimage
#print axioms P196.OriginalMotifNineFlatPreimage.nine_flat_gain_preimage

end P196.OriginalMotifNineFlatPreimage
