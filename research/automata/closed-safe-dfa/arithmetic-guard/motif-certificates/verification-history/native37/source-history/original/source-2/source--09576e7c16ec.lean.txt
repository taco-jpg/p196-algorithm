import P196.OriginalMotifNineReturnSigns

/-!
Exact original prefix boundary for a preserving-nine growth clock.
The four path/loop adapters are literal qualified NineReturnSigns reuse.
The prior prefix-only acyclicity candidate is refuted by the existing P53 data.
The final theorem supplies its missing current-PairPath projection; this file
does not import or replay the old full MultiwallRecharge/Valid theorem suite.
-/
namespace P196.OriginalMotifNinePrefixBoundary

open Agent107.FoldedTransducer
open P196.OriginalForwardImage
open P196.OriginalMotifCertificate
open P196.OriginalMotifPortBalance (portDelay transition_mass_balance)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-- Exact original prefix projection, without a suffix or terminal assumption. -/
def NinePrefixTransition (xs ys : List Nat) : Prop :=
  ∃ h : Nat, h ≤ 1 ∧ ∃ s : State,
    PairPath (initial h) xs ys s ∧ PairPath s [9] [9] s

/-- The prior prefix-only candidate, refuted below by the existing P53 witness. -/
def NinePrefixAcyclic : Prop :=
  ∀ (p : Nat) (xs : Nat → List Nat), 0 < p → xs p = xs 0 →
    (∀ j, j < p → NinePrefixTransition (xs j) (xs (j + 1))) → False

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

private theorem path_last_transition {s t : State} {xs ys : List Nat}
    (hp : PairPath s xs ys t) :
    xs ≠ [] → ∃ (L : List Nat) (q : Nat) (u : State),
      xs = L ++ [q] ∧ Transition u q t := by
  induction hp with
  | nil s =>
    intro hne
    exact False.elim (hne rfl)
  | @cons s t u q xs ys he ht ih =>
    intro hne
    cases xs with
    | nil =>
      cases ht
      exact ⟨[], q, s, rfl, he⟩
    | cons r rs =>
      obtain ⟨L, v, w, hx, hv⟩ := ih (by intro h; cases h)
      exact ⟨q :: L, v, w, congrArg (fun Z => q :: Z) hx, hv⟩

/-- Every original preserving-nine growth prefix ends in an actual coefficient9. -/
theorem preserving_nine_growth_prefix_last
    (h : Nat) (s : State) (xs ys : List Nat)
    (hp : PairPath (initial h) xs ys s)
    (hloop : PairPath s [9] [9] s) (hgrowth : h = 1) :
    ∃ L : List Nat, xs = L ++ [9] := by
  have hne : xs ≠ [] := by
    intro hx
    have hp0 := hp
    rw [hx] at hp0
    have hs : s = initial h := by
      cases hp0
      rfl
    obtain ⟨he, _⟩ := singleton_loop_data hloop
    have hstarted := congrArg State.started he.2.2.2.2
    change s.started = true at hstarted
    rw [hs] at hstarted
    change (false : Bool) = true at hstarted
    cases hstarted
  obtain ⟨L, q, u, hx, he⟩ := path_last_transition hp hne
  have ho := path_overflow hp
  change s.overflow = h at ho
  have hsone : s.overflow = 1 := ho.trans hgrowth
  have hsn : s.overflow ≠ 0 := by omega
  have hu := congrArg State.overflow he.2.2.2.2
  change s.overflow = u.overflow at hu
  have hun : u.overflow ≠ 0 := by omega
  have hd := congrArg State.delay he.2.2.2.2
  change s.delay =
    (if u.overflow = 0 then -1 else Int.ofNat ((q + s.high) % 10)) at hd
  rw [if_neg hun] at hd
  have hn := congrArg Int.toNat hd
  change s.delay.toNat = (q + s.high) % 10 at hn
  have hdelay := nine_port_delay hloop
  rw [if_neg hsn] at hdelay
  have hvalue : s.delay.toNat = 9 * s.low := by
    simpa only [portDelay, if_neg hsn] using hdelay
  have hc := singleton_nine_loop_carries hloop
  have hq := he.1
  have hq9 : q = 9 := by omega
  exact ⟨L, by simpa only [hq9] using hx⟩

/-- The boundary obstruction applies directly to the unchanged complete edge. -/
theorem motif_nine_growth_prefix_last {a b : Frame}
    (e : MotifEdge a b) (hInput : a.motif = [9])
    (hOutput : e.outMotif = [9]) (hgrowth : e.overflow = 1) :
    ∃ L : List Nat, a.left = L ++ [9] := by
  have hloop : PairPath e.port [9] [9] e.port := by
    simpa only [hInput, hOutput] using e.loop
  exact preserving_nine_growth_prefix_last e.overflow e.port
    a.left e.outLeft e.prefixPath hloop hgrowth

#print axioms P196.OriginalMotifNinePrefixBoundary.NinePrefixTransition
#print axioms P196.OriginalMotifNinePrefixBoundary.NinePrefixAcyclic
#print axioms P196.OriginalMotifNinePrefixBoundary.preserving_nine_growth_prefix_last
#print axioms P196.OriginalMotifNinePrefixBoundary.motif_nine_growth_prefix_last

/-- Literal cut53 projection of the existing MultiwallRecharge P53 witness. -/
private def p53Rows : List (List Nat) := [
[10, 4, 6, 6, 7, 12, 9, 16, 16, 13, 0, 2, 10, 17, 7, 0, 18, 6, 5, 18, 4, 18, 14, 9, 14, 16, 9, 5, 10, 6, 5, 7, 1, 12, 10, 17, 8, 0, 2, 8, 16, 6, 6, 15, 5, 7, 9, 14, 0, 13, 12, 9, 9],
[1, 5, 10, 12, 13, 10, 3, 7, 14, 11, 4, 2, 3, 9, 15, 7, 9, 15, 11, 14, 13, 13, 14, 5, 5, 12, 6, 15, 6, 7, 11, 12, 8, 4, 4, 9, 16, 8, 2, 10, 15, 13, 12, 12, 11, 12, 17, 4, 5, 4, 7, 2, 9],
[2, 11, 1, 6, 8, 1, 7, 15, 9, 3, 9, 4, 7, 9, 10, 16, 9, 11, 4, 10, 8, 8, 9, 11, 11, 4, 14, 10, 13, 15, 3, 5, 17, 8, 9, 9, 12, 17, 5, 1, 12, 8, 6, 6, 4, 6, 15, 9, 10, 8, 14, 5, 9],
[5, 2, 3, 12, 16, 2, 15, 10, 9, 7, 18, 8, 15, 9, 1, 14, 0, 3, 10, 0, 17, 17, 9, 3, 3, 10, 9, 2, 8, 11, 7, 11, 14, 18, 9, 9, 5, 15, 11, 3, 4, 17, 12, 12, 8, 13, 11, 0, 1, 18, 8, 12, 9],
[10, 4, 7, 5, 13, 6, 11, 1, 9, 16, 16, 18, 10, 9, 4, 8, 1, 7, 0, 2, 15, 15, 9, 7, 7, 0, 9, 5, 17, 2, 16, 3, 10, 17, 9, 9, 12, 11, 3, 7, 9, 15, 6, 5, 18, 7, 3, 1, 3, 16, 18, 4, 9],
[1, 5, 11, 12, 9, 10, 8, 3, 11, 6, 14, 16, 10, 0, 14, 12, 9, 8, 7, 2, 8, 12, 5, 17, 14, 7, 9, 14, 13, 10, 9, 10, 4, 9, 8, 0, 3, 5, 5, 10, 17, 5, 12, 11, 14, 16, 10, 4, 4, 10, 16, 13, 14],
[2, 11, 3, 6, 0, 1, 17, 7, 2, 14, 9, 14, 1, 2, 9, 5, 9, 17, 14, 4, 17, 4, 12, 15, 9, 16, 9, 9, 8, 2, 0, 1, 9, 18, 16, 0, 6, 10, 11, 1, 15, 12, 5, 4, 10, 14, 1, 9, 9, 1, 14, 8, 9],
[5, 2, 7, 12, 0, 3, 14, 15, 5, 9, 0, 9, 3, 4, 18, 11, 9, 15, 9, 10, 14, 10, 5, 12, 0, 13, 9, 9, 17, 4, 0, 3, 9, 17, 13, 1, 13, 1, 3, 4, 11, 5, 11, 9, 1, 9, 3, 18, 18, 3, 8, 18, 9],
[10, 4, 15, 4, 1, 7, 9, 11, 11, 18, 0, 18, 6, 9, 17, 4, 0, 12, 0, 2, 10, 1, 12, 4, 2, 7, 0, 0, 15, 9, 0, 7, 9, 15, 7, 4, 6, 3, 6, 9, 2, 12, 2, 9, 3, 18, 7, 17, 17, 7, 17, 16, 9],
[1, 5, 10, 10, 5, 8, 17, 1, 4, 11, 9, 9, 15, 16, 7, 12, 4, 3, 3, 2, 3, 2, 4, 7, 6, 9, 7, 0, 6, 5, 10, 7, 17, 5, 13, 11, 10, 9, 9, 15, 11, 5, 5, 11, 12, 12, 16, 15, 16, 15, 15, 15, 6],
[2, 11, 1, 1, 11, 17, 14, 3, 9, 3, 0, 0, 12, 13, 16, 4, 9, 6, 6, 4, 6, 4, 8, 14, 12, 18, 14, 0, 12, 11, 0, 16, 14, 12, 7, 4, 2, 0, 0, 12, 3, 11, 11, 3, 6, 6, 14, 12, 14, 12, 12, 11, 14],
[5, 2, 3, 3, 3, 16, 9, 7, 18, 6, 0, 1, 5, 8, 13, 9, 18, 12, 12, 8, 12, 8, 17, 9, 6, 18, 9, 2, 5, 3, 2, 13, 10, 5, 15, 8, 4, 0, 1, 4, 8, 3, 3, 7, 12, 13, 9, 6, 10, 6, 6, 4, 9],
[10, 4, 6, 6, 7, 12, 9, 16, 16, 13, 0, 2, 10, 17, 7, 0, 18, 6, 5, 18, 4, 18, 14, 9, 14, 16, 9, 5, 10, 6, 5, 7, 1, 12, 10, 17, 8, 0, 2, 8, 16, 6, 6, 15, 5, 7, 9, 14, 0, 13, 12, 9, 9]
]

private def p53Traces : List (List State) := [
[⟨1, 1, 0, 0, true⟩, ⟨1, 0, 0, 4, true⟩, ⟨1, 0, 0, 6, true⟩, ⟨1, 0, 0, 6, true⟩, ⟨1, 0, 1, 8, true⟩, ⟨1, 1, 1, 3, true⟩, ⟨1, 1, 1, 0, true⟩, ⟨1, 1, 1, 7, true⟩, ⟨1, 1, 1, 7, true⟩, ⟨1, 1, 0, 3, true⟩, ⟨1, 0, 0, 0, true⟩, ⟨1, 0, 1, 3, true⟩, ⟨1, 1, 1, 1, true⟩, ⟨1, 1, 0, 7, true⟩, ⟨1, 0, 0, 7, true⟩, ⟨1, 0, 1, 1, true⟩, ⟨1, 1, 0, 8, true⟩, ⟨1, 0, 0, 6, true⟩, ⟨1, 0, 1, 6, true⟩, ⟨1, 1, 0, 8, true⟩, ⟨1, 0, 1, 5, true⟩, ⟨1, 1, 1, 9, true⟩, ⟨1, 1, 1, 5, true⟩, ⟨1, 1, 1, 0, true⟩, ⟨1, 1, 1, 5, true⟩, ⟨1, 1, 0, 6, true⟩, ⟨1, 1, 0, 9, true⟩, ⟨1, 0, 1, 6, true⟩, ⟨1, 1, 0, 0, true⟩, ⟨1, 0, 0, 6, true⟩, ⟨1, 0, 0, 5, true⟩, ⟨1, 0, 0, 7, true⟩, ⟨1, 0, 1, 2, true⟩, ⟨1, 1, 1, 3, true⟩, ⟨1, 1, 1, 1, true⟩, ⟨1, 1, 0, 7, true⟩, ⟨1, 0, 0, 8, true⟩, ⟨1, 0, 0, 0, true⟩, ⟨1, 0, 0, 2, true⟩, ⟨1, 0, 1, 9, true⟩, ⟨1, 1, 0, 6, true⟩, ⟨1, 0, 0, 6, true⟩, ⟨1, 0, 1, 7, true⟩, ⟨1, 1, 0, 5, true⟩, ⟨1, 0, 0, 5, true⟩, ⟨1, 0, 1, 8, true⟩, ⟨1, 0, 1, 0, true⟩, ⟨1, 1, 0, 4, true⟩, ⟨1, 0, 1, 1, true⟩, ⟨1, 1, 1, 4, true⟩, ⟨1, 1, 0, 2, true⟩, ⟨1, 1, 0, 9, true⟩, ⟨1, 1, 0, 9, true⟩],
[⟨0, 0, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 0, 1, -1, true⟩],
[⟨0, 0, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 0, 1, -1, true⟩],
[⟨0, 0, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 1, 0, -1, true⟩],
[⟨1, 1, 0, 0, true⟩, ⟨1, 0, 0, 4, true⟩, ⟨1, 0, 0, 7, true⟩, ⟨1, 0, 1, 6, true⟩, ⟨1, 1, 0, 3, true⟩, ⟨1, 0, 1, 7, true⟩, ⟨1, 1, 0, 1, true⟩, ⟨1, 0, 1, 2, true⟩, ⟨1, 0, 1, 0, true⟩, ⟨1, 1, 1, 7, true⟩, ⟨1, 1, 1, 7, true⟩, ⟨1, 1, 1, 9, true⟩, ⟨1, 1, 0, 0, true⟩, ⟨1, 1, 0, 9, true⟩, ⟨1, 0, 0, 4, true⟩, ⟨1, 0, 0, 8, true⟩, ⟨1, 0, 0, 1, true⟩, ⟨1, 0, 0, 7, true⟩, ⟨1, 0, 0, 0, true⟩, ⟨1, 0, 1, 3, true⟩, ⟨1, 1, 1, 6, true⟩, ⟨1, 1, 0, 5, true⟩, ⟨1, 1, 0, 9, true⟩, ⟨1, 0, 0, 7, true⟩, ⟨1, 0, 0, 7, true⟩, ⟨1, 0, 0, 0, true⟩, ⟨1, 0, 0, 9, true⟩, ⟨1, 0, 1, 6, true⟩, ⟨1, 1, 0, 7, true⟩, ⟨1, 0, 1, 3, true⟩, ⟨1, 1, 0, 6, true⟩, ⟨1, 0, 1, 4, true⟩, ⟨1, 1, 1, 1, true⟩, ⟨1, 1, 1, 8, true⟩, ⟨1, 1, 1, 0, true⟩, ⟨1, 1, 1, 0, true⟩, ⟨1, 1, 1, 3, true⟩, ⟨1, 1, 0, 1, true⟩, ⟨1, 0, 0, 3, true⟩, ⟨1, 0, 1, 8, true⟩, ⟨1, 0, 1, 0, true⟩, ⟨1, 1, 0, 5, true⟩, ⟨1, 0, 0, 6, true⟩, ⟨1, 0, 1, 6, true⟩, ⟨1, 1, 0, 8, true⟩, ⟨1, 0, 0, 7, true⟩, ⟨1, 0, 0, 3, true⟩, ⟨1, 0, 0, 1, true⟩, ⟨1, 0, 1, 4, true⟩, ⟨1, 1, 1, 7, true⟩, ⟨1, 1, 0, 8, true⟩, ⟨1, 0, 1, 5, true⟩, ⟨1, 0, 1, 0, true⟩],
[⟨0, 0, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩],
[⟨0, 0, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 0, 1, -1, true⟩],
[⟨0, 0, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 1, 0, -1, true⟩],
[⟨1, 1, 0, 0, true⟩, ⟨1, 0, 1, 5, true⟩, ⟨1, 1, 0, 5, true⟩, ⟨1, 0, 0, 4, true⟩, ⟨1, 0, 0, 1, true⟩, ⟨1, 0, 1, 8, true⟩, ⟨1, 0, 1, 0, true⟩, ⟨1, 1, 1, 2, true⟩, ⟨1, 1, 1, 2, true⟩, ⟨1, 1, 0, 8, true⟩, ⟨1, 0, 1, 1, true⟩, ⟨1, 1, 0, 8, true⟩, ⟨1, 0, 1, 7, true⟩, ⟨1, 0, 1, 0, true⟩, ⟨1, 1, 0, 7, true⟩, ⟨1, 0, 0, 4, true⟩, ⟨1, 0, 1, 1, true⟩, ⟨1, 1, 0, 2, true⟩, ⟨1, 0, 0, 0, true⟩, ⟨1, 0, 1, 3, true⟩, ⟨1, 1, 0, 0, true⟩, ⟨1, 0, 1, 2, true⟩, ⟨1, 1, 0, 2, true⟩, ⟨1, 0, 0, 4, true⟩, ⟨1, 0, 0, 2, true⟩, ⟨1, 0, 0, 7, true⟩, ⟨1, 0, 0, 0, true⟩, ⟨1, 0, 1, 1, true⟩, ⟨1, 1, 0, 5, true⟩, ⟨1, 1, 0, 9, true⟩, ⟨1, 0, 0, 0, true⟩, ⟨1, 0, 1, 8, true⟩, ⟨1, 0, 1, 0, true⟩, ⟨1, 1, 0, 5, true⟩, ⟨1, 0, 0, 7, true⟩, ⟨1, 0, 0, 4, true⟩, ⟨1, 0, 0, 6, true⟩, ⟨1, 0, 0, 3, true⟩, ⟨1, 0, 0, 6, true⟩, ⟨1, 0, 0, 9, true⟩, ⟨1, 0, 1, 3, true⟩, ⟨1, 1, 0, 2, true⟩, ⟨1, 0, 0, 2, true⟩, ⟨1, 0, 0, 9, true⟩, ⟨1, 0, 1, 4, true⟩, ⟨1, 1, 0, 8, true⟩, ⟨1, 0, 1, 8, true⟩, ⟨1, 1, 1, 8, true⟩, ⟨1, 1, 0, 7, true⟩, ⟨1, 0, 1, 8, true⟩, ⟨1, 1, 1, 8, true⟩, ⟨1, 1, 0, 6, true⟩, ⟨1, 1, 0, 9, true⟩],
[⟨0, 0, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩],
[⟨0, 0, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩],
[⟨0, 0, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 1, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 0, 1, -1, true⟩]
]

private def p53Cuts : List State := [⟨1, 1, 0, 9, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨1, 0, 1, 0, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨1, 1, 0, 9, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 0, 1, -1, true⟩]

private def p53Growth (n : Nat) : Nat := [1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0].getD n 0
private def p53Word (n : Nat) : List Nat := p53Rows.getD n []
private def p53Cut (n : Nat) : State := p53Cuts.getD n (initial 0)
private def p53Trace (n : Nat) : List State := p53Traces.getD n []

/-- The old certificate checker, with its soundness transported to current PairPath. -/
private def p53Check (s t : State) : List Nat → List Nat → List State → Bool
  | [], [], [] => decide (s = t)
  | a :: as, b :: bs, p :: ps =>
      decide (Transition s a p) && decide (emit s a p.high = b) && p53Check p t as bs ps
  | _, _, _ => false

private theorem p53_check_sound (s t : State) (as bs : List Nat) (ps : List State)
    (h : p53Check s t as bs ps = true) : PairPath s as bs t := by
  induction as generalizing s bs ps with
  | nil =>
    cases bs <;> cases ps <;> simp [p53Check] at h
    subst t
    exact PairPath.nil s
  | cons a as ih =>
    cases bs with
    | nil => simp [p53Check] at h
    | cons b bs =>
      cases ps with
      | nil => simp [p53Check] at h
      | cons p ps =>
        simp only [p53Check, Bool.and_eq_true, decide_eq_true_eq] at h
        rw [← h.1.2]
        exact PairPath.cons h.1.1 (ih p bs ps h.2)

private theorem p53_checked :
    ∀ j : Fin 12,
      p53Growth j.val ≤ 1 ∧
      p53Check (initial (p53Growth j.val)) (p53Cut j.val)
        (p53Word j.val) (p53Word (j.val + 1)) (p53Trace j.val) = true ∧
      Transition (p53Cut j.val) 9 (p53Cut j.val) ∧
      emit (p53Cut j.val) 9 (p53Cut j.val).high = 9 := by
  decide

private theorem p53_step (j : Nat) (hj : j < 12) :
    NinePrefixTransition (p53Word j) (p53Word (j + 1)) := by
  obtain ⟨hg, hp, hl, he⟩ := p53_checked ⟨j, hj⟩
  refine ⟨p53Growth j, hg, p53Cut j,
    p53_check_sound (initial (p53Growth j)) (p53Cut j)
      (p53Word j) (p53Word (j + 1)) (p53Trace j) hp, ?_⟩
  have hloop : PairPath (p53Cut j) [9]
      [emit (p53Cut j) 9 (p53Cut j).high] (p53Cut j) :=
    PairPath.cons hl (PairPath.nil (p53Cut j))
  simpa only [he] using hloop

/-- Existing P53 exterior data gives a genuine current-PairPath prefix return.
No terminal right cap or complete MotifEdge return is asserted. -/
theorem p53_prefix_cycle :
    ∃ xs : Nat → List Nat, xs 12 = xs 0 ∧
      (∀ j, j ≤ 12 → (xs j).length = 53) ∧
      (∀ j, j < 12 → NinePrefixTransition (xs j) (xs (j + 1))) := by
  refine ⟨p53Word, ?_, ?_, p53_step⟩
  · decide
  · intro j hj
    have h : ∀ i : Fin 13, (p53Word i.val).length = 53 := by decide
    exact h ⟨j, by omega⟩

/-- Prefix-only acyclicity fails; complete suffix and terminal data are essential. -/
theorem not_nine_prefix_acyclic : ¬ NinePrefixAcyclic := by
  intro h
  obtain ⟨xs, hclose, _hwidth, hstep⟩ := p53_prefix_cycle
  exact h 12 xs (by omega) hclose hstep

#print axioms P196.OriginalMotifNinePrefixBoundary.p53_prefix_cycle
#print axioms P196.OriginalMotifNinePrefixBoundary.not_nine_prefix_acyclic

end P196.OriginalMotifNinePrefixBoundary
