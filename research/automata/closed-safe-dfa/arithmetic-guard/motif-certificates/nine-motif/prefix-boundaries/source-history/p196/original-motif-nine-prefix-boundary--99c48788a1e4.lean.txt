import P196.OriginalMotifNineReturnSigns

/-!
Exact original prefix boundary for a preserving-nine growth clock.
The four path/loop adapters are literal qualified NineReturnSigns reuse.
The acyclicity predicate below is an OPEN research obligation, not a theorem.
A separate finite JavaScript probe is exploratory and supplies no Lean credit.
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

/-- This is only the formal statement of the open all-size prefix obligation. -/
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

#print axioms P196.OriginalMotifNinePrefixBoundary.preserving_nine_growth_prefix_last
#print axioms P196.OriginalMotifNinePrefixBoundary.motif_nine_growth_prefix_last

end P196.OriginalMotifNinePrefixBoundary
