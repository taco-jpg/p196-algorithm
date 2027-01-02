import P196.OriginalMotifNineRightDefect

/-!
A growing preserving-nine edge cannot create a new copy at the front of
a right cap whose first coefficient is not nine. The empty right cap is
included: its original terminal contribution is never nine either.

This is a local complete-edge restriction, not a cap bound or a returned
cycle exclusion. On a supplied full Frame return, rigid-left alignment
makes the total gain equal the right gain. In a phasewise stripped
returned path, every positive gain must therefore occur at a flat step.

The two singleton adapters are literal qualified NineRightDefect reuse.
The path-overflow adapter is literal reviewed ScalarGrowthDebt reuse,
proved here from original PairPath constructors; no pending module is
imported. All other dependencies are original qualified public results.
SOURCE_ONLY_UNCOMPILED.
-/
namespace P196.OriginalMotifNineGrowthCore

open Agent107.FoldedTransducer
open P196.OriginalForwardImage
open P196.OriginalMotifCertificate
open P196.OriginalMotifCycleBudget
open P196.OriginalMotifPortBalance
open P196.OriginalMotifNineRightDefect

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

private theorem growing_nine_delay {s : State}
    (hloop : PairPath s [9] [9] s) (hg : s.overflow = 1) :
    s.delay.toNat = (9 + s.high) % 10 := by
  obtain ⟨he, _⟩ := singleton_loop_data hloop
  have hd := congrArg (fun t : State => t.delay.toNat) he.2.2.2.2
  change s.delay.toNat =
    (if s.overflow = 0 then (-1 : Int)
      else Int.ofNat ((9 + s.high) % 10)).toNat at hd
  rw [hg] at hd
  exact hd

private theorem growing_nine_non_nine_head
    {s t : State} {q : Nat} {qs ys : List Nat}
    (hloop : PairPath s [9] [9] s) (hg : s.overflow = 1)
    (hp : PairPath s (q :: qs) ys t) (hq : q ≠ 9) :
    ∃ r rs, ys = r :: rs ∧ r ≠ 9 := by
  have hc := singleton_nine_loop_carries hloop
  have hd := growing_nine_delay hloop hg
  cases hp with
  | @cons s u t q qs zs he ht =>
    refine ⟨emit s q u.high, zs, rfl, ?_⟩
    have hr := he.1
    have hu := he.2.2.1
    have hh := he.2.2.2.1
    have hem : emit s q u.high =
        (q + s.low) % 10 + s.delay.toNat := by
      unfold emit
      rw [hg]
      rfl
    rw [hem, hd]
    omega

private theorem growing_nine_terminal_not_nine
    {s : State} {c : Option Nat}
    (hloop : PairPath s [9] [9] s) (hg : s.overflow = 1)
    (ht : Terminal s c) :
    terminalExtra s c ≠ some 9 := by
  have hc := singleton_nine_loop_carries hloop
  have hd := growing_nine_delay hloop hg
  cases c with
  | none =>
    have hs : s.low = s.high := ht.2
    omega
  | some v =>
    have hv := ht.2.1
    have heven := ht.2.2.1
    have hcarry := ht.2.2.2
    have hx : terminalExtra s (some v) =
        some ((v + s.low) % 10 + s.delay.toNat) := by
      unfold terminalExtra
      rw [hg]
      rfl
    rw [hx]
    intro hbad
    have hb := Option.some.inj hbad
    rw [hd] at hb
    omega

private theorem empty_path_data {s t : State} {ys : List Nat}
    (hp : PairPath s [] ys t) : ys = [] ∧ t = s := by
  cases hp
  exact ⟨rfl, rfl⟩

private theorem no_leading_nine_power {L R : List Nat} {n : Nat}
    (hhead : L.head? ≠ some 9)
    (hlayout : L = motifPower [9] n ++ R) : n = 0 := by
  cases n with
  | zero => rfl
  | succ n =>
    have hh := congrArg List.head? hlayout
    change L.head? = some 9 at hh
    exact False.elim (hhead hh)

/-- No new right copy is born at a growing preserving-nine edge whose
literal right cap is empty or begins with a coefficient other than nine.
The complete original bridge condition is retained explicitly. -/
theorem nine_growth_core_right_gain_zero {a b : Frame}
    (e : MotifEdge a b)
    (hInput : a.motif = [9]) (hOutput : e.outMotif = [9])
    (hg : e.overflow = 1) (hbridge : e.bridge = [])
    (hcore : a.right.head? ≠ some 9) :
    e.rightAdded = 0 := by
  have hloop : PairPath e.port [9] [9] e.port := by
    simpa only [hInput, hOutput] using e.loop
  have ho : e.port.overflow = 1 := by
    have hp := path_overflow e.prefixPath
    change e.port.overflow = e.overflow at hp
    exact hp.trans hg
  have hb : b.motif = [9] := by
    simpa only [hbridge, hOutput, List.append_nil, List.nil_append] using
      e.bridge_layout
  have hhead :
      (e.outRight ++ (terminalExtra e.finish a.center).toList).head? ≠
        some 9 := by
    cases hr : a.right with
    | nil =>
      have hp : PairPath e.port [] e.outRight e.finish := by
        simpa only [hr] using e.suffix
      obtain ⟨hy, ht⟩ := empty_path_data hp
      have hterminal : Terminal e.port a.center := by
        simpa only [ht] using e.terminal
      have hn := growing_nine_terminal_not_nine hloop ho hterminal
      rw [hy, ht, List.nil_append]
      have heq : (terminalExtra e.port a.center).toList.head? =
          terminalExtra e.port a.center := by
        cases terminalExtra e.port a.center <;> rfl
      rw [heq]
      exact hn
    | cons q qs =>
      have hq : q ≠ 9 := by
        intro hq
        apply hcore
        rw [hr, hq]
        rfl
      have hp : PairPath e.port (q :: qs) e.outRight e.finish := by
        simpa only [hr] using e.suffix
      obtain ⟨r, rs, hy, hn⟩ :=
        growing_nine_non_nine_head hloop ho hp hq
      rw [hy]
      change some r ≠ some 9
      intro hh
      exact hn (Option.some.inj hh)
  apply no_leading_nine_power hhead
  simpa only [hbridge, hb, List.nil_append] using e.right_layout

/-- A full returned path supplies zero left gain and the empty bridge.
Thus a phase with a stripped right cap has zero total gain whenever its
actual original step grows. The right cap may be empty. -/
theorem returned_nine_growth_core_gain_zero
    (p : Nat) (hp : 0 < p) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j + 1)))
    (hreturn : f p = f 0) (hInitial : (f 0).motif = [9])
    (j : Nat) (hj : j < p)
    (hg : (e j hj).overflow = 1)
    (hcore : (f j).right.head? ≠ some 9) :
    (e j hj).added = 0 := by
  have hm := (returned_singleton_nine_phase_constraint
    p hp f e hreturn hInitial).1
  have hr := returning_cycle_rigid_left p f e hreturn j hj
  have ho : (e j hj).outMotif = [9] :=
    hr.2.2.2.1.trans (hm (j + 1) (by omega))
  have hne : (f (j + 1)).motif ≠ [] := by
    rw [hm (j + 1) (by omega)]
    intro h
    cases h
  have hleft := hr.2.2.1 hne
  have hright := nine_growth_core_right_gain_zero (e j hj)
    (hm j (by omega)) ho hg hr.2.1 hcore
  have hsplit := (e j hj).added_split
  rw [hleft, hright] at hsplit
  exact hsplit

/-- In a supplied full returned path with a stripped input right cap,
any positive copy gain occurs at a flat step. This is a necessary
calendar restriction, not existence or exclusion of a returned path. -/
theorem returned_nine_core_positive_gain_is_flat
    (p : Nat) (hp : 0 < p) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j + 1)))
    (hreturn : f p = f 0) (hInitial : (f 0).motif = [9])
    (j : Nat) (hj : j < p)
    (hcore : (f j).right.head? ≠ some 9)
    (hgain : 0 < (e j hj).added) :
    (e j hj).overflow = 0 := by
  have hb := (e j hj).start_valid
  by_cases hz : (e j hj).overflow = 0
  · exact hz
  · have hg : (e j hj).overflow = 1 := by omega
    have hn := returned_nine_growth_core_gain_zero
      p hp f e hreturn hInitial j hj hg hcore
    omega

#print axioms P196.OriginalMotifNineGrowthCore.nine_growth_core_right_gain_zero
#print axioms P196.OriginalMotifNineGrowthCore.returned_nine_growth_core_gain_zero
#print axioms P196.OriginalMotifNineGrowthCore.returned_nine_core_positive_gain_is_flat

end P196.OriginalMotifNineGrowthCore
