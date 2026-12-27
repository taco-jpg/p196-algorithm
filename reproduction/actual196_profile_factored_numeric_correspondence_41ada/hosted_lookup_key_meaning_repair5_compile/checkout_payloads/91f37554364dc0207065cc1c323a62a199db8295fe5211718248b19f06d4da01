import P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCollectorReverse

/-! Least reachability for the fixed native incoming-profile quotient.
The selected Rc relation is contained in an existing supported witness.
All original finishing sources and the same DFA/safety witness are retained.
The predecessor formula is not asserted to be one ordinary DIMACS clause. -/
namespace Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.RcLeastWitness
open Agent107.FoldedDFA
open NativeVendor NativeEncodingCompleteness FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

abbrev profileRep : Nat → Nat := IncomingProfile.Quotient.Table.rep

/-- Actual finite native paths, already indexed by the accepted representative.
Only the fixed native rows are used; this is not an arbitrary closure predicate. -/
inductive Reach {N : Nat} (M : DFA N) : Nat → Fin N → Fin N → Prop where
  | initial : Reach M (profileRep 0) M.start M.start
  | step {i letter target out : Nat} {a b : Fin N}
      (hi : i < 45) (hl : letter < 19)
      (hrow : (target, out) ∈ stepRows i letter)
      (previous : Reach M (profileRep i) a b) :
      Reach M (profileRep target) (M.step a letter) (M.step b out)

def Seed {N : Nat} (M : DFA N) (target : Nat) (a b : Fin N) : Prop :=
  target = profileRep 0 ∧ a = M.start ∧ b = M.start

/-- A real previous Rc cell and both original DFA transitions.
The native target is the representative itself, not an unproved alias. -/
def NativePredecessor {N : Nat} (M : DFA N)
    (rc : Nat → Fin N → Fin N → Prop)
    (target : Nat) (p p' : Fin N) : Prop :=
  profileRep target = target ∧
    ∃ i, i < 45 ∧ ∃ letter, letter < 19 ∧ ∃ out,
      (target, out) ∈ stepRows i letter ∧
        ∃ a b : Fin N, rc (profileRep i) a b ∧
          M.step a letter = p ∧ M.step b out = p'

/-- The finite route/input support formula for the existing target-input list.
Its last two conjuncts remain a conjunction; no numeric clause is invented. -/
def RoutePredecessor {N : Nat} (M : DFA N)
    (y : Nat → Nat → Fin N → Fin N → Prop)
    (target : Nat) (p p' : Fin N) : Prop :=
  ∃ letter, (target, letter) ∈ IncomingProfile.Quotient.Table.targetInputPairs ∧
    ∃ a : Fin N, y target letter a p' ∧ M.step a letter = p

/-- Leastness relative to any existing direct witness for these exact rows. -/
theorem reach_subset {N : Nat} (M : DFA N)
    (rc : Nat → Fin N → Fin N → Prop)
    (last : Nat → Nat → Fin N → Prop)
    (h : IncomingProfile.DirectRows M (fun i => rc (profileRep i)) last)
    {target : Nat} {a b : Fin N} (hr : Reach M target a b) :
    rc target a b := by
  induction hr with
  | initial => exact h.initial
  | @step i letter target out a b hi hl hrow previous ih =>
    exact h.step i hi letter hl (target, out) hrow a b
      (M.step a letter) (M.step b out) ih rfl rfl

/-- An exact seed-or-last-native-step decomposition of the chosen relation.
Incoming compatibility redirects the original last target to its representative. -/
theorem reach_unfold {N : Nat} (M : DFA N)
    (target : Nat) (a b : Fin N) :
    Reach M target a b ↔
      Seed M target a b ∨ NativePredecessor M (Reach M) target a b := by
  constructor
  · intro h
    cases h with
    | initial => exact Or.inl ⟨rfl, rfl, rfl⟩
    | @step i letter target out a b hi hl hrow previous =>
      have ht : target < 45 :=
        (native_step_rows_sound i letter hi hl (target, out) hrow).1.2
      have hrt : profileRep target < 45 :=
        IncomingProfile.Quotient.Table.rep_retraction.bounded target ht
      have hfixed : profileRep (profileRep target) = profileRep target :=
        IncomingProfile.Quotient.Table.rep_retraction.idempotent target ht
      have hrow' : (profileRep target, out) ∈ stepRows i letter :=
        (IncomingProfile.Table.compatible.incoming i hi letter hl
          target (profileRep target) ht hrt hfixed.symm out).1 hrow
      exact Or.inr ⟨hfixed, i, hi, letter, hl, out, hrow',
        a, b, previous, rfl, rfl⟩
  · intro h
    rcases h with ⟨ht, ha, hb⟩ | hp
    · subst target
      subst a
      subst b
      exact Reach.initial
    · rcases hp with ⟨hfixed, i, hi, letter, hl, out, hrow,
        a0, b0, previous, hin, hout⟩
      have hn : Reach M (profileRep target)
          (M.step a0 letter) (M.step b0 out) :=
        Reach.step hi hl hrow previous
      simpa only [hfixed, hin, hout] using hn

/-- No native row enters INIT, so every nonseed INIT cell can be false. -/
theorem reach_initial_iff {N : Nat} (M : DFA N) (a b : Fin N) :
    Reach M (profileRep 0) a b ↔ a = M.start ∧ b = M.start := by
  constructor
  · intro h
    rcases (reach_unfold M (profileRep 0) a b).1 h with hs | hp
    · exact hs.2
    · rcases hp with ⟨_, i, hi, letter, hl, out, hrow,
        _a0, _b0, _previous, _hin, _hout⟩
      have hpos : 0 < profileRep 0 :=
        (native_step_rows_sound i letter hi hl (profileRep 0, out) hrow).1.1
      change 0 < 0 at hpos
      exact False.elim (Nat.lt_irrefl 0 hpos)
  · rintro ⟨rfl, rfl⟩
    exact Reach.initial

/-- Shrinking to Reach preserves forward closure and every original finish.
The old last-output witness is retained at this stage. -/
theorem reach_direct_rows {N : Nat} (M : DFA N)
    (rc : Nat → Fin N → Fin N → Prop)
    (last : Nat → Nat → Fin N → Prop)
    (h : IncomingProfile.DirectRows M (fun i => rc (profileRep i)) last) :
    IncomingProfile.DirectRows M (fun i => Reach M (profileRep i)) last := by
  refine ⟨Reach.initial, ?_, ?_, ?_, h.last_output⟩
  · intro i hi letter hl row hrow a b p p' hr hin hout
    rcases row with ⟨target, out⟩
    have hn : Reach M (profileRep target)
        (M.step a letter) (M.step b out) :=
      Reach.step hi hl hrow hr
    simpa only [hin, hout] using hn
  · intro i hi slot hs row hrow he a b hr hf
    exact h.short i hi slot hs row hrow he a b
      (reach_subset M rc last h hr) hf
  · intro i hi slot hs row hrow out he a b hr hf
    exact h.long i hi slot hs row hrow out he a b
      (reach_subset M rc last h hr) hf

/-- Reuse the accepted direct-to-quotient translation and its canonical ORs. -/
theorem reach_rows {N : Nat} (M : DFA N)
    (rc : Nat → Fin N → Fin N → Prop)
    (group : List Nat → Fin N → Fin N → Prop)
    (z : List Nat → Nat → Fin N → Fin N → Prop)
    (y : Nat → Nat → Fin N → Fin N → Prop)
    (last : Nat → Nat → Fin N → Prop)
    (h : IncomingProfile.Quotient.Rows M profileRep rc group z y last) :
    ∃ z' : List Nat → Nat → Fin N → Fin N → Prop,
      IncomingProfile.Quotient.Rows M profileRep (Reach M)
        (SourceUnion.groupFromRc (Reach M)) z'
        (IncomingProfile.Quotient.routesFromZ profileRep z') last := by
  have hd := IncomingProfile.Quotient.direct_of_rows M profileRep
    IncomingProfile.Table.compatible IncomingProfile.Quotient.Table.rep_retraction
    rc group z y last h
  exact IncomingProfile.Quotient.rows_of_direct M profileRep (Reach M) last
    (reach_direct_rows M rc last hd)

/-- Decompose a Reach cell using the exact existing finite route domain.
This holds for any collectors satisfying the new Reach rows. -/
theorem reach_route_predecessor {N : Nat} (M : DFA N)
    (group : List Nat → Fin N → Fin N → Prop)
    (z : List Nat → Nat → Fin N → Fin N → Prop)
    (y : Nat → Nat → Fin N → Fin N → Prop)
    (last : Nat → Nat → Fin N → Prop)
    (h : IncomingProfile.Quotient.Rows M profileRep (Reach M) group z y last)
    (target : Nat) (p p' : Fin N) (hr : Reach M target p p') :
    Seed M target p p' ∨ RoutePredecessor M y target p p' := by
  rcases (reach_unfold M target p p').1 hr with hs | hp
  · exact Or.inl hs
  · rcases hp with ⟨hfixed, i, hi, letter, hl, out, hrow,
      a, b, previous, hin, hout⟩
    have ht : target < 45 :=
      (native_step_rows_sound i letter hi hl (target, out) hrow).1.2
    have htr : IncomingProfile.Quotient.Triple profileRep target letter out :=
      ⟨ht, hfixed, hl, i, hi, hrow⟩
    have hm : profileRep i ∈
        IncomingProfile.Quotient.qSourceSet profileRep target letter out :=
      (IncomingProfile.Quotient.qSourceSet_mem_iff profileRep
        (profileRep i) target letter out).2 ⟨i, hi, hrow, rfl⟩
    have happ : IncomingProfile.Quotient.Application profileRep
        (IncomingProfile.Quotient.qSourceSet profileRep target letter out) out :=
      ⟨target, letter, htr, rfl⟩
    have hg := h.collect_sources _ ⟨out, happ⟩ (profileRep i) hm a b previous
    have hz := h.output _ out happ a b p' hg hout
    have hy := h.route target letter out htr a p' hz
    exact Or.inr ⟨letter,
      (IncomingProfile.Quotient.Table.targetInputPairs_mem_iff target letter).2
        ⟨out, htr⟩,
      a, hy, hin⟩

/-- Preserve the same DFA, all finish rows, active-coordinate support and
accepted reverse collectors while choosing the smaller Reach relation. -/
theorem supported_least_rows {N K : Nat} (M : DFA N)
    (rc : Nat → Fin N → Fin N → Prop)
    (group : List Nat → Fin N → Fin N → Prop)
    (z : List Nat → Nat → Fin N → Fin N → Prop)
    (y : Nat → Nat → Fin N → Fin N → Prop)
    (last : Nat → Nat → Fin N → Prop)
    (h : IncomingProfile.Quotient.Rows M profileRep rc group z y last)
    (hactive : ∀ i a b, rc i a b → a.val < K ∧ b.val < K) :
    ∃ z' : List Nat → Nat → Fin N → Fin N → Prop,
    ∃ last' : Nat → Nat → Fin N → Prop,
      IncomingProfile.Quotient.Rows M profileRep (Reach M)
        (SourceUnion.groupFromRc (Reach M)) z'
        (IncomingProfile.Quotient.routesFromZ profileRep z') last' ∧
      ProfileSupport K (Reach M) (SourceUnion.groupFromRc (Reach M)) z'
        (IncomingProfile.Quotient.routesFromZ profileRep z') last' ∧
      CollectorReverse.ReverseCollectorRows (Reach M)
        (SourceUnion.groupFromRc (Reach M)) z'
        (IncomingProfile.Quotient.routesFromZ profileRep z') ∧
      (∀ i a b, Reach M i a b → rc i a b) ∧
      (∀ i a b, Reach M i a b →
        Seed M i a b ∨ RoutePredecessor M
          (IncomingProfile.Quotient.routesFromZ profileRep z') i a b) := by
  have hd := IncomingProfile.Quotient.direct_of_rows M profileRep
    IncomingProfile.Table.compatible IncomingProfile.Quotient.Table.rep_retraction
    rc group z y last h
  obtain ⟨qz, hq⟩ := reach_rows M rc group z y last h
  have hreachActive : ∀ i a b, Reach M i a b → a.val < K ∧ b.val < K := by
    intro i a b hr
    exact hactive i a b (reach_subset M rc last hd hr)
  obtain ⟨hrows, hsupport⟩ := guarded_collectors M profileRep (Reach M)
    (SourceUnion.groupFromRc (Reach M)) qz
    (IncomingProfile.Quotient.routesFromZ profileRep qz) last hq hreachActive
  refine ⟨restrictZ K qz, restrictLast K last, hrows, hsupport,
    CollectorReverse.canonical_reverse_rows (Reach M) (restrictZ K qz), ?_, ?_⟩
  · intro i a b hr
    exact reach_subset M rc last hd hr
  · intro i a b hr
    exact reach_route_predecessor M (SourceUnion.groupFromRc (Reach M))
      (restrictZ K qz) (IncomingProfile.Quotient.routesFromZ profileRep (restrictZ K qz))
      (restrictLast K last) hrows i a b hr

/-- A simultaneous witness on the same already normalized/reset DFA.
The original global-safety raw assignment is retained unchanged. INIT-only
and route-predecessor support concern this selected Rc witness, not every
old satisfying assignment. Local predecessor support alone is not a claim
that arbitrary satisfying assignments have no disconnected cycles. -/
theorem concrete_profile_least_witness {N K : Nat} (M : DFA N)
    (hn : ReachableNormal M K) (hc : Closed M) (hs : Safe M) :
    CanonicalTail (resetTail M K) K ∧
    ∃ z : List Nat → Nat → Fin N → Fin N → Prop,
    ∃ last : Nat → Nat → Fin N → Prop,
    ∃ raw : Fin N → MonitorState → Bool,
      IncomingProfile.Quotient.Rows (resetTail M K) profileRep
        (Reach (resetTail M K)) (SourceUnion.groupFromRc (Reach (resetTail M K)))
        z (IncomingProfile.Quotient.routesFromZ profileRep z) last ∧
      ProfileSupport K (Reach (resetTail M K))
        (SourceUnion.groupFromRc (Reach (resetTail M K))) z
        (IncomingProfile.Quotient.routesFromZ profileRep z) last ∧
      checkSafetyRows (booleanOfDFA (resetTail M K)) raw = true ∧
      ProfileGuards K (Reach (resetTail M K))
        (SourceUnion.groupFromRc (Reach (resetTail M K))) z
        (IncomingProfile.Quotient.routesFromZ profileRep z) last ∧
      (∀ a m, CutoffGuard K a (raw a m = true)) ∧
      CollectorReverse.ReverseCollectorRows (Reach (resetTail M K))
        (SourceUnion.groupFromRc (Reach (resetTail M K))) z
        (IncomingProfile.Quotient.routesFromZ profileRep z) ∧
      (∀ a b, Reach (resetTail M K) (profileRep 0) a b ↔
        a = (resetTail M K).start ∧ b = (resetTail M K).start) ∧
      (∀ i a b, Reach (resetTail M K) i a b →
        Seed (resetTail M K) i a b ∨ RoutePredecessor (resetTail M K)
          (IncomingProfile.Quotient.routesFromZ profileRep z) i a b) := by
  obtain ⟨htail, rc, z, last, raw, hrows, hsupport, hsafety, _hguards, hraw⟩ :=
    concrete_profile_witness M hn hc hs
  obtain ⟨z', last', hrows', hsupport', hreverse', _hsubset, hpred⟩ :=
    supported_least_rows (resetTail M K) rc (SourceUnion.groupFromRc rc) z
      (IncomingProfile.Quotient.routesFromZ profileRep z) last hrows hsupport.rc_active
  have hrawActive : ∀ a m, raw a m = true → a.val < K := by
    intro a m hp
    rcases hraw a m with ha | hn
    · exact ha
    · exact False.elim (hn hp)
  have hguards' := guards_of_support (Reach (resetTail M K))
    (SourceUnion.groupFromRc (Reach (resetTail M K))) z'
    (IncomingProfile.Quotient.routesFromZ profileRep z') last' raw hsupport' hrawActive
  exact ⟨htail, z', last', raw, hrows', hsupport', hsafety, hguards'.1,
    hraw, hreverse', fun a b => reach_initial_iff (resetTail M K) a b, hpred⟩

#print axioms reach_subset
#print axioms reach_unfold
#print axioms reach_initial_iff
#print axioms reach_direct_rows
#print axioms reach_rows
#print axioms reach_route_predecessor
#print axioms supported_least_rows
#print axioms concrete_profile_least_witness
end Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.RcLeastWitness
