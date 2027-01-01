# WideMaskClosure verification and scope

- Source blob: `29690f87d09f168579a122dfbb58d8407b8bb754`.
- Worker replay: Lean 4.19.0, `lean --stdin`, exit 0, seven axiom reports.
- `bounded_of_not`, `live_threshold`, `closed_nonempty`, `selected_unbounded_of_closed`, and `finite_threshold_iff`: only propext, Classical.choice, Quot.sound.
- `uniform_bound`: propext only.
- `threshold_selected_live`: axiom-free.
- Independent root replay: exact blob hash matched; Lean 4.19 strict warningAsError compile and official lean4checker exit 0; all seven endpoints verified with only standard allowed axioms.

For a finite family of word classes, with a unique class key and a concrete successor of nondecreasing width, an unbounded bad-output class is dead. Any class having arbitrarily long transitions to a dead class is also dead. A remaining unbounded class gives a nonempty closed sublanguage above one finite global width threshold. Conversely, if all physical trajectories grow without bound in width, the existence of any nonempty closed sublanguage specified by class-dependent minimum widths is equivalent to a surviving unbounded class. The finite-threshold reduction does not assume regularity; finite graph products can decide the unbounded path predicates for regular mask classes.

No surviving class has been established for an actual decimal candidate. This is a conditional synthesis criterion, **not** a proof of decimal Lychrel existence or of the 196 conjecture.

Numeric exploration (not Lean-certified): `3eb2bd62d85e54634ed1eaca790159be373135d5` implements a conservative threshold propagation on exact full physical pair-history masks. A 133-key, 361984-arc generated candidate had no retained threshold class in the run; one product was capped, so this is not an exhaustive no-go result. The theorem itself has no numerical cutoff.
