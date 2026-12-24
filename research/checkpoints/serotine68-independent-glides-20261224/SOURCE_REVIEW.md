# Independent complement glide formalization

Status: source-only draft. Eight endpoint proof bodies 和 nine explicit-type audit examples are saved; no Lean command or finite experiment has been run for this module. Carry18 was reported accepted by parent in run51668838721. Its frozen source remains unchanged here.

## Original statement 和 novelty

Source: `reports/Agent14ParityFlip.md`, together with `calculation/decimal_frontier/lattice_kinks/code/agent14_complement_twist.py`, functions `glides` 和 `complement_carry_glides`. Read through `git show HEAD` in the sparse repository at commit `47d9057dc02ac0b07aa08ad4a562e0fe93115c2f`.

The exact source predicate quantifies every `t < p` 和 `j < m`, with independent shifts `dt < p`, `dx < m`. It requires coefficient sum18 和 original two-pass incoming carry sum1. Overflow preservation is separate in the source. The complete published list is rec0/rec1 `(2,5),(6,15)`; rec2 `(4,24)`; p12/m9 empty.

Existing K1Twist, CentreDisplacement, 和 StoredComplementCarries restrict spatial displacement to the arithmetic-centre formula. They do not classify independent shifts. Main-tree searches found no complete independent classifier using the original lattice declarations. W20ScalarGauge proves two particular physical transports, while PaperRootedSymmetry proves a different state-conditioned digit-permutation classification. Parent68 checked Serotine history through3342, confirmed scope from88 event2684, 和 claimed `p196-k1-independent-shift-complement-glide-classification`, fence1.

## Source contract

`IndependentComplementGlides.lean` imports the original StoredComplementCarries module. `CoefficientGlide` 和 `CoefficientCarryGlide` are literal propositions over existing `Lat.row` 和 `twoPassCarry`; no new lattice, row table, recurrence, or executable mismatch checker is defined.

All8 endpoints take arbitrary natural `d,s`, including zero. Generic `all_mis_mod_iff` reduces their residues modulo the original `p,m`, using existing `mis_congr`. Generic `coefficientGlide_iff_all_mis` reuses accepted `mis_zero_iff_pointwise` 和 `row_length_of_shape`, preserving both row dimensions.

Four private closed kernel proofs check precisely the original published complete reduced lists through `Lat.mis`. They are verification obligations in the draft, not executed evidence. They enumerate neither new lattices nor new exterior candidates. No carry table is recomputed.

The carry endpoints reuse the existing `steadyComplement_of_coefficients`, all original shapes, the accepted reset witnesses, 和 the existing alternating-clock preservation proof. All successful independent time residues are even; rec2's period 和 overflow word are definitionally the same as rec0's. The public carry predicate itself contains no inserted clock premise. Audit examples expand the complete coefficient/carry quantifiers, so a hidden weakening would fail the exact-type checks.

## Required minimal export

`public-helper-export.patch` removes only `private` from the existing `steadyComplement_of_coefficients` declaration. Its proof 和 type are unchanged. This patch is a future-gate input; it has not been applied to the accepted source. A complete proposed exported-source copy is supplied separately as `StoredComplementCarries.public-helper.lean.txt`. The audit includes the exact existing helper type.

Frozen Stored source:7758 bytes, SHA256 `cb9ce728fe55069d9957cccea04198ffd3965a604619e08abcc6558108d13c30`.

Proposed public-helper copy:7750 bytes, SHA256 `a4a4ac3cc37b64a806e334185bea533302af87f201574c96580e6ae75d9a4a71`.

## Mathematical significance 和 remaining limit

The new rec2 positive glide `(4,24)` is outside the arithmetic-centre slice: advance4 has growth2 和 centre shift1. The generic independent classifier can constrain physical-window comparisons before the actual centre relation is imposed. It proves no physical-window premise, finite-centre existence,196 entry, or nonpalindromic infinite orbit.

A generic finite-cut reset bridge would duplicate existing accepted results: `IncomingCarry.carryIn_actual_interval`, `PaperPeriodicCarry.first_period_sync`, `local_left`, `local_right`, `PaperIsolatedInterfaces.finite_left`, `actual_finite_step`, 和 `PaperPeriodicCarry.ordinary_periodic_step`. The remaining physical obligation is an actual row/centre/overflow-clock interval invariant with adequate reset margins, which remains within88/75/72 ownership.

## Recovery 和 verification state

Complete source is in `work/P196/K1Finite/IndependentComplementGlides.lean`; complete audit is in `gate/AuditIndependentComplementGlides.lean`. This checkpoint 和 `/tmp/serotine68-glides` contain exact copies. Functions-store keys `r68_independent_glides_source_text` 和 `r68_independent_glides_audit_text` preserve reset recovery payloads. A transient full-disk write truncated the workspace audit; the complete4147-byte audit was subsequently restored from the preserved payload.

No new theorem is accepted until the original strict Lean build, canonical same-object replay, full explicit-type audit, 和 axiom audit succeed. No source statement was weakened to avoid those checks.
