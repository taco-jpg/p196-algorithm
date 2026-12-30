# N76DeterministicSuccessor

The original N76 checker has an exact deterministic successor interface. For every `t < 456` and arbitrary finite source/target seams:

```lean
mwedgeOK 10 (localEdge t Q Z) = true ↔ seamGuards t Q ∧ Z = nextSeam t Q
```

## Exact reconstruction

The imported `seamLow` and `seamHigh` normalize the actual source seam from the original physical inlets. Their digits and outgoing carries determine `middleWindow t Q`, including the extra coefficient caused by growth alignment. The reconstructed successor is

```lean
((middleWindow t Q).drop (seamMove t)).take Q.length
```

The five components of `seamGuards` retain source coefficients at most18, the actual fixed-prefix match, the exact left window-boundary match, the exact right window-boundary match, and the actual fixed-suffix match. Cropping alone does not establish acceptance. The reverse implication recovers the complete original `mwedgeOK` condition.

## Width and complete-list correctness

`WidthControl` derives source bounds from the accepted original checker. The existing complete-list window equivalence equates a source middle of length `Q.length + 1` with a target middle of length `Z.length + 1`. Exact length cancellation proves `Z.length = Q.length`. Induction gives the common width of phases0 through75; modulo76 indexing gives the cyclic width statement.

`nextSeam_length` proves the reconstruction has the source length using the original fixed-border geometry; it requires no coefficient bound. The acceptance equivalence retains both window-boundary equations, then reconstructs the complete middle through take/drop. Empty seams and zero right trims are covered. No discarded coefficient is left unconstrained. Uniqueness of an accepted successor and acceptance of every guarded reconstructed successor follow.

## Constructive use and scope

An attempted original N76 family can now be reconstructed from a single initial seam, checking its exact guards at every step. A cycle still requires the original phase75-to-phase0 closure. The existing N76CycleLift theorem supplies the all-time consequence after those obligations are met. No initial seam satisfying them is supplied here.

The earlier original window equivalence retained the target seam as an unknown list. This package supplies explicit extraction and uniqueness, reusing its normalization, fixed geometry, original checker soundness and all-time lift unchanged. Candidate trials and their possible exclusions are separate obligations; no numerical search outcome is claimed by this package.

## Verification

Both private modules compiled and independently kernel-replayed under Lean4.19.0, one CPU,8GiB and 1200-second limits. All nine registered endpoints use only `propext` and `Quot.sound`. Independent semantic reviews cover width preservation and complete guarded reconstruction. Only import lines changed in the public candidate. The unmodified official gate `python3 tools/verify.py --changed e02059f6254c77a47bbace6e481af6c2600af04f` passed: two public builds, two independent official kernel replays and nine registered endpoint audits. It completed in99.769 seconds, peak child RSS460380 KiB, under the same per-process limits. Source hashes matched at both ends. Independent import-only packaging, registry and report review passed.

The first NextSeam draft failed to expose the existing seam-movement bound to `omega`. The failed draft and one-line proof repair are preserved privately; theorem statements and guards are unchanged.
