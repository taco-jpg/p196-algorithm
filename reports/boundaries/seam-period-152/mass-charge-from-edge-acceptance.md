# N152 mass charge from original edge acceptance

**LEAN-VERIFIED.**

The new bridge proves that genuine acceptance of the original modulo152 edges supplies the hypotheses of the previously verified N152 mass-charge arithmetic. In particular, every such accepted seam has phase-0 coefficient sum divisible by3. This is conditional on acceptance; the package supplies no accepted seam or decimal witness.

## Exact premises and conclusions

Let `Q : Nat → List Nat`, and suppose

```lean
∀ t, t < 152 → MovingWall.mwedgeOK 10 (N152Audit.edge152 Q t) = true
```

Define `s(t) = (Q (t % 152)).sum`, interpreted as an integer when taking the recovered integer residues. The bridge proves, for every `t < 76` and `j < 2`,

\[
s(t+76j+1)\equiv 2s(t+76j)+\operatorname{offset}(t)\pmod 9.
\]

The offsets are the existing 76-entry literal table in `LapCharge.lean`. Its recovered one-lap formula is `advance 76 s = 7*s mod9`. Applying the recovered two-lap theorem to the actual seam masses gives

\[
\sum Q(76)\equiv\sum Q(0)\pmod9,
\qquad \sum Q(0)\equiv0\pmod3.
\]

For every `t < 76`, the two corresponding phase masses are equal modulo9, and both have the checked phase residue `residues3[t]` modulo3. These conclusions require no fixed seam width. They do not identify the two seam words.

With the additional existing `N152Audit.Width18 Q` premise, the already proved quotient bounds give152 actual phase rows

\[
\sum Q(t+76j)-3q=\operatorname{residues3}[t],\quad 0\le q\le108,
\]

and76 corresponding phase-pair rows

\[
\sum Q(t)-\sum Q(t+76)=9q,\quad -36\le q\le36.
\]

Each displayed row has its own existential integer quotient. No numerical variable, row, or input is created by these Lean declarations.

## What closes the original-checker gap

`FrameProjection.lean` defines the projection from the existing `N76Construction.WidthFour.Frame` structure to the recovered mass-charge ports. It sums the actual inlet pair, the two low-exit-dependent border pieces, the high-exit-dependent prefix piece, and the two target borders; it retains both prefix and suffix acceptance flags. A kernel check compares all76 stored projections to the recovered table. The existing `frames_checked` theorem then gives the same equality for `actualFrame`. The imported namespace carries no width-four hypothesis.

`PhysicalStep.lean` proves the structural equality between the recovered decimal normalizer and `Agent120.Neutral.norm 10`. Original `localEdge` acceptance supplies the source coefficient bound and the exact `windowCondition`. The low and high exits are the actual complete source normalizations, placed in `Fin2` using the existing exit bounds. Actual prefix/suffix acceptance gives the recovered port guard. Existing border geometry and normalization lengths prove the two zipped lists have equal lengths; the complete raw-list splice supplies the remaining hypothesis of the recovered `raw_splice_step`. No carry is selected independently, and no summed recurrence is assumed.

`PhysicalLaps.lean` transports acceptance of the second lap to the canonical76 frame using the already published `localEdge_shift76_variable`, with exactly the same source and target words. Its word indices remain modulo152. Phase75 targets `Q76`; phase151 targets `Q0`. The definition of `mass` gives the genuine152-step return without assuming `Q76 = Q0`. The recovered `two_lap_root` and `two_lap_phases` theorems then apply directly.

`PhysicalExport.lean` combines those actual phase statements with the recovered literal residue table and the existing width18 quotient lemmas. The original checker supplies the coefficient bounds used in those quotient lemmas.

## Attribution and source preservation

The scalar mass law, recovered decimal normalizer,76-entry port and offset tables, one-lap formula, two-lap arithmetic, residue table, and quotient bounds were already proved in the private archive `P196 N152LapCharge`, Library ID `libfile_a961d243eb548191ad521326088cf368`. Its three source modules `LapCharge`, `RawSplice`, and `Export` are retained verbatim in the private integration workspace. They contribute11 audited endpoints; this package does not claim them as new arithmetic.

The new contribution consists of four original-checker adapter modules and12 audited endpoints. It imports the existing frame certificate, deterministic successor/window equivalence, normalization geometry, and modulo152 acceptance transport. The earlier public `N152CycleLift` mod11 alternating-charge filters are separate results.

## Verification and limits

All seven modules compiled with Lean4.19.0 and passed the pinned official `lean4checker` replay with source-matched receipts. All23 printed endpoint audits use only the allowed standard axioms. The stored finite arithmetic checks are kernel decisions. One initial `PhysicalLaps` attempt needed explicit numeral-index reduction before its final Nat/Int conversion; that failed attempt is retained privately, and the successful source is pinned separately. Total successful compiler/replay CPU time was20.259 seconds, with peak532604KiB; each invocation used one CPU and the8GiB/1200-second bounds.

This package establishes necessary conditions for original accepted seams. It does not establish feasibility or infeasibility of any fixed numerical input, complete numerical-model equivalence, a decimal Lychrel witness, an actual196 reachability theorem, or a decision about196. It changes no frozen search input and launches no solver. Any future numerical use requires a separate reviewed input. The root-owned seed-residue and reachability composition is separate from these frozen sources.

Public source root: `lean/P196/Boundaries/Seam152/LapCharge/PhysicalExport.lean`. The unchanged repository gate `python3 tools/verify.py --changed 51c470deebc1a1547fb3bef0027501d8d0ad22b9` passed: seven builds, seven fresh official kernel replays, twenty-three endpoint audits. It took107.036873 seconds wall,61.811633 CPU, with552196KiB peak child RSS. All source and registry hashes matched before and after verification.
