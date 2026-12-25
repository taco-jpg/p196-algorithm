# Accepted N152 families are disjoint from the orbit of196

**LEAN-VERIFIED; the unchanged public integration gate passed.** Every ordinary orbit starting from an accepted N152 seed is divisible by3 at every time. Every iterate of196 is nonzero modulo3. Consequently the two orbits never intersect.

This restricts the exact rec0/U20/V3 construction. It does not prove or disprove the conjecture about196, and it does not rule out decimal Lychrel numbers within the construction. A successful N152 certificate would address general decimal existence while remaining disjoint from196.

## Exact theorem

For `Q : Nat → List Nat`, assume the original acceptance condition

```lean
∀ t, t < 152 → MovingWall.mwedgeOK 10 (N152Audit.edge152 Q t) = true
```

For every natural `a`, `k`, `n`, and `t`, the main endpoint proves

```lean
Lychrel196.orbit (N76CycleLift.seed Q a k) n ≠ Lychrel196.orbit 196 t
```

There is no fixed seam width, independently chosen carry, separately assumed mass recurrence, or numerical solver premise. The time indices are independent and unbounded. All admissible repeat counts `a,k ≥ 2` are covered; the arithmetic statement also holds for other natural repeat counts. The premise keeps source indices modulo152, phase75→`Q76`, and phase151→`Q0`.

## Exact seed formula

The seed is the published value `Agent120.Neutral.val 10 (word (pieces 0) (Q 0) a k)`. The word consists of raw pair coefficients. The existing value-congruence theorem applies directly to those lists.

At phase0, the published root, outer band, inner band, and center have sums386,180,24, and 20. Both seam paddings are empty. The imported complete rooted-word mass identity gives

\[
\operatorname{sum}(\operatorname{word}_0)
=792+360a+2\operatorname{sum}(Q_0)+48k.
\]

The existing base10 value law gives

\[
\operatorname{seed}(Q,a,k)\equiv2\operatorname{sum}(Q_0)+3k\pmod9,
\qquad
\operatorname{seed}(Q,a,k)\equiv2\operatorname{sum}(Q_0)\pmod3.
\]

These identities hold for arbitrary seam lists and repeat counts, before imposing edge acceptance.

## Physical connection and orbit separation

`N152LapCharge.Physical.first152_mass_root` derives `sum(Q0) %3 = 0` from the actual first152 original acceptances. It uses actual normalization exits, the complete list splice, checked original frame projection, and genuine second-lap closure. The main result obtains mass zero from that theorem.

Substitution into the seed formula gives `3 ∣ seed Q a k`. The existing `Agent423.TemporalResidues.orbit_preserves_divisor99`, instantiated at the divisor3 of99, preserves divisibility through every ordinary decimal step. The existing `Agent315.TemporalColumn99.not_dvd3_orbit196` excludes divisibility by3 at every actual196 iterate. Equality of any two such orbit terms is impossible.

## Modules and attribution

| Module | Endpoints | Role |
|---|---:|---|
| `SeedResidue` | 4 | Exact word mass, seed residues, conditional root separation |
| `OrbitSeparation` | 3 | Imported divisor transport applied to all future seed iterates |
| `AcceptedSeparation` | 3 | Original acceptance supplies mass zero; complete separation |

The generic word-mass and value laws come from `PaperLength.ReturnGates`. The seed and literal fixture come from `N76CycleLift.Assembly` and `N76AssemblyMod11.Data`. The physical mass result comes from `N152LapCharge.PhysicalLaps`. Generic divisor transport and 196 residue exclusion remain attributed to their existing modules. This package supplies their exact composition for this construction, including the complete seed formula and arbitrary future times.

## Verification and consequence

All three sources compiled with Lean4.19.0 and passed fresh official `lean4checker` replay. All ten printed endpoint audits use only `propext`, `Classical.choice`, and `Quot.sound`. The first seed-source attempt encountered a missing existing dependency object while it was compiling; the identical source passed after the dependency completed. The failed import attempt is retained privately. No new axiom or kernel bypass is used.

Independent review covers the exact seed, physical dependency, quantifiers, and scope. Public relocation changes import paths only. The unchanged `python3 tools/verify.py --changed c20cd850cde6158243f316616a16fa2742689913` gate passed all three builds, three fresh official kernel replays, and ten endpoint axiom audits: 103.768546 seconds wall time, 48.364146 CPU seconds, and 469488 KiB peak child memory.

Further N152 search cannot establish membership of196 in this family. Research specifically directed at196 must account for this obstruction. The result does not identify an alternative compatible construction, provide a decimal Lychrel witness, or decide whether196 ever reaches a palindrome. These proofs launch no numerical query and change no frozen input.
