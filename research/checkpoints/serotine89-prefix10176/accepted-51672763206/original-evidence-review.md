# NineFourth: original acceptance evidence review

**PASS.** Read-only review of run `51672763206`, job `159728933520`, artifact `17803406550`, producing commit `131b566b0fff9525ee2d3c4d8f1bb16ba8e87e31`. No Lean or checker rerun occurred, 和 no original evidence or source was modified.

## Exact retained evidence

All **23** members of `proof-evidence.zip` match the names, byte counts, 和 SHA256 values in `original-artifact-manifest.json`; their extracted local bytes also match. ZIP CRC checking succeeded. All **63** entries in the original artifact bindings map match the 65-member manifest. Its two omitted entries are the two artifact-bindings index files themselves; neither omission removes target proof evidence.

| Item | Bytes | SHA256 |
|---|---:|---|
| Original new source | 5674 | `ac73df8abf0cdb3856ffdb18d8ff7e657ffb6a377b3f8b11c7b82237f5be8776` |
| Original expanded audit | 2602 | `7a023c8be86e85e0fe7df429b0d15729cb201605981d14a641ccfc74afcadbd6` |
| Original emitted object | 350200 | `66b7c309fb9ba41104dbdde0a4bea5bcfe7b436bb7218bf89652a0dde6db35cf` |
| Portable evidence ZIP | 139617 | `749a66b2204000ae894f1594d92d9dee5b68e2af1388338cc1366ab07f4a9b4d` |

The source 和 audit are unchanged from the supplied research packet. The portable ZIP is a retained subset of the original 65-member artifact, whose recorded archive SHA256 is `9cbc38e85bf2cb1d00b5ea83ee63323f8c53e337bd958ccc5fbc57de3d1b9cbb`. This review checked the portable subset against that original manifest; it did not duplicate the omitted large dependency payloads.

## Original three stages

The retained compile, replay, 和 audit JSON records exactly equal their corresponding records in `result.json`. All six raw streams match their recorded byte counts 和 SHA256 values. All three return codes are zero, with empty stderr. The object SHA256 above remains identical after compilation, before/after official replay, 和 before/after the imported audit.

Compilation 和 audit both used Lean 4.19.0 with `-j1`, `-s65536`, `-DwarningAsError=true`, `-DautoImplicit=false`, `-DElab.async=false`, 和 their correct explicit `-R` roots. The actual replay command targets only `P196.Prefix10176.NineFourth` using the pinned official checker. Each stage records 8 GiB address space, 64 MiB stack, 1200-second CPU/wall limits, CPU affinity `[0]`, 和 one thread. The producing controller sets `LEAN_NUM_THREADS=1`.

## Exact type 和 axiom evidence

The successfully compiled original audit contains three fully expanded expected-type examples, applying every binder by name:

- `P196.Prefix10176.NineFourth.physical_fourth_ge_fourteen`: 13 arguments; actual C,D,E physical rows, widths W,W,W, clock00, stated prefixes, W>=4, conclusion `14 <= C 3`.
- `P196.Prefix10176.NineFourth.iterPairs_fourth_ge_fourteen`: 9 arguments; exactly two updates of one original input, conclusion `14 <= q 3`.
- `P196.Prefix10176.NineFourth.canonical_orbit_fourth_ge_fourteen`: 15 arguments; full canonical rows at original orbit times t,t+1,t+2, conclusion `14 <= columnSum dC W 3`.

Each expected proposition is textually identical to the corresponding complete source statement after whitespace normalization. The audit stdout prints axiom lists, not `#check` types. Both compilation 和 imported audit report exactly `[propext, Quot.sound]` for each of the three endpoints. No additional axiom appears.

## Accepted imports 和 execution scope

Both dependency identities match the producing intake, preflight, original artifact manifest, installed-object manifest entries, 和 final result:

- Foundation source `ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57`; object `a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4`; original trace identity also matches.
- PhysicalTransport source `19c626fedf31702ac33e034f0308a0a398a2a5aebf48682315763206f7970d6c`; object `07d62ccc1e705ac6550fe0c748cffefe83c33516a8fc43caac26fd448f20ec8d`. No nonexistent trace is asserted.

The producing controller's dependency loop copies accepted objects/trace only. Its sole target loop performs one new compilation, one same-object replay, 和 one imported audit, preceded by a version probe. The exact original controller hash matches the manifest. Receipt counts record zero old dependency compilations/replays, zero runtime rebuilds, 和 zero proof executions during preflight/collection. Runtime checker/Lean identities match the intake.

Disposition: the original evidence supports acceptance of these three exact conditional endpoints. The separate FurtherGrowthBound module is outside this acceptance scope. P196 remains unresolved. Detailed member, stage, type, 和 identity comparisons are preserved in `original-evidence-review.json`.
