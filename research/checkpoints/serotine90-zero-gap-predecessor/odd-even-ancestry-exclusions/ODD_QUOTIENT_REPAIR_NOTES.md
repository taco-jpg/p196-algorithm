# Odd ancestry: actual three-site quotient repair

Status: complete source-only repair; independent peer review pending; no native acceptance claim.

Original candidate4fabb7e018fbb2d62bfd2a1e2394dad10a66a56b, run51782404112/job160084627612 produced the complete saved log de95d3cc7a3b51a40b9db6478a3406dad95f0b7e. Odd0251 failed at90:40,133:40,146:40. Each failing goal was a local y-case deduction in one of the two private delayed-output lemmas. The reported constraints retained quotient terms for c,5+c or14+c. All three complete error contexts were read before this repair.

Repaired source:ae5215f52d6f0a627a90ac389535ab6a7ce1c153 (21,798 UTF-8 bytes;587 split lines).
Baseline:0251e125cfc3f3ce34c1f70c93e7a07984e5451a.
Exact reversible three-stage delta:d69f2db1bd267fe4343ae94e496704d2075914fa.

## Exact change

Only the three local proofs of hycases are expanded. Inside each, the existing hc:c≤1 is isolated to derive c=0∨c=1. Each branch uses the equality-hypothesis form `subst hc0` or `subst hc1`, followed by an explicit `change` for the now-literal decimal residue. The actual equation hh2:c=(y+d)/10 和 d≤1 remain available.

| Original site | c0 normalized emission | c1 normalized emission | Result |
| --- | --- | --- | --- |
| 90 | y%10=9 | y%10+1=9 | y9 / y18 |
| 133 | y%10+5=7 | y%10+6=7 | y2 / y11 |
| 146 | (y+1)%10+4=7 | (y+1)%10+5=7 | y2 / y11 |

The c0 quotient gives y≤9 where needed. The c1 quotient together with d≤1 gives9≤y. These isolated bounds, y≤18 和 the normalized emission determine the stated residue branch. The final conclusions use explicit Or.inl/Or.inr; the outer proof retains its original y-case split 和 final delayed-output deduction.

No variable-form substitution is reintroduced at the carry split. The previous deterministic hb0/hb1/hc1 substitutions remain exact. The already-normalized559 branch b1 is unchanged.

## Preservation

- Exactly three local replacements in two existing private bodies.
- Every declaration header remains byte-exact.
- All other22 declaration blocks remain byte-exact.
- The complete suffix beginning growth_small_outer, including the physical wrapper 和 public four-edge theorem, remains byte-exact.
- Sole Foundation import, all options, namespace 和 sole audit remain byte-exact.
- Local maxHeartbeats remains2,000,000.
- No helper, assumption, output case, existence claim or mathematical scope is added.
- Full inverse restores every byte of0251; all saved artifacts receive exact readbacks.

The same original run built Even25fafd successfully with standard source axioms, but did not reach the first official replay/acceptance. Even source is not edited. Its compiled status is kept separate from acceptance.

This repair addresses the actual three local failures with concrete normalization; no runtime improvement or global failure localization is asserted.

Native invocations0; ref mutations0; artifact payload acquisitions0. The six-source consolidation plan remains suspended for this actual diagnostic task.
