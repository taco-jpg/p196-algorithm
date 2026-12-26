# Resume21 exact prerequisite-only CI

This candidate changes one active workflow relative to the frozen full Resume21 source candidate. The complete existing policy/source/ref guard and all 22 fixture commands are retained byte-for-byte inside a strict child shell, with the unchanged two-minute fixture limit. The outer shell preserves the child's failure through pipefail and tee. Protected rules-only is unchanged. A distinct final check requires the exact ordered test counts, 22 plain OK summaries and 4,072 tests.

All intake, toolchain installation, checker and target native steps are removed from this workflow. No policy, Lean source, audit, fixture, reader, registry or original acceptance predicate changes. The full native workflow remains preserved exactly in the immutable parent and is recoverable by the three literal inverses. It may run only through a separately reviewed successor after fresh owner gates.

The always artifact step preserves original prerequisite and rules logs on failure. It does not create a success receipt after a failed guard, test or rule. The new prerequisites-only receipt explicitly does not claim native or canonical acceptance. Original21/full53/84 successful actions remain reuse-only; no proof action runs in this candidate.
