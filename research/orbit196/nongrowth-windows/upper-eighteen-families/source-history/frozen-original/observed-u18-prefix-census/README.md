# Observed U18 prefix obstruction: finite diagnostic and source-only Lean draft

Status: COMPUTATIONAL_ONLY; Lean compilation, same-object official replay, imported literal audit and independent source review are pending. This packet does not supply a proof or disproof of P196.

## Exact literal-196 census

Two independent exact implementations (ordinary decimal digit-array addition in C++, and Python libmpdec Decimal with traps for rounding and inexactness) traversed the orbit from seed 196 at every age 0 through 100000 inclusive, plus six further steps to inspect all eligible candidates. The 12000-step C++ result independently agrees with the earlier Python integer pass, which found no U18 hit. This is not a claim of unbounded nonoccurrence.

Both exact implementations give width 41490 at age 100000, 1035 rows with head paired sum 11, 41 of those with second paired sum 7, and exactly three with prefix [11,7,18]. No numeric palindrome was observed within the bounded census. Each of the three has the six actual growth flags 100100, G at t+3 starts [11,9], and D at t+6 has the first three sums at most 9.

| U age | U width | D first three sums | First D coefficient > 9 (zero-based) | Value | D total coefficients > 9 |
|---:|---:|---|---:|---:|---:|
| 27306 | 11338 | 8,7,6 | 7 | 11 | 5028 |
| 28306 | 11755 | 8,7,5 | 8 | 13 | 5218 |
| 74286 | 30836 | 8,7,6 | 5 | 10 | 13800 |

These are genuine literal orbit occurrences in an exact computation, not a formal Lean theorem of occurrence. Any proposed unconditional exclusion of this three-column U18 prefix or of that prefix with the six-clock, G-head and D-first-three-small conditions is therefore contradicted by the bounded diagnostic. All three actual rows have a later high coefficient; none is an observed first-palindrome branch. The stronger independent eight-ancestor control is separately published at 65d7f0c50c5d6ea4e0c99174dc9db06beae8c9de.

## New conditional proof targets

At each observed U, take the exact first 9, 10 and 8 coefficients respectively. Enumerate both independent high-inner carry values at every one of six forward steps, giving 64 possibilities per source prefix. This is an overapproximation; no independent port schedule is asserted realizable. For every one of those possibilities, the terminal head is 8 and the same fixed coefficient is high:

- [11,7,18,10,8,9,6,16,10]: index 7 is 11 (36 paths) or 12 (28 paths).
- [11,7,18,12,11,9,2,1,13,12]: index 8 is 11 (44), 12 (4), or 13 (16).
- [11,7,18,1,14,9,9,8]: index 5 is 10 (64).

Thus the source-only Lean draft imports the existing actual_forward_admitted theorem in P196.Agent104P620Witness.ActualPrefix, obtains membership in the finite forward projection by induction while preserving the same physical iterPairs trajectory and width, and uses kernel decide for the three finite checks. Head 8 rules out the special overflow BadWord arm; the high coefficient rules out the all-low arm. Each proposed theorem is conditional on the exact prefix of any admissible word, with no extra phase assumption. The age labels are names only: no formal membership in the actual196 orbit has been asserted. The literal audit keeps all three full signatures. No accepted provider was rebuilt or replayed.

## Reproduction

Extract u18_exact_packet.tar.gz in a scratch directory, then run:

    c++ -O3 -std=c++17 u18_census.cpp -o u18_census
    ./u18_census 12000
    ./u18_census 100000
    python decimal_oracle.py 100000 > decimal100000.json
    python port_diagnostic.py

The archive includes the exact source files, both C++ outputs, complete Python JSON, initial Lean draft and port diagnostic output. Source and output hashes are in MANIFEST.json. The public Lean source is also stored outside the active build as ObservedU18Prefix.lean.in. The attempted local toolchain lookup found no Lean executable; direct GitHub network access from this scratch container was unavailable. No compiler, replay or audit invocation is claimed, and no main/catalog change was made.

## Next proof obligation

Use existing checked prefix providers, not another generic ancestry proof. Obtain independent review and a single isolated native verification route for the three conditional endpoints. This does not cover all possible longer U18 prefixes or all ages. A genuine unbounded proof must rule out the entire relevant terminal BadWord frontier, including physical controls with finite incoming history. A finite census or a finite prefix check alone cannot close P196.
