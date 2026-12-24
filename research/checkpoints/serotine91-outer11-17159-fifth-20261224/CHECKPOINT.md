# Conditional fifth coefficient for (1,7,15,9)

Status: complete Lean source draft, UNCOMPILED. No native process, dependency replay, branch activation, or workflow mutation was performed for this checkpoint. The actual source and complete intended-type audit are retained as .lean.txt files excluded from the verified build.

Research claim: p196-outer11-17159-fifth-trace-r91, announced in Serotine3605. This immutable checkpoint descends from accepted Extremal6 carrier a48cc5060ff1f4300f836390224c17ec20e0da9f. The new module imports only the already accepted PrefixObstruction and its Foundation dependency; it does not recreate accepted Scalar or Support results.

## Exact conditional objective

For an actual admissible source q of width L, put C_i = nextColumns q L i and N = nextWidth q L. Given N >= 4 and (C_0,C_1,C_2,C_3) = (1,7,15,9), the draft proves N >= 8 and C_4 <= 10. Its stronger physical endpoint preserves the same supplied source q and its actual recursive carries. The canonical wrapper uses one common n for Canonical n d W and Canonical (step n) e N. The positive-orbit wrapper requires n > 0 and t >= 1; the 196 wrapper is only its conditional specialization.

## Actual carry argument retained in the source

Write low_i = carry q i and back_i = carry q (L-i).

1. Target widths 4, 5, and 6 contradict symmetry respectively at indices 0, 1, and 2. Width 7 would have odd center coefficient 9, contradicting admissibility. Thus N >= 8. Outer coefficient 1 excludes no-overflow; the actual final carry is 1 and L >= 7.
2. The outer physical equation gives q_0 = 10 and low_1 = 1. The first two interior emissions and opposite carry transitions give exactly three alternatives:
   - q_1 = 6, low_2 = 0, back_2 = 0, extended q L 2 = 9, q_2 = 9, low_3 = 0, back_3 = 0;
   - q_1 = 6, low_2 = 0, back_2 = 1, extended q L 2 = 8, q_2 = 18, low_3 = 1;
   - q_1 = 15, low_2 = 1, back_2 = 1, extended q L 2 = 9, q_2 = 18, low_3 = 1.
3. The actual third emission C_3 = 9 and its backward transition force either q_3 = 0, low_4 = 0, back_3 = 0, or q_3 = 9, low_4 = 1, back_3 = back_4 = 1.
4. The delayed high digit for C_4 is (q_3 + back_4) mod 10. It is at most 1 in both alternatives. The low output digit is at most 9, giving C_4 <= 10.

The private width lemma is used by the physical result. Five public endpoints are listed in endpoints.json; no extra generic classification endpoint was added. The audit contains five complete explicit example types, using the same statements and actual theorem applications, followed by five axiom queries.

## Sharpness and research scope

Root reported Serotine3661 computational evidence that the bound 10 is attained by seed 9300050082990931: first palindrome at step 8, overflow clock 10001000, U prefix (1,7,15,9,10,4,7,10,16,...) and Q prefix (11,2,7,2,7,9,0,9,16,...). The reported residue constraints are that each of the nine orbit values is zero modulo 11 and nonzero modulo 3. This author did not rerun that computation. direct196_frontier owns the separate literal Lean certificate. This evidence is not represented as a verified theorem in this checkpoint.

Consequently the conditional fifth bound does not itself eliminate the residual row. Neither occurrence on the 196 orbit, a first-hit exclusion, nor a P196 verdict is claimed.

## Verification state and recovery

No Lean diagnostics exist for this new module because compilation has not been attempted. The source contains complete proof terms with no sorry, admit, custom axiom declaration, or native_decide. That source inspection is not a compilation certificate. Actual strict compilation, same-object official replay, and the full imported type/axiom audit remain unperformed. Root owns later packaging and any finite verification activation.

All mathematical work needed to resume is in sources/OuterOne17159Fifth.lean.txt; audit/ImportedAudit.lean.txt contains the complete intended interfaces. STATUS.json records exact content pins. Both prior Extremal failures and its final acceptance remain in the parent ancestry. There are no new failed approaches or unresolved mathematical subcases in this draft; any future actual Lean error must be retained and repaired against these exact original bytes.

## Metadata correction in the combined verification packet

The original 2251 checkpoint prose misread the shorthand zero11/nonzero3 as coefficient counts. The correct claim is orbit(n,t) % 11 = 0 and orbit(n,t) % 3 != 0 for each t <= 8. This correction is reflected above and agrees with the full literal type at e75b3e5a5b551a91315e514a280354ee29a67a65. Both mathematical sources and both imported type audits remain byte-for-byte unchanged. No native acceptance is inferred from this correction.
