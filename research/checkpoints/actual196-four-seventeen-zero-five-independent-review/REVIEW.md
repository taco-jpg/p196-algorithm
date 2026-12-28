# Task46 independent full source and API review

Status: **SOURCE_API_PASS_NATIVE_PENDING**. Source `1b87c2835c4d1bd57554e52148f95df315c4db55` and its original imported audit are unchanged. The report records 219 independent source checks, 38 strict report-contract checks, and 13 substantive findings. These checks authenticate the reviewed source evidence; they do not substitute for Lean compilation, kernel replay or the imported audit.

## T46-01 — Complete source and donor preservation

All 12 declared private helper blocks are byte-identical to the complete donor source at 1501dd9cd919f7dc9c859c3edf43334d8f7d8588. The provenance pins include the two trailing line feeds; the independent comparison preserves that convention. The current module has 16 private declarations and exactly one public theorem. Only the two new scalar lemmas, the local profile, the short-width proof and the public lift lie beyond the donor set.

## T46-02 — Accepted dependency contracts and paired-cell extraction

The complete Foundation and Prefix source bodies match the retained accepted-provider source pins. The review uses their theorem contracts without replaying either proof. In ng_cell, Admissible supplies the column bound and reflection, carry_bounded supplies both bit bounds, and the same reflected index L-(i+1) is used in the transition and emission equations. The natural subtraction identity is justified under i<L. No independent carry arrays are introduced.

## T46-03 — The first two target columns force nongrowth

If the terminal carry were one, the growing head equation at target value 4 would force source column p0=13 and low carry c1=1. The second growing emission is then a decimal remainder at most 9 plus (13+c(L-1)) mod 10, which is at most 4 because the latter carry is a bit. Its total is at most 13, contradicting target column 17. The source uses an explicit by_cases/False.elim proof and retains the same p and L throughout.

## T46-04 — Third-column scalar preserves the wrap exclusion

For NgCell x 0 1 (5*a) l h, the high quotient forces x>=9. At x=9 the low quotient is zero, h=1 and the emission is 9, incompatible with 5*a for a<=1. Thus l=1. The emission 5*a+20=2*x+h, together with bit bounds, forces h=a and x=10+2*a. The Lean source explicitly splits a and l before the three arithmetic goals; this review did not execute the prior two-row diagnostic.

## T46-05 — Fourth-column scalar retains both original bits

For a=0, the high quotient is zero. The x=9 wrap would emit 9, whereas the target is 13 or 18, so l=0 and 12+5*b=2*x+h forces h=b and x=6+2*b. For a=1, x=9 would emit zero, whereas the target is 3 or 8, so l=1 and 22+5*b=2*x+h forces h=b and x=11+2*b. These branches give x=6+5*a+2*b, l=a and h=b. The proof splits a,b,l and retains Nat subtraction 1-a in its original bounded domain.

## T46-06 — One carry chain supplies all four source columns

The first two nongrowing cells yield p0=2, p1=8, low carries c1=c2=0 and high carries c(L-1)=0,c(L-2)=1. The two new scalar lemmas then yield p2=10+2*a, p3=6+5*a+2*b, c3=1,c4=a,c(L-3)=a,c(L-4)=b. Each call uses the immediately preceding ports of the same admissible source. The complete vectors are low [0,0,0,1,a] and high [0,0,1,a,b], without existential re-selection of a or b.

## T46-07 — Width four and six are excluded by exact reflection

The predecessor obtained before width identification has L>=4. For L=4, reflection equates source column 0, which is 2, with column 3, which is at least 6. For L=6, reflection equates 10+2*a with 6+5*a+2*b, hence 4=3*a+2*b, impossible for the original bit parameters. Both arguments use Admissible reflection on the same source, and all reflected indices are justified before rewriting.

## T46-08 — Width five requires and uses the carry conflict

Reflection alone at L=5 yields 8=6+5*a+2*b and leaves the scalar possibility a=0,b=1. The actual proof additionally identifies L-4 with 1 and rewrites c(L-4)=b using c1=0. This forces b=0, after which 8=6+5*a contradicts a<=1. The source explicitly performs this carry-index rewrite, and the public lift supplies c1 and c(W-4) from the original complete vectors. The potentially valid symmetric scalar row is therefore not silently discarded.

## T46-09 — Width seven gives the stated correlated boundary

At L=7 the source column with index 3 is central. Admissible central parity applied to p3=6+5*a+2*b forces a=0. The same width also identifies L-4 with 3; the existing c3=1 and c(L-4)=b therefore force b=1. Both restrictions follow from the same predecessor and carry array. The theorem states the conditional correlation W=7 -> a=0 and b=1, without asserting that this orbit row occurs.

## T46-10 — Actual predecessor and width transport remain exact

The positive-clock helper uses the accepted numeric width bound 2*W<=k+7 and W>=5. The predecessor helper constructs a canonical representation of orbit196(k-1), derives its Admissible columns, and obtains every nextColumns equality from representation_next plus canonical uniqueness. It first retains an exact nextWidth equation with width L. Nongrowth then identifies L=W; the public proof substitutes that equality while preserving the original canonical witness, all-column join and strict k-1<k clock.

## T46-11 — The complete public contract and imported audit agree

The sole public endpoint contains the original canonical premise, both original bit bounds, all four supplied target columns, W>=7, positive and decreasing clock, one canonical predecessor at k-1 and width W, Admissible, nongrowth, exact nextWidth, the full all-column equality, all four predecessor columns, both five-carry vectors and the width-seven correlation. Its complete raw type is 1101 bytes, and the trimmed type is 1095 bytes. The imported example has byte-identical raw text and calls the fully qualified theorem with all 13 arguments in the declared order.

## T46-12 — Strict source and future report admission are kept separate

Source and audit both retain autoImplicit=false and Elab.async=false and each prints axioms for the exact endpoint. No sorry, new axiom, unavailable by_contra/norm_num/native_decide tactic, or weakened statement was found. This report uses the standard endpoint-map representation, numeric explicit_imported_types=1, commit-string source/audit aliases and complete path/byte/SHA/Git identities, matching the current strict source-review adapter contract. The adapter itself was inspected as ordinary source, not executed.

## T46-13 — Evidence boundaries and remaining native obligation

The author's 40 checks and one-time two-plus-four scalar diagnostics remain separately attributed. The current independent checker authenticates full bodies, types, proof obligations, dependency contracts and report fields; the mathematical conclusions above come from direct symbolic review of the full source. No arithmetic census, original log/parser, archive, object body, native process, accepted-proof replay, workflow or ref operation occurred. Strict Lean compilation, kernel replay and full imported-audit acceptance remain pending for Task46; P196 remains undecided.

## Participation and evidence

The reviewer did not author Task46 or either of its two new scalar proofs, the width-five argument or the public lift. Earlier limited scalar consultations concerned separate neighboring formulas, not these Task46 statements; unrelated runtime and compatibility work is not claimed as independent proof evidence here. Twelve donor helpers are explicitly attributed to the complete v1 source. Their literal reuse is checked, and their current consumption is reviewed against the accepted dependency contracts. No claim of a new independent native proof of the donor or accepted dependencies is made.

The author’s 40 checks and its one-time two-plus-four scalar diagnostic rows are attributed only. Neither checker nor the arithmetic diagnostics were replayed. All 15 complete ordinary inputs are referenced by immutable commit, path, byte count, SHA256 and Git blob in INPUT_REFERENCES.json. Complete Foundation and Prefix source contracts are included among those references; their accepted objects were not accessed.

## Reproduction

Supply each complete ordinary input as `<id>.txt` in a local directory using the exact identifiers and pins in INPUT_REFERENCES.json. Then run `node reproduce.mjs <input-directory>`. The CLI reads local UTF-8 files only. It does not fetch GitHub, inspect an original log, acquire any archive or object, invoke Lean, replay an accepted proof, or change a ref. The same exported pure JavaScript runner is used for whole returned-file reproduction during publication.

The actual Python source-review adapter was inspected but not executed. The report uses numeric imported count 1, four complete endpoint maps, 13 explicit ordered arguments, commit-string origin aliases, and complete source/audit paths and hashes. P196 remains UNDECIDED.
