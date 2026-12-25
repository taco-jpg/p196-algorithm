# SAME six-step 010a third-column alignment

Status: complete excluded Lean source. Source-contract and local arithmetic checks passed. Lean compilation, official same-object replay, and the actual imported type/axiom audit have not run. This packet does not establish a Lean-verified theorem yet. P196 remains unresolved.

## Exact conditional statement

Let S,V,R,U,T,P,Q be the SAME iterPairs states at times0,...,6 of one admissible initial word S with width L≥3. The actual complete carry bits are0,1,0,1,0,0. Assume the following first two coefficients and the explicit initial restriction S₂∈{9,17,18}.

| Row | Time | Head | Forced third coefficient |
| --- | --- | --- | --- |
| S | 0 | (7,4) | 9 |
| V | 1 | (14,8) | 18 |
| R | 2 | (5,13) | 17 |
| U | 3 | (11,7) | 16 |
| T | 4 | (2,9) | 14 |
| P | 5 | (5,9) | 9 |
| Q | 6 | (11,9) | 9 |

Researcher21 owns the separate producer of S₂∈{9,17,18} from three genuine earlier edges. This packet neither imports nor reproves it. The new result is conditional on that support in both public types.

The second endpoint accepts seven independently supplied canonical digit functions and seven widths for n,orbit n1,...,orbit n6. It establishes the seven coefficient equalities on exactly those supplied rows. No first-hit, final-palindrome, future1000, post-growth neutral9, or original196 integer-membership premise is used.

## Original carry identities used

For a current admissible word x of width W≥3 write c_i=carry x(W−i), i=1,2,3. These are the actual recursive carries, each at most1. The accepted folded_carry_transition gives

c₁=floor((x₁+c₂)/10), and c₂=floor((x₂+c₃)/10).

The actual low carry at2 is floor((x₁+floor(x₀/10))/10). A nongrowth third output is

(x₂+carry x2) mod10 + (x₂+c₃) mod10.

A growth third output uses the delayed high digit:

(x₂+carry x2) mod10 + (x₁+c₂) mod10.

The source derives these identities directly from the accepted folded_emission_no_overflow, folded_emission_overflow, and folded_delay_update APIs. The emitted digit and high recurrence always use the SAME actual carry. The code does not replace these cuts by independently chosen scalar variables.

## Six linked forward deductions

1. S=(7,4,...) has low carries at1 and2 equal0. The nongrowth second output is4+(4+c₂)mod10. Since V₁=8, c₂=0. Its actual recurrence gives floor((S₂+c₃)/10)=0. Under S₂∈{9,17,18} and0≤c₃≤1 this forces S₂=9 andc₃=0. The third output is9+9=18.
2. V=(14,8,18,...) has low carry at2 equal0 and high c₂=floor((18+c₃)/10)=1. Growth therefore emits third coefficient18mod10+(8+1)mod10=17.
3. R=(5,13,17,...) has low carry at2 equal1. Nongrowth emits8+(17+c₃)mod10, so U₂ is15 or16.
4. U=(11,7,U₂,...) has low carry at2 equal0 and high c₂=1. Growth gives T₂+2=U₂, hence13≤T₂≤14.
5. T=(2,9,T₂,...) has low carry at2 equal0. Nongrowth emits2T₂−20+c₃. Thus P₂+19≤2T₂. In particular, U₂=15 would force T₂=13 andP₂∈{6,7}.
6. P=(5,9,P₂,...) produces Q₀=11 without growth. The outer emission5+(5+c₁)mod10=11 forces c₁=1. Its recurrence c₁=floor((9+c₂)/10) forces c₂=1. The next recurrence then gives P₂≥9. Combining P₂≥9, P₂+19≤2T₂, andT₂≤14 forces T₂=14,P₂=9,U₂=16. Finally c₂=floor((9+c₃)/10)=1 forces c₃=1. The low carry at2 is0, so Q₂=9+(9+1)mod10=9.

The contradiction for U₂=15 only needs Q's outer coefficient11. Q's second coefficient9 remains a supplied premise so the complete intended head119 row is retained. No future row is needed.

## SAME canonical rows and all widths

A private structural fact proves L≤(iterPairs S L k).1 by induction: nextWidth is either the current width or the current width+1. It merely guarantees that all uses of indices0,1,2 are within the physical word. No even-width condition, disjoint-centre assumption, or stronger artificial lower bound is added. Admissible retains the original symmetry and odd-centre parity requirements.

For each supplied canonical row, the accepted iterPairs_representation yields a canonical representation of the same integer. The accepted canonical_columns_agree identifies the widths and all in-range pair coefficients. carry_congr_upto then identifies the actual complete carry. Values outside the canonical width are never identified.

Every later width lower bound explicitly rewrites its canonical width equality before applying the structural inequality. This avoids relying on omega to identify local let aliases of iterPairs projections, the exact elaboration risk reported in the separate original8 failure. No file or evidence from that run is changed.

## Scope, checks, and recovery

The saved review_source.js ran in V8 on the exact new source, fully spelled imported audit, and pinned accepted Foundation/Prefix source bodies. All66 source/API/local-arithmetic checks passed. Two deliberately corrupted imported statements, deleting the initial support or changing the final third coefficient to8, were rejected.

The arithmetic sanity checks cover only the small carry values appearing in this direct proof. They do not repeat the saved68/203 prefix enumerations, search complete folded words, or establish realization. The source is the proof attempt; the arithmetic output is corroborating computation only.

All proof bodies are present, with no sorry, admit, custom axiom, unsafe implementation, or native_decide. Both exact imported theorem types are expanded and both axiom queries are present. The actual Lean compiler, official replay of its SAME compiled object, and imported type/axiom audit remain required. Their status must not be inferred from the source checks.

No native process, active source, registry, workflow, branch, or ref was changed. Checkpoint140d221df38c726aef6f85faee7b2f7d117ae333 already preserves the exact source/audit and actual check records; this documentation completion retains those bytes unchanged.

The earlier ordinary010a seed7429840000 starts with third coefficient2, so it does not meet this lemma's support condition. The nonempty saved root join is consistent with the forced alignment. No010a exclusion or P196 verdict follows.

## Continuation

The source statements and genuine accepted imports are frozen. Independent review should check the physical indices and canonical SAME-row transport, then use the separately controlled strict/native/replay/type-audit route. If Lean reports an elaboration error, preserve the exact failure and repair the proof body without weakening these statements. Researcher21 owns the deeper support producer and downstream original196/full-first-hit composition; parent95 owns review and native integration.
