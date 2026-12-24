# Independent reduced-route source review — version 5

**Verdict: PASS source 和 registry review; Lean gate pending.** Date: 2026-12-24.

The selected route preserves the original physical theorem. It uses a new pair-preimage separation lemma, a symbolic regular-case proof, the preserved Rank4 certificate for `(4,9)`, 和 one 76-case original fourth-coordinate check for `(10,8)`.

## Pair separation 和 regular cases

`pairPreimageCheck` calls the original `pairB`, `pairY`, `pairD`, 和 `pairZ` functions. It retains the original `b+(y+s)/10≤9` guard 和 requires `keep1` at both endpoints. Its twelve finite blocks cover the complete existing source alphabet, each over `Fin 19 × Fin 2 × Fin 2`. These are 912 syntactic inputs, including vacuous non-`keep1` cases; the saved classification covers the 484 relevant inputs. No source pair or binary carry choice is omitted.

The public lemma states that an exceptional target requires an exceptional source under the original relation. The regular-case proof derives both binary carries from the existing fourth-coordinate equations: `(w+R)/10≤1` follows from the original bounds, 和 the second carry follows from two residues below 10 plus `T≤1`. Target `keep1` is extracted from full target support. Separation then excludes an exceptional target, so both potentials equal 9 和 the source recurrent flag is true.

The regular proof's seven transition let-bindings, full guard, 和 conclusion exactly match the original `sccCheck`. The Special10 block also tests original `sccCheck`, over precisely `Fin 19 × Fin 2 × Fin 2`, using ordinary `decide`.

## Physical theorem preservation

The revised `checked_scc_local` proof exhausts `(4,9)`, `(10,8)`, 和 all remaining sources. All three Cycle public theorem headers are byte-identical to the original. Every byte from `scc_rank_edge` onward is unchanged. The exact diff changes only imports 和 the local-check proof body. The original fixed-cut relation, physical hypotheses, carry derivations, clocks, 和 complete `4m` closing edge remain intact.

All three source hashes 和 sizes match manifest SHA256 `b713e9b81de094a17f9104f5b1e9a9230706fee90e7d024c1d648ff297049d26`. Data, preserved Rank4, 和 original Cycle source pins match. The original Cycle 和 actual zero-byte ENOSPC draft remain preserved beside the new candidate.

## Registry

The reduced draft selects 11 modules 和 14 public endpoints. Every endpoint mapping matches its source definition, the SCC import closure is complete, 和 module order is topological. Roots 和 mathematical scope remain unchanged. The prior Fast 和 eleven other Rank drafts remain outside this selected dependency closure.

Registry SHA256: `dba21552d3a02dd46fac20919b0ead7ced06d2488856cde5b20d940140977909`. This is a reviewed draft, without canonical integration.

## Acceptance boundary

The exact three incoming carry cases remain computational evidence. The formal pair lemma targets exceptional-source necessity; it does not enumerate exactly those cases. The selected physical theorem remains a necessary 998-triple filter with constant potential, without a physical-realization converse or certified SCC sizes. P196 remains undecided.

The parent owns compilation, axiom audits, object binding, 和 official replay. Existing successful Algebra compilation remains reusable; its interrupted replay 没有 verdict. This review does not diagnose any runtime termination or claim a performance gain. No compiler, replay, transition evaluation, graph regeneration, or SCC computation was launched by this reviewer.
