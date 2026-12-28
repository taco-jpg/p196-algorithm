# Bounded terminal paths for the original decimal 196 checker

**UNDECIDED.** This checkpoint starts at the real folded seed `hK`, representing 196. The latest state lower bound remains [45 total states](../fifth-state/README.md). The search requires the [original Boolean checker](../../../../lean/P196/Automata/Actual196/FoldedDFA/Actual196Certificate.lean) and its soundness theorem for decimal 196.

## Lean result

For any fixed transition table with (N) states, a cell consists of a DFA state and the center of an admissible folded word. There are eleven permitted centers. Every cell forced by the literal seed has a repeat-free route from the seed of at most (11N-1) successor edges. If a route repeats a cell, its later continuation can start at the earlier visit to that cell. Each edge still quantifies over all admissible input widths.

[Bounded.lean](../../../../lean/P196/Automata/Actual196/FoldedDFA/TerminalSaturation/Bounded.lean) proves `Fusion196.TerminalSaturation.fixed_transitions_certificate_iff_bounded`. A passing original Boolean certificate exists for the prescribed transitions exactly when no route within this bound ends at a forbidden cell. The proof uses the prior fixed-transition equivalence and canonical Boolean encoding. Pinned Lean 4.19.0 and the repository's changed-source verifier, including kernel replay, checked the two new registered endpoints. This theorem concerns the number of arithmetic edges in a refutation. A single edge may require arbitrarily many input symbols as the table varies.

## Search and replay evidence

The native search constructs the transition graph on terminal cells through the full synchronized carry product. It retains one shortest input label for each edge and a shortest forbidden representative for each blocked cell. Two reverse shortest-path searches separately minimize the number of arithmetic edges and the total folded symbols used in a refutation. The recorded path starts in a cell reached by an exact iterate of 196. At each substitution both words share the DFA state and center. The next integer of the last representative is a palindrome. The independent Python audit checks the complete arithmetic chain using ordinary integer reversal.

The SAT refinement retains the earlier arithmetic prefix inequalities and checks 110 new short negative words and 44 reusable terminal path cuts. It adds multiple disjunctive refutations per model where available. An accepting mask cannot repair a table that realizes every equality in any one recorded path, because closure forces that path to its forbidden endpoint. Each SAT model also has an independent check of the full safety monitor and a search through all widths for literal closure failures. Its first 28 failures are preserved in its JSON record.

| States | Required literal orbit terms | Path start indices | Seed-state isolation |
| --- | ---: | ---: | --- |
| 45, 50, 60 | 48 | 0 through 125 | Off |
| 45, 52, 64 | 72 | 0 only | On |

CaDiCaL 2.1.3 used a 43-second limit and at most four models per configuration. The search seed for round (i) was (12400+N+	ext{required terms}+i). The carry-product cap was 1,000,000 vertices for each table. Every preserved quotient report finished below that cap. Each trial log records the exact CNF hash and outcome. The first 64-state process was killed before it yielded a model. It was retried serially with the same parameters. The replay checks 24 distinct transition tables, 216 path reports across the two objectives, and 672 literal closure failures. Model rows, raw path reports and arithmetic replay counts are preserved in [models](models/).

This checkpoint searches restricted transition families and proves exclusions only for the saved tables. It gives no general exclusion at any sampled size, no new lower bound, and no resolution of decimal 196.

## Reproduction

From this directory, run the arithmetic replay, then use the native replay for exact carry-graph reproduction. The native pass needs Bash, Python 3 and a C++20 compiler. CaDiCaL 2.1.3 is required to rerun synthesis. Supply its path through `CADICAL` when necessary. Solver timings can vary.

```bash
bash run.sh
bash run.sh native
bash run.sh sat
```

Continue with `bash run.sh resume` to ingest the saved disjunctive cuts and block the previously refuted transition tables by exact rows. It starts a 45-state search requiring 96 literal orbit terms, with the path rooted at the seed. Independent replay additionally compares tables under reachable-state renaming. If that branch stalls, relax seed-state isolation while retaining the saved cuts. If a table reaches no forbidden cell, materialize its least masks and canonical Boolean rows, then check the literal checker and its soundness application in pinned Lean.
