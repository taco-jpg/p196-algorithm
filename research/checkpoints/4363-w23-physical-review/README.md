# W23 compact physical encoding review

**PASS for the exact source, model, 和 streamed artifact below.** No unresolved physical encoding objection remains. DFS/completed-prefix semantics were assigned separately to route_audit. This is a source/model audit, not a new Lean theorem or a P196 decision.

## Immutable inputs

| Input | SHA256 |
| --- | --- |
| `cdcl_encoding.py` | `7c44158a4f3a10f1102f7820fee5d142f0cbc380acb78f76efa231cc81132488` |
| `export-cdcl.js` | `5c0d63315bc268cb55bf7e95a35248a0bc63348241384f87e6ff825a8361c088` |
| `cdcl-model.json` | `f0b0fc47bd175e05bc77130be7a16a37589130ca5060347cedc95d822cb14d58` |
| `sat-mapping.json` | `68c2c1278088348384fbc7d7b73866cedd1c7e41d0540dbb69a0ab3c6860884b` |
| `remaining.cnf` | `0c0bd25b053d6a1c235525b49f2e7aaf4c1a1f2df73e5fafbc9307c9304b05ad` |

The unchanged reused Bits/table sources are pinned by commit [047f3be3](https://github.com/taco-jpg/p196-algorithm/tree/047f3be3f05ba1b7ac1a3da9c4b441bdad446b2b/research/checkpoints/4363-sat-encoder-reuse). No competing encoder was implemented.

## Physical model check

The read-only audit inspected every original semantic ID, relation, 和 port. It executed only the original published pure `band` helper, extracted from the source AST; it imported neither the encoder nor a solver, built no CNF, 和 performed no propagation.

All **16,800 original physical constraints**, **240 verified pair constraints**, **960 fixed boundary ports**, 和 **240 scalar terminal guards** matched the original equations. The high normalization uses the actual reversed carry direction. Both clock cases retain their actual predecessor digit 和 moving/stationary target crop. All 5,520 coefficient IDs remain independent across 240 phases. The final phase targets exactly the original phase0 IDs.

Each of the 28,096 semantic slots has the correct nonempty domain: coefficients0..18, digits0..9, carries0..1, 和 16 exact pooled constants. For this input, the normalization dispatch's binary inlet/outlet assumption is satisfied. Its argument order is `[X,inlet,digit,outlet]`.

The sum dispatch equates `low+[carry]` to the target, retaining the fifth sum bit. The pair dispatch preserves the exact `[third-last,penultimate]` order from `19*penultimate+third-last`; the phase12 table indexing creates no period12 equality between cap rows.

## Distinct alias controls

The owner initially supplied 35,988 complete literal cases for the original norm/sum tables, all12 pair tables, sparse domains, singleton domains, 和 a nonfunctional repeated-ID pair. The physical audit found two actual alias classes requiring separate controls:

- 120 odd scalar terminal equations reuse the same input ID twice.
- Six moving-border equations reuse the second input ID as output: phases4,28,84,108,164,188, with constants2 or5.

Constructive added `sum(x,x,z)`, `sum(x,y,y)`, 和 a functional repeated-ID pair. The final controls pass **36,760 cases: 312 SAT, 36,448 UNSAT**. Those are small literal-relation control calls, not P196 searches. This reviewer inspected their exact source/receipt without rerunning them.

An initial audit assertion expected only the120 terminal aliases. It was corrected after locating the six real border aliases; no encoder defect or producer edit was involved. The executed source 和 receipt preserve this repair.

## Streamed artifact binding

The separate artifact audit independently hashed the 25,920,564-byte CNF, checked its header 和 line count, confirmed the literal1 unit, 和 verified the saved semantic-ID bit vectors. The artifact contains **306,606 SAT variables 和 1,181,020 clauses**. All 28,096 semantic positions remain represented: 3,738 singleton vectors 和 72,967 pairwise distinct nonconstant input bits. Sharing the fixed literals±1 does not merge semantic IDs.

The mapping audit's earlier control hash records its actual snapshot. `STREAMED_ARTIFACT_REVIEW.json` 和 `FINAL_REVIEW.json` bind the final extended controls to the same unchanged encoder/model.

## Formal scope

The extra pair constraints reuse the already checked `W20ScalarT240.caps_third_domains` at `e19e8d9ca063995ae0c825d13ebc068b53118975`, accepted run51531231067. This review supplies no new generic theorem, SAT/UNSAT certificate, or cap witness. Any candidate still requires the original complete arithmetic check 和 required Lean certificate.

No solver, encoder instance, propagation, branch decision, production mutation, or Lean compilation ran in this review lane. P196 remains unresolved.
