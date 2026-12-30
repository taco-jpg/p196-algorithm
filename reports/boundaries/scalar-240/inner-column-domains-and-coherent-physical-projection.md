# Actual T240 inner-column domains and coherent physical projection

Status: LEAN-VERIFIED. The canonical changed-source gate passed at source e3324265cc45d1a050cade058da545f24b51bcd4; its [source-bound receipt](../../research/W20ScalarT240InnerColumns/verification.json) records the current import-path/helper-alias verification. The earlier isolated source-bound gate51528173750 at1a3d8d26ea029b4cf2f652d9f03b87520a718bae remains historical evidence with its separate scope. P196 remains unresolved.

## Exact all-width result

For every original W20ScalarT240.capsB width rows=true and width>=2, the actual penultimate coefficient at each t<240 belongs to the following domain, indexed only by t%12:

|Clock|Necessary coefficients|
|---|---|
|0|4,8,13,17|
|1|12,16|
|2|5,14|
|3|10,12,15|
|4|2,6,11|
|5|4,8|
|6|8,17|
|7|12,16|
|8|5,14|
|9|10|
|10|2|
|11|2,4,6,8|

The endpoint caps_penult_domains retains every independent cap row, both original normalization exits and the genuine239-to0 edge. No cap-word equality twelve phases apart is assumed. caps_penult_phase_nine and caps_penult_phase_ten give10 and2 respectively. caps_penult_ne_nine excludes9 at every phase. caps_penult_carry_reset proves that the penultimate outgoing carry (x+c)/10 equals x/10 for every c<=1.

All endpoints in this report use namespace W20ScalarT240. The original scalar-tail and odd-tail-carry proofs are existing results, credited to research checkpointa351479a and canonical packageW20ScalarT240. They are imported unchanged.

## Physical predecessor coupling

PenultStep is derived from the actual rawWindow, with the actual low inlet a into the penultimate coefficient x and the actual scalar-side carry c. Odd edges require (x+a)/10=c and use the sum of the two actual normalized x digits. Moving even edges use the actual normalized scalar cell together with the normalized x digit.

For stationary even edges, the preceding coefficient z and its lower carry b are extracted from the real cap prefix: a=(z+b)/10. The successor coefficient uses (x+a)%10+(z+(x+c)/10)%10. It does not introduce an independently chosen high digit. The width2 case obtains z and b from the actual preceding W20 cell and retains the true high-exit guard.

The finite relation penultB is a computable bounded formulation of this necessary projection. Four rounds retain only values with both incoming and outgoing support. penult_closed_domains proves that every complete240-edge walk survives those rounds using actual predecessor(t+239)%240 and successor(t+1)%240. The finite tables are kernel decisions. They are not extrapolated from a finite ordinary196 prefix.

## Coherent third-column extension

ThirdStep and caps_third_step are root's complementary extension, retained with original ownership. For width>=3, both successor coordinates use the same source third/penultimate coefficients and the same actual carry from the remaining prefix. Stationary even edges retain the actual farther predecessor. At width3 it is the W20 boundary coefficient with its real carry and high exit. The full wrapper again uses all 240 rows and actual239-to0 closure.

thirdStep_penult derives the existing penultimate relation from the stronger coherent one. No second proof of its finite pruning theorem is introduced. Historical draft comments in `ThirdRelation.lean` and `ThirdPhysical.lean` describe the pre-verification stage; the registered `edge_third_of_scalar_tails` and `caps_third_step` now supply the physical adapter. Mathematical source bytes remain preserved.

## Surviving relaxation and unresolved construction

The kernel-checked penultimate relaxed cycle [4,12,5,10,2,4,8,12,5,10,2,2] is nonscalar. coherent_pair_cycle_checked supplies a compatible third-coordinate cycle in the necessary two-column relation, and coherent_pair_not_scalar records its nonscalarity. These are exact counterexamples to inferring unconditional scalar peeling from the projected relations alone. Per-edge farther-prefix witnesses do not supply a consistent full cap.

Constructive's newer exact W23 whole-row support already computes the same penultimate domains. This theorem validates an all-width necessary restriction; it does not promise additional pruning beyond that producer. The numerical frontier, previous UNKNOWN outcomes and complete original equations remain with that owner.

A physical full240 return, an all-time decimal certificate and entry of ordinary196 into such a certificate remain unproved. No cap existence, general nonexistence, arbitrary-centre classification or P196 decision is claimed.

## Source identity and verification

The [source-migration record](../../research/W20ScalarT240InnerColumns/source-migration.json) identifies the six proof modules and the extended canonical Tail. The earlier [W20ScalarT240 source manifest](../../research/W20ScalarT240/source_manifest.json) still binds the historical Tail at source6fc94219; its hashes are not a current-source fingerprint after the public aliases were added. The [checkpoint guide](../../../docs/CHECKPOINTS.md#source-bound-w20-manifests) records the exact historical Git resolution and current migration boundary. The saved [ExportDomains helper](../../research/W20ScalarT240InnerColumns/ExportDomains.lean.txt) only prints the established domain data; it is an output helper, not another uncompiled theorem. The [saved domains](../../research/W20ScalarT240InnerColumns/domains.json) and [publication workflow](../../../.github/workflows/research-4363-t240-inner-publication.yml) retain the existing export and comparison procedure.

The isolated source commit 1a3d8d26 passed all 8 builds and8 fresh official lean4checker replays in [run51528173750](https://github.com/taco-jpg/p196-algorithm/actions/runs/51528173750). Its exact report, provenance and Lean-exported domains are retained under reports/research/W20ScalarT240InnerColumns. [Artifact17744567185](https://github.com/taco-jpg/p196-algorithm/actions/runs/51528173750/artifacts/17744567185) has ZIP SHA2564ad918a1577d92de3394e2785842ea3a779e365af15ee19bbb8f562aec2ce7ac. domains.json SHA2565941bac0aaf90b30182816d232941ec2ce05154f64a12a84b23adf22e69a6798.

Canonical sources change only import paths and reuse the existing Tail proof terms through public aliases. norm_length_eq, leftLow_le_one and scalar_facts_all expose the already proved private terms; no foundation is copied or reproved. Alias ownership was coordinated in [issue481/comment8023685678](https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8023685678) and [comment8023697802](https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8023697802).

The reconciled canonical command is `python3 tools/verify.py --changed 8acd235335dcbef1475cc3ecaa8909ad76d57525`. It selects changed modules and affected importers, performs official replay and audits registered endpoints. Catalogs are regenerated by tools/research_catalog.py; local references are checked. This is changed-source coverage, not a full-repository verification.

The initial Spec byte-pin discrepancy was exactly one extra EOF newline in a local materialization, documented in the isolated branch. Subsequent rejected attempts involved missing finite-existential decidability, imported reducibility scope and one append normalization goal. None was accepted as a theorem. Final booleans use computable finite-universal duals, with explicit-witness soundness proofs; no classical decider, sorry, admit, custom axiom or native_decide is used.

Coordination: [issue481/comment8022751130](https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8022751130); [root's third-column claim8023079999](https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8023079999); complete durable isolated checkpointea9fac6e2b2836fd02a66cbd4dcbf7b162641fb2.

Canonical source migration received independent exact-byte review: all six proof modules match their isolated counterparts after only documented imports/public alias changes. [First canonical run51529061206](https://github.com/taco-jpg/p196-algorithm/actions/runs/51529061206) freshly replayed12 modules and audited53 endpoints; its verification and domain-export steps succeeded, but the overall workflow failed later at catalog packaging because the temporary exporter was an unregistered active Lean file. The [catalog recovery record](../../research/W20ScalarT240InnerColumns/catalog-recovery.json) preserves that distinction and the exporter's exact-byte migration to a text helper. [Run51529761467](https://github.com/taco-jpg/p196-algorithm/actions/runs/51529761467) reused those exact accepted replay keys and passed catalog/reference gates. Main subsequently added W20OuterTriple and LayeredDomainCompleteness; reconciliation preserves both packages and rebuilds/replays every affected importer through the unchanged changed-source gate.
