# Saved phase53 exclusions: exact four-prefix projection and supplier scope

## Result

No new four-entry prefix is exhausted by the cumulative saved exclusions through batch014. The baseline has309 distinct six-entry prefixes. The disjoint slices[0,204) contain78 computational exclusions and126 tested-positive ten-entry local witnesses;105 original prefixes remain untested. All231 residual six-prefix records lie in the same ten four-prefix fibers as the baseline.

This is a negative reuse result. A retained or untested record is not a global cap witness. The calculation does not prove that the baseline is a necessary cover of all actual caps, or that any source-only exclusion has been kernel verified.

## Exact saved-data projection

The baseline is [3257ece6](https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs/3257ece65025099e9c04a28cc3b2b37ea7874a37); the root DAG is [d28845cb](https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs/d28845cb5f2c91f06c0fdbfc08d9fdc8d7f2c5ee), field `source_stages`. Every saved batch record and its source literal was compared without evaluating the staged predicate, extension model or old positive control. The three actual phase records53/133/213 agree in full.

| Four-prefix | Baseline | Excluded | Tested positive | Untested | Retained |
|---|---:|---:|---:|---:|---:|
| `[12,10,2,11]` | 33 | 17 | 16 | 0 | 16 |
| `[12,10,2,12]` | 14 | 0 | 14 | 0 | 14 |
| `[12,10,2,14]` | 35 | 17 | 18 | 0 | 18 |
| `[12,10,2,16]` | 41 | 12 | 29 | 0 | 29 |
| `[12,10,2,18]` | 30 | 13 | 17 | 0 | 17 |
| `[12,14,12,11]` | 48 | 19 | 29 | 0 | 29 |
| `[12,14,12,13]` | 30 | 0 | 3 | 27 | 30 |
| `[12,14,12,15]` | 29 | 0 | 0 | 29 | 29 |
| `[12,14,12,16]` | 14 | 0 | 0 | 14 | 14 |
| `[12,14,12,18]` | 35 | 0 | 0 | 35 | 35 |

The saved DAG has143 phase53 row-index records and86 distinct four-prefix values. Both counts and every duplicate row-index alias are retained. Only two distinct DAG rows intersect this baseline projection:

- `[12,14,12,11]`:29 retained six-prefixes, all with saved tested-positive local witnesses after batch014.
- `[12,14,12,15]`:29 retained six-prefixes, all still untested at ten entries.

The other84 DAG prefixes are outside the baseline projection. Of those,18 share the baseline's pair branches but were already absent before any of batches001–014: fourth0..9 for the `(10,2)` branch and fourth5,6,7,8,9,10,12,14 for `(14,12)`. The remaining66 distinct DAG prefixes lie in other pair branches. No batch-induced deletion of any of these84 is claimed.

## Existing cover: exact premises fit, accepted verification does not

The earlier corrected source is [238990d8](https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs/238990d8ac619d25cf8e1be7ff3a5a845d982a34), namespace `W20ScalarT240.Outer53ResidualCover`. Its complete public contract is:

```lean
theorem caps_residual_cover (width : Nat) (rows : List (List Nat))
    (hw : 6≤width) (h : capsB width rows=true) (k : Fin 3) :
    let Q := rows.getD (53+80*k.val) []
    (Q.getD 3 0,Q.getD 4 0) ∈ residual (Q.getD 1 0) (Q.getD 2 0)
```

For the two relevant pair branches, the literal residual tables project to:

- `(10,2)`: fourth coordinate in `{11,12,14,16,18}`.
- `(14,12)`: fourth coordinate in `{11,13,15,16,18}`.

These ten four-prefixes equal the baseline309 projection exactly. Therefore the18 baseline-absent DAG prefixes are already candidates for exclusion by that older cover, independently of the later ten-cell enumeration.

The exact original15 guarded LOW/N12 contract was read from [553eb6d0](https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs/553eb6d066a515da3f3e85f625004e1603c15671). Its width13 premise supplies width6; its original caps hypothesis is identical; bases0/80/160 correspond to k0/1/2 and actual phases53/133/213. No additional N12, phase27 or phase36 hypothesis is required by the proposed cover. All other original premises are unused by this application.

However, the exact cover is still recorded as UNCOMPILED/UNREPLAYED. Its complete source has42 closed Fin19×Fin19 obligations, including six for these two branches. The owner directly confirmed in [comment8090518820](https://github.com/taco-jpg/p196-algorithm/issues/505#issuecomment-8090518820), updated2026-12-26T17:16:04Z, that no accepted replacement is established and that the baseline309 cover and staged core must be treated as source-only. The question and response are preserved in the coordination record.

The missing supplier is verified completion of this existing cover or an already accepted equivalent. It is not a stronger mathematical premise on the original cap. This audit neither reproves the existing42 obligations nor claims an object or successful native invocation.

## Precise Lean record of the negative projection

New module `W20ScalarT240.Terminal53SavedProjectionNoNewFour` imports only Std and contains six literal definitions and five theorem candidates. It checks the exact baseline and DAG projections, retains one explicit unexcluded six-prefix representative for each of the ten baseline four-prefixes, and derives:

```lean
theorem no_new_four_prefix_exhaustion
    (p : List Nat) (hp : p ∈ baselineFour) :
    ¬ (∀ q : List Nat, q ∈ baselineSix → q.take 4 = p → q ∈ excludedSix)
```

Current source is `9d81a719f298da7be40347c663bf039d1ba43c83`,11,447 bytes. It evaluates no transition predicate and imports none of the uncompiled staged sources. This source itself is NOT_INVOKED; its list-bookkeeping statements have not been claimed as a native result. The prior batch013 source and its prior conjunction-parenthesis preparation are preserved with whole-byte inverses. Updating to batch014 changes only the exclusion literal and its count/cutoff comment; all11 declaration types and all five theorem bodies remain exact.

## Review and computation boundaries

The completed batch013 projection is preserved at `11bd244b7379be95da384d7f75f7cd5d5adad530`, together with its6900-byte static projection program, initial duplicate-row assertion failure, and exact two-region repair. That original result reported70 excluded /110 tested-positive /129 untested, with no exhausted four-prefix.

The incremental batch014 program `c1333929af76eab4ef2076da6a24059083566fc9` inspected only the24 new saved records at each actual phase and updated the prior finite-set counts. Its single static execution completed313 checks in10ms. Current projection data is `33b5296847b9c74b4e3f6ce0abe70871475f026c`. The prior235 source/API checks and new56 full batch014 source checks are retained, including317 complete prior-lane declarations across the staged core and fourteen batches. Full source/API metadata preserves the equation-style stagedB signature correction separately from unchanged source bytes.

No extension enumeration, transition model, old proof replay, staged-predicate evaluation, native invocation, original artifact acquisition or ref mutation occurred. The four blobs created before the shared API rate limit were read back after the sole Runtime-owned recovery observation, without recreating them. The first batch013 negative result remains historical; the current cutoff is explicitly batch014 rather than an assertion about later unsurveyed work.

Coordination remains in [the existing projection comment8098419307](https://github.com/taco-jpg/p196-algorithm/issues/505#issuecomment-8098419307), directly linked to the ten-cell lane and parent predecessor lane. No competing census or native work is claimed.
