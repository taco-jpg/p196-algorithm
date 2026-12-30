> **English reading copy.** The [preserved original document](https://github.com/taco-jpg/p196-algorithm/blob/2e2c3125be9db7d813c7f10d55c2db8d5907b38f/research/checkpoints/d64b-whole5-twelve856-main-20261223/whole5/publication.md) remains byte-for-byte unchanged for its recorded source and verification bindings. This copy restores English prose only; its mathematical statements and historical verification claims are unchanged.

## Whole prefix [17,4,13,5] excluded in original First228

**Checked endpoint:** `N228RootPrefix174135.first228_no_prefix174135`.

For every actual original `First228 Q`, each independently indexed root `Q (76*k.val)` with `k : Fin 3`, and every finite suffix `T`, the root differs from `[17,4,13,5] ++ T`. This covers roots0,76,152 with arbitrary finite width and no equal-root or original196-entry premise.

The previously checked closing restriction leaves fifth coefficients0,1,2 and handles short suffix cases. Six new finite opening checks finish the remaining cases. Fifth0 and fifth1 reach the checked phase5 family on the same actual intermediate word. Fifth2 joins the checked whole14 opening family, then reaches the same phase5 contradiction. Each transfer retains the actual remaining suffix and its carry.

One mathematical module is new: `P196.N228RootPrefix174135.Basic`. Three unchanged, already checked closing modules were reintroduced as dependencies and are marked as reuse in the manifest.

### Verification

- Canonical commit: [f6292af46d19409f28e9e3510fef2086f70aa4b3](https://github.com/taco-jpg/p196-algorithm/commit/f6292af46d19409f28e9e3510fef2086f70aa4b3).
- Existing canonical run: [51663822795](https://github.com/taco-jpg/p196-algorithm/actions/runs/51663822795), job159699278941.
- Four selected modules built, four fresh official kernel replays, zero accepted-unchanged selected replays, and 23 endpoint audits.
- All100 transitive source identities bound: four selected modules and 96 checked baseline modules.
- Original artifact17799294123:46 members,4,245,557bytes,SHA256 `0a9625caea40253d5b07bd8561aa1615209375c32ac81b1b7e762d8025268fe8`.
- Independent review directly checked the original ZIP,36 receipted hashes, four raw selected sources, source identities, fresh replay evidence, endpoint audits and the actual local intake.
- Pinned Lean4.19, unchanged canonical verifier, and the existing axiom allowlist `propext`, `Classical.choice`, `Quot.sound`.

The thin artifact includes four selected raw sources. The96 unchanged baseline identities are bound to the checked parent, preflight and report; their raw source or object bytes are not claimed to be embedded in that artifact.

[Complete selected Lean sources and registry](https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8046898080).

Frozen manifest Git blob: `12ab7a333879814b8aa78a1c0035a65c35b6d850`; SHA256 `042a77664dd9435d4088dda681bec5cd0be398500a4c27d351484034db32d414`. Its exact contents below bind the source closure, canonical report, source-bound receipt, semantic review and independent actual artifact review.

The42 fresh discovery evaluations and their journal remain preserved as blobs `26adb1a88f7a6f6bbf64af091f801de2eb01e4da` and `4648fc7d07a91e2abeda161be79383ef067dc102`. They were not repeated; the theorem rests on compiled Lean and official replay.

**P196, original First228 existence, and the original196-entry bridge remain unresolved.** This publication does not claim main integration or runtime-cut activation.

### Frozen manifest

```json
{
  "schema": "p196-remote-frozen-theorem-manifest-v1",
  "status": "CANONICAL_BUILD_OFFICIAL_REPLAY_AND_INDEPENDENT_ARTIFACT_REVIEW_PASSED",
  "repository": "taco-jpg/p196-algorithm",
  "source_commit": "f6292af46d19409f28e9e3510fef2086f70aa4b3",
  "base_commit": "0c02e9fb78964998891c60eaef937d7dc3fd86bd",
  "branch": "research/d64b-prefix174135-whole",
  "scope": "Every independently indexed original First228 root0,76,152 forbids [17,4,13,5] with arbitrary finite suffix. The previously checked closing restriction leaves fifth coefficients0,1,2. Six new opening transfer checks reach already checked same-phase families on the same actual intermediate words and tails. No fixed-width or equal-root hypothesis is used.",
  "source_files": [
    {
      "module": "P196.N228ClosingPrefix174.OddNext",
      "path": "lean/P196/N228ClosingPrefix174/OddNext.lean",
      "git_blob": "a22ca7cc87072bb2445f6955a23c21287c9de5d6",
      "sha256": "ba8459b0b0e049675de4fd7f7ce15386abafec594284c8b2ba51c410c51de7ac",
      "bytes": 7649,
      "imports": [
        "P196.N228ClosingPrefix174.FifthEven"
      ],
      "present_in_base": false,
      "source_path_in_base": false,
      "origin": {
        "kind": "unchanged_checked_dependency_reintroduced",
        "source_commit": "5629f6a465b7dd03281eae83217ab9ffeb2d3d05",
        "publication_comment": 8041686050
      }
    },
    {
      "module": "P196.N228ClosingPrefix174.OddStrict",
      "path": "lean/P196/N228ClosingPrefix174/OddStrict.lean",
      "git_blob": "c5f490cccd9c0f7fabd2a350d08cb4e3fbfd9fe3",
      "sha256": "8ab4c63d6d55068b920677124a889d1d36946cec646d80c828358e1d4fc64dbe",
      "bytes": 11314,
      "imports": [
        "P196.N228ClosingPrefix174.OddNext"
      ],
      "present_in_base": false,
      "source_path_in_base": false,
      "origin": {
        "kind": "unchanged_checked_dependency_reintroduced",
        "source_commit": "5629f6a465b7dd03281eae83217ab9ffeb2d3d05",
        "publication_comment": 8041686050
      }
    },
    {
      "module": "P196.N228ClosingPrefix174.FiveResidual",
      "path": "lean/P196/N228ClosingPrefix174/FiveResidual.lean",
      "git_blob": "ef73aa7c54d2dbe4cb1d98ef0c6b2e507d3cc530",
      "sha256": "22fc88d7b40b9d2aeb0de86da35f9a2915032aad70d02905949cf8f20907d2a0",
      "bytes": 3936,
      "imports": [
        "P196.N228ClosingPrefix174.OddStrict",
        "P196.N228RootPrefix1741359.Basic"
      ],
      "present_in_base": false,
      "source_path_in_base": false,
      "origin": {
        "kind": "unchanged_checked_dependency_reintroduced",
        "source_commit": "5629f6a465b7dd03281eae83217ab9ffeb2d3d05",
        "publication_comment": 8041686050
      }
    },
    {
      "module": "P196.N228RootPrefix174135.Basic",
      "path": "lean/P196/N228RootPrefix174135/Basic.lean",
      "git_blob": "09293dbc5d05526151165e9520f154eb5090bdca",
      "sha256": "896e35f3cd83c456a66b145b9112ef2315611511e3b6fc4ad4ae0e5d4753bdd2",
      "bytes": 7957,
      "imports": [
        "P196.N228RootPrefix1741314.Opening",
        "P196.N228ClosingPrefix174.FiveResidual"
      ],
      "present_in_base": false,
      "source_path_in_base": false,
      "origin": {
        "kind": "new_whole_five_actual_tail_join",
        "source_commit": null,
        "publication_comment": null
      }
    }
  ],
  "canonical_gate": {
    "git_blob": "bab9e0dbb01b003fdb9bbf21ea57bc98d42bacff",
    "sha256": "ed704f687e4ecefa73ca8d0aac1d11859523d8797293062cd74ee3a89f2fcc90"
  },
  "independent_actual_artifact_review": {
    "git_blob": "066145d1f999ad5178a6923879da836d4b2354c8",
    "sha256": "8b0be352878110da8ccf09ba046727c12e87a5b28f6d4fd151c064b1f2826c2f"
  },
  "canonical_run_id": 51663822795,
  "canonical_job_id": 159699278941,
  "endpoint_modules": {
    "N228ClosingPrefix174.dual_nine_latch_impossible": "P196.N228ClosingPrefix174.OddStrict",
    "N228ClosingPrefix174.first228_prefix174135_fifth_le_two": "P196.N228ClosingPrefix174.FiveResidual",
    "N228ClosingPrefix174.first228_prefix174135_residual_shape": "P196.N228ClosingPrefix174.FiveResidual",
    "N228ClosingPrefix174.first228_prefix174135_tail_length": "P196.N228ClosingPrefix174.FiveResidual",
    "N228ClosingPrefix174.first228_prefix17413_odd_next": "P196.N228ClosingPrefix174.OddNext",
    "N228ClosingPrefix174.first228_prefix17413_odd_strict": "P196.N228ClosingPrefix174.OddStrict",
    "N228ClosingPrefix174.literal_closing_prefix174135_short": "P196.N228ClosingPrefix174.FiveResidual",
    "N228ClosingPrefix174.literal_closing_prefix17413_odd_next": "P196.N228ClosingPrefix174.OddNext",
    "N228ClosingPrefix174.literal_closing_prefix17413_odd_strict": "P196.N228ClosingPrefix174.OddStrict",
    "N228ClosingPrefix174.phase74_prefix68126_maximal_high_exit": "P196.N228ClosingPrefix174.OddStrict",
    "N228ClosingPrefix174.phase74_prefix68126_next_upper": "P196.N228ClosingPrefix174.OddNext",
    "N228RootPrefix174135.checked0": "P196.N228RootPrefix174135.Basic",
    "N228RootPrefix174135.checked1": "P196.N228RootPrefix174135.Basic",
    "N228RootPrefix174135.checked2": "P196.N228RootPrefix174135.Basic",
    "N228RootPrefix174135.checked3": "P196.N228RootPrefix174135.Basic",
    "N228RootPrefix174135.checked4": "P196.N228RootPrefix174135.Basic",
    "N228RootPrefix174135.first228_no_allowed_fifth": "P196.N228RootPrefix174135.Basic",
    "N228RootPrefix174135.first228_no_prefix174135": "P196.N228RootPrefix174135.Basic",
    "N228RootPrefix174135.no_literal_allowed": "P196.N228RootPrefix174135.Basic",
    "N228RootPrefix174135.no_literal_from_phase5": "P196.N228RootPrefix174135.Basic",
    "N228RootPrefix174135.no_literal_low": "P196.N228RootPrefix174135.Basic",
    "N228RootPrefix174135.no_literal_two": "P196.N228RootPrefix174135.Basic",
    "N228RootPrefix174135.two_checked0": "P196.N228RootPrefix174135.Basic"
  },
  "counts": {
    "selected_modules": 4,
    "fresh_replays": 4,
    "audits": 23,
    "closure": 100,
    "baseline": 96
  },
  "P196_status": "UNRESOLVED",
  "runtime_cut_enabled": false,
  "main_branch_integration_claimed": false,
  "independent_semantic_review": {
    "git_blob": "996c907976cc73f36a9019a4aaee5017b93682f2",
    "sha256": "3e3680a6fe15fc889a404cd2c58aa5708ed300a53468e416f4ad92ea81a8921f"
  },
  "source_closure_manifest": {
    "git_blob": "ec0494401bf6734373f326eb8d85516c5acde666",
    "sha256": "8cd48bfda7e62ee91d0fe146d074950adf69ae346343ed23d35e07fb5ad352f3"
  },
  "canonical_report": {
    "git_blob": "7d6ae364e8e38fbf9034ca703ad488e9eb6eb7a7",
    "sha256": "cb5c55ee024d0a6eda36bc131ecc3899fdc0f2ba136cdfe10bb55b413937c1e2"
  },
  "source_bound_receipt": {
    "git_blob": "31bd470eedea8e8ec1291c2914288f9072a9f85d",
    "sha256": "e0757b088890c3e919edfdff45bf6bfa9373dfac788591bbf2f897fc4f1c3e49"
  },
  "artifact": {
    "artifact_id": 17799294123,
    "bytes": 4245557,
    "members": 46,
    "sha256": "0a9625caea40253d5b07bd8561aa1615209375c32ac81b1b7e762d8025268fe8"
  },
  "qualification": "Original ZIP includes all four selected raw modules. Ninety-six unchanged baseline source identities are bound to the checked parent, preflight and report; their raw source or object bytes are not asserted to be embedded in this thin artifact.",
  "roots": [
    0,
    76,
    152
  ],
  "prefix": [
    17,
    4,
    13,
    5
  ],
  "allowed_axioms": [
    "propext",
    "Classical.choice",
    "Quot.sound"
  ]
}
```
