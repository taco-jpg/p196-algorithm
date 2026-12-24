# Actual196 twenty-state construction: exact Actions package

This is a reviewable execution package; its preparer performed no remote launch. It reproduces the existing finite twenty-total-state query in a fresh process after local attempts4 和5 were interrupted during initial serialization. Neither reached a complete query or SAT solve. The retained research cursor is the ten completed refinements of attempt3; all346 completed refinements across attempts1–3 remain in the input. Native solver learned clauses are unavailable 和 are not claimed to be restored.

## Exact payload 和 scope

`manifest.json` has SHA256 `8f728b7fafb648e857775d94579d917f49f70afa4b4b249191e6d6929a1526d4`. Its48 files contain7,412,672 raw bytes represented by2,316,688 bytes of deterministic gzip/base64 text. Every raw payload is pinned by size 和 SHA256, with a separate identity for its encoded form. The original learner, original product checkers, adapters, required evidence, conditional Lean lemma objects, original dependency closure, 和 verification logs are included without source edits.

The exact required layout is `/workspace/scratch/41adaf5a294f`. The unchanged conditional-lemma gate contains absolute dependency/log paths, so those paths are restored without relaxing the gate. The runtime is installed from the pinned CPython3.12 x86_64 wheel; critical installed file hashes are also checked.

| Item | Exact identity or value |
|---|---|
| Driver | `6a3f0a65518b8242c6c7776c90cb5b590385d9ec66927bded842183b7b38e2b4` |
| Input | `1fc40e14e155dc7d30a359f3418862c882d5b8c8c1bbc33e1a696509e0413fcb` |
| Bounded-probe cache | `7e01946f23d57e23f6265bfb97da3e6196820d4b00507368b420868cb1dff0c2` |
| Finite input | 22 positive words;1,491 negative words;877 physical implications |
| State count | 20 total pair-reading states, including any sink |
| Necessary constraints | Original samples;four-state global safety monitor;213 already implied common-suffix exclusions |
| Runtime | `python-sat==1.8.dev24`, CPython3.12 x86_64 |
| Native limits | 2,048MiB address-space cap;1,800s total;600s per solve;32MiB disk reserve |

The22 positive words are computed folds of actual196 checkpoints. Eleven additional numeric checkpoint values, at105 和155…602, have compiled Lean orbit equalities. Their literal folded-Word projections 和 original `Closed`/seed-acceptance bridge are not yet compiled. Sample satisfaction, computational UNSAT, or the reused conditional common-suffix lemma alone therefore does not prove an actual196 lower bound or resolve P196. A candidate must pass every unchanged original checker 和 later compile/replay in Lean before a mathematical certificate can be claimed. These runs have produced no safe DFA.

## Package mechanics

`materialize.py` defaults to verification without writes. Materialization requires a fresh, empty, nonsymlink destination at the exact absolute path. It checks canonical paths, encoded/raw identities, complete gzip decoding, exclusive output creation, 和 readback. Interrupted or nonempty destinations are refused.

`preflight.py` checks all48 files, installed runtime bytes, the frozen driver's source manifest, 和 the original Core proof gate. It imports no SAT/native solver module 和 performs no fresh Lean replay. `local_preflight.json` records the successful check. `package_controls.json` records unchanged-source checks, action/resource/one-attempt gates, shell syntax, binary reconstruction, malformed path/hash/gzip controls, duplicate rejection, 和 refusal to overwrite. These are operational controls, not theorem proofs.

`workflow.yml` is restricted to branch `research/41ada-actual196-ice20-actions`, with read-only repository permissions, pinned action commits, no cancellation of an active same-group job, 和 `github.run_attempt == 1`. The sole native invocation uses the frozen driver. Its final `always()` step uploads complete or partial journals through ordinary Actions artifacts. There is no output commit, automatic native restart, or silent retry. An interrupted attempt remains UNKNOWN.

The repository staging layout is `reproduction/actual196_ice20_41ada/` for this package 和 `.github/workflows/research-41ada-ice20.yml` for the workflow. `staging_manifest.json` supplies exact mappings. Parent-owned remote review/launch is separate from these completed local checks.

## Primary operational references

- [GitHub-hosted runners](https://docs.github.com/en/actions/how-tos/write-workflows/choose-where-workflows-run/choose-the-runner-for-a-job)
- [Workflow syntax](https://docs.github.com/en/actions/reference/workflows-and-actions/workflow-syntax)
- [Workflow artifacts](https://docs.github.com/en/actions/tutorials/store-and-share-data)
- [Pinned PySAT release 和 wheel](https://pypi.org/project/python-sat/1.8.dev24/)
- Exact action refs: [checkout v4](https://api.github.com/repos/actions/checkout/git/ref/tags/v4), [setup-python v5](https://api.github.com/repos/actions/setup-python/git/ref/tags/v5), [upload-artifact v4](https://api.github.com/repos/actions/upload-artifact/git/ref/tags/v4).

The wheel SHA256 is `201d77637ff7f784db2be7d8ef03cd843c12d3143718c1e53d148381ba9e93ee`. Workflow action commits 和 runtime file pins are explicit. Different compute resources change execution feasibility, not the query domain or evidence status.
