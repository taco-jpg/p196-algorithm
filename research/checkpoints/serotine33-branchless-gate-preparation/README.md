# Proposed branchless immutable candidate gate

**Preparation only. No workflow activation, remote ref, main change, Lean build, checker launch, or canonical verification has occurred.** This packet contains executable controller code and Python/Git fixture tests, not mathematical acceptance evidence.

## Concrete facility

After reviewed installation, `.github/workflows/p196-branchless-verify.yml` receives newly created comments on issue481. It checks out the default branch at the event's immutable `GITHUB_SHA`. The trusted script at `tools/branchless_gate.py` reads the actual `GITHUB_EVENT_PATH` and accepts exactly:

```
/p196-verify <candidate40lowercasehex> <base40lowercasehex> <manifest-safe-relative-path.json>
```

The command must occupy the whole comment. Neither the workflow nor runner interpolates comment text into shell code. The request must be a regular issue comment on `taco-jpg/p196-algorithm`, issue481, from the same numeric User identity as the sender and workflow actors. Pull-request comments, edited comments, surrounding prose, non-SHA refs, traversal, shell punctuation, and duplicate JSON keys fail closed.

The revised workflow selects the proposed `write` authorization policy. A fresh authenticated GitHub REST lookup must report repository `write`, `maintain`, or `admin` permission and return the exact comment author's numeric identity. Association labels alone grant nothing. An error, redirect, missing identity, or unknown permission rejects the request. The alternative `owner` policy is retained in code for review; it additionally requires the repository owner identity.

## Observed connector usability

Direct read of [comment8044325316](https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8044325316) returned `sodium-qed`, numeric id128518157, type `User`, association `COLLABORATOR`, performed through `chatgpt-codex-connector`. Therefore the original owner-only design rejects this actual connector identity.

The purpose-built connector call `github_get_repo_collaborator_permission(repository_full_name="taco-jpg/p196-algorithm", username="sodium-qed")` succeeded with `permission="write"`. The generic GitHub fetch tool rejected this permission URL as outside its endpoint allowlist; the purpose-built tool is the actual available lookup. These observations establish connector feasibility, **not** successful authorization with the future hosted job's `GITHUB_TOKEN`. The hosted permission lookup remains an integration prerequisite and fails closed if unavailable.

## Immutable source and executable controls

The candidate, base, and trusted-main identities must be exact commit objects. The base must be an ancestor of both candidate and trusted main. A new detached candidate checkout must exactly equal the requested candidate. There is no push, ref creation on GitHub, or main modification. Candidate commits must already be remotely fetchable; the runner does not create a transport ref when fetching fails.

The manifest binds every candidate delta path, each changed source/registry fragment, the exact registered modules, each endpoint, and its source module. The only supported changes are active `lean/P196/*.lean` sources, `lean/registry.d/*.json` fragments, and the manifest itself. Source and registry bytes are SHA256/length bound. The manifest does not embed its own candidate SHA, avoiding a circular self-hash; the event request, fetched Git object, and exact manifest bytes supply that binding.

The entire `tools/` and `.github/` trees, AGENTS, Lake configuration, toolchain, package manifest, and global axiom-policy files must have identical Git object identities, modes, and actual bytes to trusted main. The runner stays outside the candidate checkout. Required inputs cannot traverse symlinks. Inherited active P196 source must equal trusted-main source. The trusted existing lexical scanner runs before native compilation. Protected executable bytes are checked again immediately before the candidate verifier runs.

The minimal proposal supports the existing Lean4.19.0 project with an empty external Lake package list. It deliberately uses a fresh `.lake` directory and no inherited replay ledger, cache, or accepted object. Existing results are reused as their accepted source dependencies; the proposal does not invent an artifact-reuse mechanism. A later cache extension would require a separate review with exact source/object/trace/receipt bindings.

## Exact manifest schema

The top-level keys are exactly `schema` (1), `base_commit`, `files`, `source_pins`, and `projects`.

- `files` maps each changed Lean source or registry fragment to `{ "sha256": "...", "bytes": N }`.
- `source_pins` maps each selected module to `{ "path": "lean/P196/...lean", "sha256": "...", "bytes": N, "endpoints": [...] }`.
- `projects` contains the exact existing registry project entries, including `modules`, `endpoints`, and complete `endpoint_modules` maps. Each entry must match its real singleton registry fragment.
- The Git diff must be exactly `files` plus the manifest path. All changed Lean sources must appear in `source_pins`; pins must exactly equal the union of manifested project modules. The canonical verifier's eventual selected targets and audit projects must exactly equal this manifest scope.

## Existing verification semantics preserved

One aggregate1200-second controller/native deadline covers permission lookup, fetch, preflight, strict compilation, and canonical verification. Every spawned native child inherits a hard3GiB address-space limit and the existing one-worker environment: `LEAN_NUM_THREADS=1`, `KERNEL_REPLAY_JOBS=1`, `KERNEL_REPLAY_BATCH_SIZE=1`. Native child environments omit credentials, checker overrides, and injected Python/Lean search paths. The read-only token is used only for permission lookup and Git fetch, never printed or included in command arguments.

The script first executes supported `lake --wfail build <exact targets>`, then the unchanged `python3 tools/verify.py --changed <base> --report-json <actual report>`. It retains full raw emitted logs, exact argv/exit/time records, actual source/object/trace snapshots, the canonical report, and the real replay ledger. The validator checks requested candidate/base identity, exact target and endpoint coverage, three allowed axioms, all four canonical phases, and matching report/ledger values. Source/object/trace bytes must remain identical across canonical verification. No replay key or Lake trace is constructed by this runner.

GitHub's job timeout is30minutes to leave room for trusted bootstrap and artifact upload. The1200-second aggregate applies to controller/native work; bootstrap, post-run evidence copying, and upload are additional overhead. This is the same separation used by the existing hosted gate. Partial logs and failure status are preserved when available. Disk exhaustion or hard job termination can still prevent artifact upload; the runner never turns missing evidence into acceptance.

## Integration prerequisites and deliberate limits

Owner28/managers must review and install one shared controller on main. Installing `tools/branchless_gate.py` is a repository tooling change and requires the repository's full tooling gate; the18 local fixture tests do not replace that gate. The supplied workflow uses the existing reviewed `actions/checkout@v4`, `actions/upload-artifact@v4`, and Elan bootstrap pattern; no alternate checker provider is introduced.

Future candidates must include the installed controller and protected workflow bytes. A historical candidate that predates their installation will fail protected-file equality. Preserve its frozen mathematical bytes when preparing a compatible new candidate commit; this packet does not rewrite any existing candidate.

A first hosted integration must confirm permission lookup with its actual read-only job token, immutable-SHA fetchability, the installed runner location, and actual canonical reports. No such run has been launched. Fresh compilation may exceed1200seconds for a large dependency closure, yielding an honest incomplete result. This minimal implementation offers no unbound cache fallback.

## Local validation and provenance

Run the recorded tests with `python3 -B -m unittest discover -s <packet-directory> -p test_branchless_gate.py -v`. They use temporary local Git repositories and the exact existing source scanner fixture. They do not invoke Lean, Lake, lean4checker, the canonical verifier, or network operations. The fixture verifier is intentionally inert and is never executed. `python-tests.log`, `validation.json`, and `packet-manifest.json` bind the actual local test outcome and packet bytes.

The workflow command order, resource policy, report fields, source scanner, and genuine artifact collection follow `work/hosted_run_completion/{workflow.yml.in,run_exact_gate.sh.in,hosted_preflight.py.in,collect_hosted_evidence.py.in}` and its saved owner1 references. The scalar/mathematical source tree was not modified for this packet.

Official references checked during preparation:

- https://docs.github.com/en/actions/reference/workflows-and-actions/events-that-trigger-workflows#issue_comment — default-branch workflow and `GITHUB_SHA` behavior; regular issue versus pull-request comments.
- https://docs.github.com/en/actions/reference/security/secure-use — least token permissions and avoiding untrusted shell interpolation.
- https://docs.github.com/en/rest/collaborators/collaborators#get-repository-permissions-for-a-user — authenticated repository permission response and metadata-read permission.
- Lean4 v4.19.0 `src/lake/Lake/CLI/Help.lean` and `Main.lean`, already saved in `work/hosted_run_completion_review/lake_cli_reference.json`, establish the existing `--wfail` option.
