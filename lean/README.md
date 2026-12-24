# Lean formalizations

This is the active Lean 4.19.0 project. Module paths under `P196/` remain stable so existing imports and proof maps keep working. Shared modules stay in `P196/Foundations/`; marked legacy draft groups retain their existing paths.

The [result index](../docs/RESEARCH_INDEX.md) maps each group to its scope and roots. The [draft index](../docs/DRAFT_INDEX.md) separates source verification from independent scientific review. Exact endpoint contracts are in [registry.json](registry.json) and [registry.d/](registry.d/). New groups use one named fragment rather than a competing result list.

Run from the repository root:

```sh
python3 tools/verify.py
```

This checks active registration, source restrictions, build, kernel replay and endpoint axioms. Add `--report-json /tmp/p196-verification.json` to keep separate, explicit outcomes for each stage. It does not build sources hidden inside release ZIPs or old Git tags. [Verification evidence](../docs/VERIFICATION.md) records the full check matching the organizational baseline, including previously accepted kernel-replay keys.

For a change:

```sh
python3 tools/verify.py --changed origin/main
python3 tools/research_catalog.py --write
python3 tools/research_catalog.py --check
python3 tools/check_references.py --check
```

A changed-only run scans all active source rules but builds and audits only affected dependencies. A paper is not formalized merely because it links to a compiling module: its actual hypotheses and conclusion must match the endpoint.

For a source-policy check without compilation, use `python3 tools/verify.py --rules-only`.
Its output is explicitly limited to source rules. `python3 tools/check_lean_evidence.py`
compares all active mathematical input bytes with the recorded full CI receipt; it
also does not run Lean. Historical sources have a separate [archive audit and
isolated build guide](../docs/audit/ARCHIVED_LEAN.md).
