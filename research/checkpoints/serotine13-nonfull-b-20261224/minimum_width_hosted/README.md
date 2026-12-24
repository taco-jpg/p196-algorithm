# New minimum-width theorem gate

Reviewed source; no hosted or local native execution yet. `preparation_hold` is false. The workflow is bound to the isolated CI ref `research/serotine13-nonfull-b-verify-20261224`; its activation is recorded separately from mathematical verification.

Target: `P196Research13.BNonfullMinimumWidth`, source SHA256 `f25fa407da48103ab1a97f0543082c73f0c626fca0a870f55f9380601f30126f`. Four public endpoints are audited. The candidate remains `.lean.txt` outside the verified project catalog; only the isolated workspace receives a correct `.lean` module path.

```sh
python3 -B runner.py --pins pins.json --work WORK --output RESULT --validate-only
python3 -B runner.py --pins pins.json --work WORK --output RESULT --identity-only --local-inputs LOCAL_MAP.json
python3 -B runner.py --pins pins.json --work WORK --output RESULT
```

The first mode validates prepared sources. The second restores exact accepted dependency bytes from supplied local artifacts. Neither mode starts Lean or a checker. The second mode has passed on 145 imports: 143 P196 modules plus the previously verified numeric/suffix modules. This data-restoration result does not verify the new theorem.

The execution mode performs one strict Lean 4.19 compile, one same-object official replay, one independent four-endpoint imported audit, sequentially. Each native stage receives 8 GiB address-space, 1200 second CPU, 1200 second wall limits. Actual commands, exits, logs, memory samples, source/object hashes are saved. No targetless/broad checker invocation or `--fresh` is used. A failed stage prevents later stages. Any compiled object is exported with its actual gate status.

P196 dependencies are restored from Gate5 artifact `17791409213`, run `51645671927`, source `5f7ca5743b0879454e566107c80a7f2755373e4e`. Every source/object/trace triple is bound to original Gate5, A6, or Gate12 acceptance. Gate12 is report-only: its accepted source hash plus original replay key binds recovered object/trace bytes. Original reports/ledgers stay unchanged. No accepted dependency is compiled or replayed again.

Numeric dependency package: commit `9fd63da545496b5a86e8ca431b36e85a1ff6ce3f`, SHA256 `fd6a83f24590d2aebc41999c4476108f4ccd6006d410ac711b3ee215d0441296`. Suffix package: commit `ca29ff88c921732a13a473e01b530604ca8ace67`, SHA256 `4498c1a7b32e00831f74648f00a5d677ab255195d65c8612b3bc0b3887c652be`. Original successful gates retain their original attribution. Old pending-B receipts remain unchanged; Gate5 completes the exact B object independently. Earlier interrupted local replay remains unobserved.

Runtime artifact `17787232837` is reused exactly. Official checker source commit: `e11f65c651edd58d68ba260015d2bfde5102cd7f`; source-bundle SHA256: `c8f3a9b8277c5fca1ee17acb40dab7163be7f8d802b83f6767875989a2189a9e`; binary SHA256: `4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9`. Original export files plus all 4617 runtime entries are checked. No compiler/checker build occurs.

The intended result is one new theorem module with four endpoints. It does not claim a canonical whole-project pass, registry acceptance, complete P196 resolution, dependency proof, or ledger modification.
