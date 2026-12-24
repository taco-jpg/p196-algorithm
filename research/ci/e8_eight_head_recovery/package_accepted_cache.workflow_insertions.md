# Proposed insertion only; no branch or workflow is activated by this file.
# Source context: 1f6bc60e58c1359f1208cf4a058731872b9e84f5.
# Packager blob: 95fa964efde66bb2b9ea06a1ded9ed6a3ed9ce75.
# Packager SHA256: eeda23ed0d9c2a019409b2350d6891b0af3477f449e4a8f44f7c1b906f81dc08.
# Run5 completed 24 supplemental modules: nine reused plus 15 completed.
# Its master SHA256 is c56c69b6a002c626edc6af06f0d78c4c877cfa2047a100de2962f8c95cf60a07.

## 1. Add this step immediately AFTER the existing bounded gate step and
## BEFORE the existing proof-artifact upload. It does not invoke the gate.

```yaml
      - name: Freeze only accepted supplemental cache bytes
        if: always()
        timeout-minutes: 5
        shell: bash
        run: |
          set -euo pipefail
          python3 -B - <<'PY'
          from pathlib import Path
          import ast, hashlib
          p=Path('research/ci/e8_eight_head_recovery/package_accepted_cache.py')
          raw=p.read_bytes()
          assert hashlib.sha256(raw).hexdigest()=='eeda23ed0d9c2a019409b2350d6891b0af3477f449e4a8f44f7c1b906f81dc08'
          ast.parse(raw.decode('utf-8'))
          PY
          if test -f "$RUNNER_TEMP/e8-eight-head/strict-object-verification.json"; then
            python3 -B research/ci/e8_eight_head_recovery/package_accepted_cache.py \
              --plan-sha256 "$PINS_SHA256" \
              --gate-output "$RUNNER_TEMP/e8-eight-head" \
              --source-commit "$GITHUB_SHA" \
              --output "$RUNNER_TEMP/e8-accepted-cache" \
              2>&1 | tee "$RUNNER_TEMP/e8-accepted-cache-packager.log"
          else
            printf '%s\n' 'No gate master exists; no cache package was created.' | tee "$RUNNER_TEMP/e8-accepted-cache-packager.log"
          fi
```

## 2. Append these two paths to the existing always-run proof-artifact
## upload's `with.path` multiline value. Keep all existing paths.

```yaml
            ${{ runner.temp }}/e8-accepted-cache/
            ${{ runner.temp }}/e8-accepted-cache-packager.log
```

## 3. In the existing isolated-branch receipt-preservation Python block,
## insert this hook immediately BEFORE writing receipt_manifest.json.
## Its existing `src`, `target`, imports, branch guard, manifest generation
## and single commit/push remain unchanged. No second report commit is added.

```python
          package=Path(os.environ['RUNNER_TEMP'])/'e8-accepted-cache'
          if package.exists():
              packaged=json.loads((package/'packaging-receipt.json').read_text())
              assert packaged['status']=='ACCEPTED_CACHE_PACKAGE_READBACK_PASS_NO_PROOF_RUN'
              assert packaged['source_commit']==result['source_commit']
              for filename,key in (('accepted-cache.zip','archive_sha256'),
                                   ('manifest.json','manifest_sha256'),
                                   ('SHA256SUMS','sums_sha256')):
                  assert hashlib.sha256((package/filename).read_bytes()).hexdigest()==packaged[key]
              shutil.copytree(package,target/'accepted-cache')
          package_log=Path(os.environ['RUNNER_TEMP'])/'e8-accepted-cache-packager.log'
          if package_log.exists():
              shutil.copyfile(package_log,target/'accepted-cache-packager.log')
```

## Scope and failure behavior

- The ZIP includes only the master's exact verified cache prefix, never the
  116 committed base proof pairs, a future target, or a failed/partial object.
- All seven original cache files per module, including receipt.json and
  files.json, are retained byte-for-byte. Reused receipts keep their original
  source commits; the new manifest records the current source/master/plan.
- A later mathematical failure remains a failure in the copied master.
  Packaging a verified prefix is not a new proof acceptance or workflow PASS.
- Missing/changed cache files reject before the completed output directory
  exists. Any staging directory remains visibly .partial-*; it is not copied.
- SHA256SUMS inventories members INSIDE the ZIP, not files beside the ZIP.
  The outer packaging receipt pins the ZIP and the two sidecars.
- The archive uses sorted entries, 1980-01-01 timestamps, fixed regular-file
  modes, and ZIP_STORED; its bytes depend only on the preserved input bytes.
- For a later standalone packaging job, --source-commit binds the ORIGINAL
  master's proof commit. The outer receipt records the packaging workflow
  commit separately; historical cache receipt commits are never rewritten.
  Stage logs are found by their checked action-name basenames under the
  supplied gate-output directory, then matched to their ORIGINAL hashes.
  Absolute paths inside preserved receipts remain unchanged.
- Native Python execution, AST parsing, full archive readback and workflow
  integration are NOT_RUN by this author while the host is offline.
