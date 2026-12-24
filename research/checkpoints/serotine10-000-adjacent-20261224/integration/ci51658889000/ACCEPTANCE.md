# Accepted whole-word bridge 和 actual-196 boundary exclusion

Source commit: `f5485ebfc6e8ecd7f4b130b59e216d1836fc45f3`.
Actual GitHub Actions run: `51658889000`, job `159682960007`.
Original artifact: `17798032810`, 16,283,025 bytes, SHA256 `ffca47ccbdbde2c7b79a0cc976e53914f5339481e288ea11cc1de2dcd0518f22`.
Original report SHA256: `633b164deef5d5b8b6475832f3f56497da3dd2301dbeba83ae508977ce57aa8d`.
Independent source/object/replay binding SHA256: `8f871d5a8c7ef3d917af87ecb86d9a39ed00c3aa73510f64c7b7f8def11921bf`.

## Mathematical statements 和 scope

`FullWordPath.closed_path_iff` proves the complete equivalence for a bounded symmetric coefficient word `q` of width `L`: a closed product-state path exists exactly when `carry q L = 0`, the next fixed-width profile also has final carry zero, 和 every coefficient of the second output profile is at most 9. The argument treats the entire word, retaining shared physical carry tracks 和 odd centres.

`FullWordPath.actual196_incoming1000_iff` applies this equivalence to the same canonical digit representation of `orbit 196 t`. Given the original incoming overflow, a closed path for the actual next profile is equivalent to three successive zero final carries 和 `Palindrome (orbit 196 (t+4))`. Canonical representation 和 the overflow premise are explicit.

`Incoming1000NineExclusion.actual1961000_single_center_excludes_palindrome` excludes an infinite family of these actual-orbit windows. For any `k > 0`, start with a canonical width `2*k+2` representation, require the four actual carry outcomes `1,0,0,0`, 和 require the first `k` interior coefficients of the post-overflow profile to equal 9. Then `orbit 196 (t+4)` is not palindromic. The accepted boundary theorem forces the relevant symmetric row to have outer coefficients 1, interior nine runs, 和 central coefficient 16. Its exact coefficient sum is divisible by 3, conflicting with the previously accepted seed-196 invariant. Every width, shape, canonical-representation, 和 carry hypothesis remains in the Lean statement.

`TripleSupport.actual196_three_nongrowth_triple_support` supplies a coherent three-adjacent-column restriction for the same actual three-nongrowth history ending in a palindrome. Its three coefficients are explicitly non-nine, 和 their carry witnesses remain shared. The finite relation is not asserted to realize arbitrary whole physical words.

The ordinary `Incoming1000.incoming1000_first_hit_family` 和 the parity consumers also passed. The ordinary family concerns its stated constructed numbers; orbit membership is not added. The six `ExactTable` endpoints were already accepted separately 和 now have canonical integration with the identical original object. P196 itself remains unresolved.

## Actual verification

The unchanged repository verifier ran with `BASE_COMMIT=c8cf42b01cf6f21ff19028106d30c2d104460b4f`, `LEAN_NUM_THREADS=1`, `KERNEL_REPLAY_JOBS=1`, 和 `KERNEL_REPLAY_BATCH_SIZE=1`:

```sh
timeout 1200 python3 tools/verify.py --changed "$BASE_COMMIT" --report-json "$RUNNER_TEMP/r17-adjacency-verification.json"
```

The genuine original log records successful compilation, 21 selected modules, 13 unchanged previously accepted replay keys, 8 fresh SAME-object `lean4checker` replays, 135 imported endpoint audits, 和 `ALL CHECKS PASSED`. No incomplete replay remains. Observed endpoint axioms are restricted to `propext`, `Classical.choice`, 和 `Quot.sound`.

The unchanged-original-import guard subsequently passed for 14 modules. Every one of their source/object/trace keys matched its original accepted full-report key from `92af573a93dc23479019fd189ca711318fb086a1`; no fallback ledger match was needed. No original dependency proof received new mathematical credit.

The independent artifact binder checked the original ZIP digest/CRC, exact source commit/base, unchanged verifier/support hashes, exact target registry, every requested endpoint, every source/object/trace/replay key, all 13 previously accepted objects, 和 the separately accepted `ExactTable` object `8051d9614f4dc512de35b51667a2d5dfc08d9936eb279eb76dbae50ce87c868f`. The binder performed no native proof calls. Only after those checks were complete were the eight newly integrated target objects 和 missing original-import products installed locally.

## Permanent evidence 和 reuse

The unmodified GitHub artifact is stored as the two ordered exact byte files `original-ci-artifact.zip.part01` 和 `original-ci-artifact.zip.part02`. Run `python3 restore-original-artifact.py` from this directory to verify each part, reconstruct `original-ci-artifact.zip`, 和 check the original digest plus ZIP CRC. `archive-parts.json` binds both Git blobs; the actual local reassembly receipt is `archive-reassembly.json`. The two-part representation is required because base64 encoding of the original 16,283,025-byte archive exceeded the observed 16 MiB MCP request-body limit. It contains the complete target source/object products 和 the embedded `_temp/r17-original-dependency-products.zip` with the 14 accepted import products. `original-dependency-bindings.json` records that embedded archive's exact digest. Extract the embedded archive from the original ZIP when resuming; a separate duplicate binary archive is unnecessary.

`official-report.json`, `official-verifier.log`, `full-lake-build.log`, `lake-build-invocations.jsonl`, 和 `original-job.log` preserve actual execution evidence. `artifact-binding.json` records the independently recomputed identities. `local-installation.json` records subsequent local writes. The original failed sources, actual compiler errors, exact owner repairs, 和 independent source reviews remain in the preceding immutable checkpoints.

Mathematical authorship remains with researchers 10, 18, 25, 和 29 for their respective modules. Researcher17 performed the coordinated finite-source implementation, canonical integration, execution, 和 evidence binding. The original 13-module project retains its prior credit. This is a changed-source project gate; it does not claim a full main-branch rebuild or main activation.
