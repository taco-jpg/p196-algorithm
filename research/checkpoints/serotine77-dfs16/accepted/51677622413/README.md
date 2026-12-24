# DFS16 actual acceptance — run 51677622413

Independent actual intake: **PASS**, 374 checks. Exact candidate: `333b8fefd1a37f79904b29818e2e9badc1c08b88`. Actual job: `159744959628`. Original artifact: `17804753805`.

The sole target is `P196.K1WindowRetention.DFS`, with 16 accepted endpoints. Strict Lean compilation, official replay of the same object, 和 imported complete-type/axiom verification all returned exit code `0`. No accepted dependency was compiled or replayed.

| Binding | Bytes | SHA256 |
|---|---:|---|
| Repaired producer | 15511 | `257dc991750bd04db067085e4c3039b94b02c8a8a3339d34e2255a884f1b9b21` |
| Unchanged imported audit | 6951 | `f3ee218ad7dfa0005797b83526a78c9e05ef2c984e1cf29f46a7a859db16051a` |
| Compiled/replayed/final object | 509440 | `14d9d0e4257f7aefe02de79bc4324ef0da7b5fc879f4eb9b845d163a6f45915d` |
| Primary actual receipt | 13090 | `e61768e7e43a927060976ba6fdd9b5b7eae1cad5bbe94c7bfe2167e6c7970421` |
| Original ZIP | 5832980 | `22321408eae45bcc9864b4c4d6f3627206787d58e6907e27989d0fa3ed4786fe` |

## Mathematical contract

Every complete theorem header is byte-identical to original source `282ec74ed9a1e1bd4efe424c9cfe66f3de107a788f4cf6265b87f5f1591c4e5e`. Each imported example checks the full original type, preserving implicit/explicit binders, every proof premise, binder order, 和 conclusion. All arguments are explicitly supplied to the same imported constant.

The source repair adds `ite_true` to one simplification list 和 closes three residual definitional equalities with `rfl`. The imported audit 和 original contract ledger remain unchanged. Their source-only historical labels describe their earlier creation state; actual execution is established by the new raw receipts.

Both axiom logs contain exactly the intended 16 endpoints. Every axiom set is contained in `{propext, Classical.choice, Quot.sound}`; there is no `sorryAx` or custom axiom.

These results cover DFS retention/completeness bounds, leaf-count upper bounds, UInt64 correspondence, 和 conditional no-wrap/zero-report exclusion. The legal-frame, concrete-continuation, 和 strict no-wrap premises remain intact. No actual numerical zero certificate or global P196 exclusion is asserted.

## Native evidence

The complete actual stage records 和 raw logs are under `raw/target/`:

- `strict-compile.json` / `strict-compile.log`
- `official-same-object-replay.json` / `official-same-object-replay.log`
- `imported-types-and-axioms.json` / `imported-types-and-axioms.log`
- `strict-object-verification.json`

The replay stdout is genuinely empty; its successful process receipt is retained. The actual controller hashes the object after compilation, after replay, 和 after imported auditing. The final artifact object has the same hash.

`raw/prepared.json`, `raw/runtime.json`, `raw/global-verification.json`, the official bootstrap receipt/log, the executed controls/workflow, 和 original GitHub job log are also retained byte-for-byte.

The official Lean 4.19.0 compiler hash is `92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023`. The official checker source is `e11f65c651edd58d68ba260015d2bfde5102cd7f`, with binary hash `4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9`. All three proof stages retain 4 GiB address space, one CPU/thread, 1200-second CPU/wall limits, 64 MiB stack, 和 strict warning-as-error compilation.

The six accepted source/object pairs match the original Nat12 archive, initial receipts, final receipts, 和 direct final artifact bytes. Norm retains its original non-strict warning qualification. Historical Step metadata remains historical; the accepted runtime source hash is `5925e3fa838658b5a252370743ec3649666b9c1945b897e409cd385b2517ddc7`.

## Durable original artifact

`artifact-parts.json` records 40 immutable Git blobs. Concatenate the listed ASCII base64 part bytes in order, then decode once. The resulting ZIP is exactly the original 5,832,980-byte Actions artifact; this round trip was checked before 和 after blob creation.

The original archive includes all 64 original members. `original-artifact-members.json` indexes their exact sizes 和 hashes. `library-backing-file.json` retains the backing file identity without signed URLs or credentials. Existing dependency objects were not individually re-encoded.

`independent_acceptance_intake.json` contains the complete 374-check review, all 16 full contracts, actual stage records, standard axiom sets, exact import bindings, 和 raw-file hashes. `check_acceptance_intake.py` is a data-only reproducibility script; it does not execute Lean, the checker, or a toolchain bootstrap.

The original failed run `51676115262` remains failed. Its complete archive 和 diagnostics are already preserved under `research/checkpoints/serotine77-dfs16/failed/51676115262` in candidate `333b8fefd1a37f79904b29818e2e9badc1c08b88`.
