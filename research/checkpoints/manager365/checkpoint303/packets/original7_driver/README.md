# Original7 fifteen-target native driver — prepared, disabled

Task: `p196-manager365-original7-first-return-native`.
Actual owner ledger: https://github.com/taco-jpg/p196-algorithm/issues/506#issuecomment-8245182641.

## Frozen executable inputs

- Driver: `711f41cf9d9b89fa5ee927ad4fe5090808e2c4cc`, 76062 bytes, SHA256 `0d699b15d8422acd8fc7a32c2e04884375b5a40773483ce5e17875851e1b864a`.
- Input: `3faaa9182164dad5c383c0c1ff5f999285cce745`, 1501968 bytes, SHA256 `61f6d1a4f7875b64b4e5bc1e0a8285a3ee205ee4164d783a83a20fb62b0097e3`.
- Contract: `7cb88478a87ddcb7683562132fe054e9d4e31f04`.
- Exact41-span whole forward/inverse against98cf: `89ab44609be73612190a75372f1954023046b453`.
- DATA/source checks: `f31dd3e56d79ccc7275e06cd3f78258f7ee7e52f` —814/814.
- Author source review: `f9a748d226b8f7a12c951d6a1f5428dea91af64c` —19 topics, source-only.

The driver does not activate itself. An authenticated parent launcher must supply the genuine new task/run/attempt record, the same first-step START, the exact runtime build record, and the successful materialization result.

## Invocation contract

```text
python3 execute_original7.py
  --bundle INPUT_BUNDLE.json
  --bundle-sha256 61f6d1a4f7875b64b4e5bc1e0a8285a3ee205ee4164d783a83a20fb62b0097e3
  --owner-record /absolute/evidence/OWNER_RECORD.json
  --workdir /absolute/fresh-driver-directory
  --provider-root /absolute/providers
  --materializer-result /absolute/providers/evidence/RESULT.json
  --lean-root /absolute/toolchain
  --checker /absolute/checker/.lake/build/bin/lean4checker
  --runtime-record /absolute/evidence/RUNTIME.json
  --task-start-monotonic SAME_ORIGINAL_FIRST_STEP_START
```

This is a nonoperative argument template. The owner creates all actual paths and records; placeholder values are never an authority.

## Exact scope

15 fixed targets,45 serial gates: strict compile, official same-object kernel replay, full imported audit. All30 Lean source/audit bodies are literal published inputs. The endpoint uses existing combined8/50 audit9b0e; total80 examples,394 explicit arguments,80 ordered axiom queries,37 empty definition queries.

All250 accepted source/object providers are reused from the already materialized500-file root. The driver does not acquire, compile or replay any provider. Its closed graph has265 modules,428 project edges and8 external Std/Lean imports. Later five-arm, balance and counterexample targets are excluded.

NextGuard7a15 is explicitly a NEW verification because the historical original object/replay custody was not recovered. The currenta208 full3/13 audit is new; the original audit locator remains UNKNOWN.

## Clock and runtime

New600-second enclosing task, START before binding wait, acquisition, checker build and materialization. Driver proof/capture work stops at START+585; driver terminal alarm and parent hard exit are START+598. No old task allowance is imported or reset.

The officialLean4.19 release and official checker sourcee11f65c are fixed. The checker is built once by the owner, and its actual output/build logs are observed and protected. Historical checker4265 is not an operative pin. The original1471 standard-file manifest126f9d68 is retained byte-for-byte.

## Failure and custody

Stop on the first failed gate. Per-target ACK is written after all3 gates and before optional gzip transport. Original stage logs, raw objects, failure records and partial products remain. Missing/truncated capture is explicitly labelled; it is not recovered evidence. Final success is NOT_ADOPTED until Root completes original evidence intake.

Root owns launcher/workflow/actual binding, process-tree cleanup and publication. No native/host/parse/ref/activation was performed while preparing this packet.
