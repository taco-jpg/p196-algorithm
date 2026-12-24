# Exact original gate retry after tooling invocation repair

The complete original failure is retained in parent d11ffb4208e616cc938de5f38a26d308ea0ee765. Only the locator subprocess now receives ELAN_TOOLCHAIN=leanprover/lean4:v4.19.0 和 invokes elan which lean. The returned executable must pass all original compiler/shared-library/version checks. The official checker-source build 和 all proof-stage bindings remain unchanged.

Root exact-delta review 和 researcher17's actual57-check independent review passed. This candidate updates only bootstrap4529f61b, its control pin14307f10 和 the workflow digestc7ef76a2; all original source592c/full2audit79d9/27imports/3proofstages/1CPU/8GiB/1200s conditions are unchanged. Whole original failure, old3files, raw tool receipts, diff 和 official source evidence remain preserved. No new target acceptance is asserted before the actual retry completes. Root10 is the sole publisher/activator on the same existing finite route; main is untouched.
