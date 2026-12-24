# Original X07 time-three exclusion: source checkpoint

Status: UNCOMPILED / UNREPLAYED. No new Lean acceptance is claimed by this checkpoint.

Parent immutable checkpoint: 74f9dbd4b495d1a7593f0221ae8eb8370722698c. Earlier accepted endpoint modules, actual objects, compile/replay/audit receipts remain at ancestor 8437ea20e44a5092a17f5a9c477f2f0fff3ccaac.

## Intended exact theorem

In namespace X07OriginalThird, original_third_no_larger_repunit quantifies over family : Bool, m k q : Nat, h = X07FourStep.originalWidth family m, k > h, q > 0. It excludes orbit 10 (X07FourStep.originalSource family m) 3 = (10^k - 1) * q. No target Guarded or quotient residue premise is added.

The source retains the original family, original parameter, canonical ordinary reverse-add orbit, 和 every larger exponent. It consumes the pending Complete bridge rather than substituting a stand-alone endpoint sequence.

## Actual mathematics retained

For X = 10^h, the exact time-three balances are:

A, h = 9 + 10*m:
1010101010 * N3 = 16528925610*X^2 - 7070707061*X + 541781450.
The numerator factors as (10*X-1)*(1652892561*X-541781450). The denominator must remain. Accepted numerical-factor rigidity forces the only remaining exponent k=h+1. The resulting equation 1010101010*q = 1652892561*X-541781450 contradicts modulo41: the left side is0; the right side is19. The generic threshold covers m>=2. The actual m=0,1 values, finite remainder leaves, 和 size tails are present in source but their kernel evaluations have NOT been run.

B, h = 13 + 22*m:
1100 * N3 = 13110*X^2 + 87769*X - 88900.
Accepted rigidity covers every m>=0. The only remaining exponent k=h+1 requires the incompatible affine coefficient equation 87769=887689.

Existing PaperX07Rigidity no_guard_return_before_three / three_addition_rigidity require a target Guarded premise, including the target quotient congruence modulo9. The exact API-scope audit is retained. Existing first/second unrestricted classifications are reused by a separate still-pending first-return consumer; this checkpoint does not reprove them.

## Sources 和 review

source/ThirdComplete.lean.txt is the exact 20550-byte grouped source, SHA256 b9c3d56b06c79ad7706abc761e0b7b49610e45a0733199581133956692f8aaad. It groups five unchanged component bodies, preserving36 public declarations 和6 private helpers. The independent source review found no blocking statement/mathematical issue; its SHA256 is21cbab62bcf25f590e4bdd6f5d3d50be88b0875370d89eaf4c78537e13c6d934. Review is not compilation, replay, or evaluation of finite leaves.

The original manifest SHA256 is909baadc0744669c20a4acff9655b2067b0b202e006a0b3387955a97d5a5520f. Source snapshots use .lean.txt so this checkpoint does not enter the active Lean tree. Restore original paths using checkpoint_inventory.json; do not reinterpret source-only manifests as acceptance.

## Exact prerequisites 和 remaining proof obligations

P196.X07FourStep.Complete, SHA256 d748c47281815850a330fa92002a15ac16ff01729448278c7306388c26f428b1, still needs its reserved native009 compile, same-object official replay, 和 imported axiom audit. It is waiting for the actual native008 completion/release. Frozen accepted imports are reused. Then ThirdComplete itself needs a separately coordinated native gate, error fixes if required, exact object replay, 和 endpoint audits. No sorry/admit/custom axiom/native_decide is permitted.

complete_scoped_gate.py preserves the current exact runner with persistent byte-identical runtime paths, attempt snapshots, timestamps, one-thread/one-CPU affinity, 2GiB address-space cap, 和1200-second per-stage limit. It is a runner snapshot; its ROOT-relative installation path must be restored to the continuation directory before execution. It has not been run for Complete or ThirdComplete at this checkpoint.

No main/ref update, registry change, full-repository PASS, infinite-orbit theorem, or conclusion about seed196 is claimed. P196 remains unresolved. Source work continues after this checkpoint.
