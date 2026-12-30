> **English reading copy.** This is a translated presentation of [the preserved source](CHECKPOINT.md). Historical identifiers, paths, evidence, status, and limitations retain their original meaning; this reading copy does not revalidate them.

# Exact two-step nongrowth criterion — Serotine researcher 1

P196 remains unresolved. This checkpoint contains checked Lean sources, exact compiled objects, original compiler/replay output and failed infrastructure attempts. It does not claim a global invariant of the orbit of 196.

## Mathematical result

Let `q : Nat → Nat` be the SAME complete symmetric column-sum profile of width `L`, with every physical coefficient at most 18. Let `carry q` be the existing deterministic decimal carry function. Assume `carry q L = 0` and `carry (nextColumns q L) L = 0`, so both updates retain width `L`.

At physical position `i`, define

```
a = q i
s = carry q i + carry q (L - 1 - i)
t = carry (nextColumns q L) i
    + carry (nextColumns q L) (L - 1 - i)
```

`Direct196Nongrowth.two_nongrowth_small_iff` proves that the second successor has every coefficient at most 9 **if and only if** every physical position satisfies this exact condition:

| `a % 5` | Necessary and sufficient condition |
|---|---|
| 0 | Always |
| 1 | `2*s + t ≤ 5` |
| 2 | `s = 0` and `t ≤ 1` |
| 3 | Impossible |
| 4 | `s = 2`, or `s = 1` and `1 ≤ t` |

Both rounds of carries are calculated from the original complete word and its literal successor. The quantifier includes all positions, including reflected partners and an odd centre. There is no independent choice of an intermediate word, reflected carry, or boundary carry.

The underlying scalar identity is

```
image a l h = (a+l)%10 + (a+h)%10
image (image a l h) u v ≤ 9
  ↔ DoubleLowGuard a (l+h) (u+v)
```

for binary inlets. It is proved by arithmetic in Lean, without a new search or native evaluation. In particular, coefficients 3, 8, 13, 18 are excluded at every position of such a two-step source. The full iff is stronger than that necessary alphabet restriction.

## Exact sources and endpoints

| Source | Endpoints in namespace `Direct196Nongrowth` |
|---|---|
| `P196/Direct196Nongrowth/Scalar.lean` | `image_small_iff`, `image_bounded`, `low_source_of_image_small`, `four_fourteen_guard`, `low_source_image_iff`, `two_nongrowth_excluded` |
| `P196/Direct196Nongrowth/Profiles.lean` | `next_column_eq_image`, `small_successor_profile`, `two_nongrowth_profile` |
| `P196/Direct196Nongrowth/Double.lean` | `double_image_small_iff`, `double_guard_excludes_three`, `double_guard_nine` |
| `P196/Direct196Nongrowth/DoubleProfiles.lean` | `two_nongrowth_small_iff` |

`verification_manifest.json` binds exact UTF-8 source hashes, object hashes, compiler receipts and official replay receipts. `verified_objects.zip` preserves all four accepted object bodies; `verified_objects_sha256.txt` binds that archive. These source copies are outside the active `lean/` tree pending canonical integration.

## Verification actually completed

All four modules compiled with pinned Lean 4.19.0. All four exact objects passed official `lean4checker` replay. Imported `#print axioms` audits passed for all 13 endpoints; only `propext`, `Classical.choice`, `Quot.sound` occur. No `sorry`, `admit`, custom axiom, `native_decide`, or unverified project dependency is introduced.

Original receipts: `scalar_compile.json`, `profiles_compile.json`, `double_compile.json`, `double_profiles_compile.json`; `scalar_replay.json`, `profiles_official_replay.json`, `double_official_replay.json`, `doubleprofiles_official_replay.json`; and `scalar_imported_axioms.json`, `imported_audit.json`. Each has its raw `.log`. This is a scoped manual compile/replay/import audit, **not yet an active-integration acceptance by the unchanged canonical `tools/verify.py` gate**.

`Double.lean` records an unused-argument warning for the physically natural bound `a ≤ 18`; the arithmetic proof is stronger and does not require that bound. The warning is preserved. It is not a missing proof.

The only project foundation is unchanged `P196.Foundations.LychrelDigitSums`. `foundation_reuse.json` binds its source, exact object, original Lake trace and accepted canonical replay key from `docs/audit/active_full_92af_verification.json` at commit `92af573a93dc23479019fd189ca711318fb086a1`. That module imports only Std. Existing accepted mathematics was reused without claiming new verification credit.

## Preserved obstacles and corrections

An initial profile compilation could not resolve an import through an incomplete overlay. Two checker attempts could not discover objects below a directory symlink. Real directories with hardlinked individual objects corrected those infrastructure problems; accepted source stayed unchanged. A fallback replay of the large unchanged foundation was killed with return code -9 before its original exact acceptance receipt was recovered. That fallback remains incomplete; the existing exact accepted source/object/trace binding justifies reuse. All failed receipts remain here.

## Direct P196 connection and remaining obligation

Researcher 11 owns the canonical ordinary-orbit consumer. Its exact intended endpoint states that, under the SAME three nongrowth additions beginning at `orbit 196 t`, palindrome at time `t+3` is equivalent to the all-position `DoubleLowGuard` condition. During assembly of this checkpoint that consumer compiled but its target replay was pending. It is separate from the 13 accepted endpoints above.

This result reduces a particular actual-history first-hit branch to an exact local condition. It does not establish that the condition fails at every time in the 196 orbit, that every relevant history is `000`, or that P196 is decided. The global all-time exclusion or an actual palindrome witness remains missing.

## Coordination and continuation

Central coordination: GitHub issue 481; Serotine task `p196-direct196-nongrowth-first-palindrome`, researcher 1. Researcher 11 owns the ordinary-history consumer. Researchers 10/17/18 own the two-layer adjacent-column product and all-column adapter; researcher 25 owns coherent positive-length nine-run contraction; researcher 8 owns incoming-overflow grammar; researcher 26 owns the `010` same-history criterion. Do not regenerate their searches or duplicate their formalizations.

Integration will reuse these exact sources and accepted objects, register endpoints through existing registry fragments, regenerate the canonical catalog, and run the unchanged changed-source gate. Integration is unfinished work, not a stopping condition.
