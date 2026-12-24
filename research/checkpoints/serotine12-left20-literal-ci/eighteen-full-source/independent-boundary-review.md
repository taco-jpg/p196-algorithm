# Independent review of the eighteen-tail source partition

**PASS: static source partition only.** No Lean compiler, checker, imported axiom audit, or trajectory evaluation ran in this review. The source remains pending. No runtime or memory guarantee follows from dividing the finite obligation into files.

The independently executed review command was:

```text
python3 lean-work/evidence/EighteenLiteralSplit/independent_boundary_review.py
```

It exited0 after 5,582 static checks, with0 failed checks. The complete check list is saved in `independent-boundary-review.json`, SHA256 `4a5f9bcd703f97c55c374a176ac07d6f51b73bf3e7c0ba91cab13f06082ce10e`.

## Exact sources reviewed

The frozen manifest is SHA256 `73cb9193d32b4d10ee55f2ebafcf4dfbd12169a250b3bfd2271eac00bb9e43ad`. The current symbolic `Certificate.lean` is SHA256 `48ebdba91f5dadebfcb8dcdfbe6fc500eb033052ce8fcd1b64bede2ee3afec9f`. The full report binds the registry, closure manifest, review script, all module sources, 和 all source snapshots by their actual bytes.

The old uncompiled certificate is preserved exactly at `monolithic-uncompiled/Certificate.lean.txt`, SHA256 `3098520ee8eaadcca8b6a02e0f63098743efd7642d59c758ad50862f02fce0d3`. Its source status has not been upgraded.

## Finite obligation 和 coverage

There are exactly19 first coefficients, `a=0,...,18`, 和 exactly18 fresh second coefficients, `b=0,...,8,10,...,18`. Their Cartesian product has342 distinct pairs. Every case module states the unchanged predicate

```lean
∀ t : Fin 76,
  NeutralNineBoundaryClock.NineteenLiteral.originalFollows 228 t.val
    ([a,b]++List.replicate 18 9) = false
```

with the corresponding fixed literal `a,b`, using `decide +kernel`. Every complete case-module body was compared against this independent template, including its import, namespace, options, theorem name, phase binder, literal word, horizon, proof command, 和 audit endpoint. There is no coefficient9 in the second fresh coordinate, no missing first coefficient9, no restricted phase subset, 和 no replacement checker.

The19 symbolic row modules each enumerate exactly the18 fresh second coefficients. Their imports, disjunction order, `rcases` branches, 和 calls match the same literal pairs. The top certificate enumerates exactly19 first coefficients 和 calls the corresponding row theorem. These symbolic modules contain no trajectory decision.

Thus the new obligations cover exactly `19*18*76=25,992` starts. The `b=9` branch continues to reuse the separate nineteen-tail theorem after the exact identity

```lean
[a,9]++List.replicate 18 9 = a::List.replicate 19 9
```

This supplies the other `19*76=1,444` starts without duplicating their numerical decisions. The full domain remains all `19*19*76=27,436` starts.

## Preserved mathematical interface

The private `fresh_rejects` signature is byte-identical to the original source. Its finite list-bounded second coefficient remains `(List.range 19).filter (fun b => b != 9)`. The new proof extracts `b<19` 和 `b≠9` from that same membership, then supplies the original `a.val`, `b`, 和 `t.val` to the symbolic case assembly.

The complete original text beginning at `private theorem rejects (a b t : Nat)` through the module end is byte-identical. In particular, the `b=9` proof reuse, full-domain `survivors_eq_nil` statement, membership contradiction, 和 public audit command remain unchanged.

`Domain.lean`, `Actual.lean`, 和 `Exclusion.lean` match their checkpoint7 bytes 和 preserved snapshots exactly. Their source hashes remain respectively:

| Module | SHA256 |
| --- | --- |
| Domain | `c46e9792db65d2a9a8e36261acdc42b11cc6dff93a3061194a352485b40ce076` |
| Actual | `37bd1d68e98d533cb05255094b6131eb7425bc47b2802be8182bfead74830bfc` |
| Exclusion | `dc93a0a26df2da1e4891b66b0f74b28d014545c56880986191faf22d6d849478` |

No physical premise, actual row, crop, guard, or modulo228 target has been changed by this partition. The physical consumers retain their original conditional dependencies.

## Registry 和 closure

The complete eighteen-tail registry contains365 modules 和367 distinct public endpoints:342 fixed-pair modules,19 symbolic row modules, 和 the original Domain/Certificate/Actual/Exclusion modules. Every declared public theorem matches its registered owner; module order respects all dependencies internal to this registry. All365 source snapshots are byte-identical to the active corresponding source.

All505 closure sources match their recorded hashes; every explicit P196 import occurs in that closure. The status partition is exactly the manifest's365 pending eighteen-tail sources,120 unchanged accepted-source dependencies, 和20 unchanged pending nineteen-tail sources. This audit checks the source identities 和 dependency map; it does not independently replay those accepted dependencies or upgrade the pending ones.

All21 active nineteen-tail source identities listed in the frozen manifest also remain unchanged. No active nineteen-tail gate source or stage was edited by this review.

The final eighteen-tail exclusion still requires successful strict compilation, official replay of the same objects, 和 imported axiom audit for every pending dependency 和 endpoint. The stored exploratory scan 和 this source review are separate evidence; neither substitutes for those proof gates.
