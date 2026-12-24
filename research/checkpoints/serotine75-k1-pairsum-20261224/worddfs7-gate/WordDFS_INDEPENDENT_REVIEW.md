# Independent review: whole-DFS word-guard refinement

Status: SOURCE_ONLY_INDEPENDENT_REVIEW. No Lean compiler, checker, replay, workflow, download, or proof execution occurred. Producer, audit, binding, 和 dependency sources remain unchanged.

## Frozen packet

| Input | SHA-256 |
| --- | --- |
| `WordDFS.lean.txt` | `4b97b119374ede53748eb05b99678f60236ac9ac52b45d06da61f59f2541edc3` |
| `ImportedAudit.lean.txt` | `948faca6564b9dd5da3f8420c8b3e3f715fba28249cf1603ee1af11fdd758c3c` |
| `SOURCE_BINDING.json` | `e4ac7a08912ac57227f773a7f17c2b7368a04526bac9f00d19c41d06aa053bef` |
| Imported `WordHorizon.lean.txt` | `df712b5036ed549ac571aaf9f36a7ef43e8ed576744a32d15cac834b33e0708e` |
| Imported `DFS.lean.txt` | `282ec74ed9a1e1bd4efe424c9cfe66f3de107a788f4cf6265b87f5f1591c4e5e` |
| Original `kinkdfs_mask.cpp` | `289455f35f689c4f4eb331f987ae4fba51816c973ca5cd63e67ca2d95122ef76` |

Each pin above was checked against actual local bytes. The original C++ reference is blob `e84723cbd3d0d0c4321701227a2d623895af86e6`, previously bound to commit `5e2c65788a842d3848ce9f3319e04894f2a3d1cb`; this review did not download either object.

Complete header/application comparison evidence is preserved separately in `INDEPENDENT_REVIEW.json`: 13,708 bytes, SHA-256 `2df526b3e43f7c9162a4fb4ca18b07bddd24400a2ff22dd78ed45acd1ed98266`.

## Result

No concrete mathematical defect, omitted guard, circular leaf-existence premise, producer/audit mismatch, or visible Lean proof/API mismatch was identified in this bounded review.

The substantive addition is equality of the finite functional UInt64 DFS using the actual `feasible64` guard at every node with the existing finite functional UInt64 DFS using `feasible`. This equality is derived from bounded prefix preservation. It is not an assumed per-node equivalence.

The result remains conditional on the exact imported modules. Word40's final imported audit is pending, 和 DFS16 remains uncompiled. This review supplies neither dependency acceptance nor compilation/axiom outputs for the new module.

## Prefix invariant 和 guard derivation

`FixedBound E assigned digits` requires each assigned coefficient to lie at most `2 * E.base - 2`; no bound is imposed on the unassigned suffix.

`fixedBound_put` treats the overwritten position separately. At that position the new digit bound applies. Every other position below `assigned + 1` lies below the old assigned count, so the old bound applies. The function update uses the same `i = assigned` test as its proof.

The DFS enumerates `d < 2 * E.base - 1`. With `2 ≤ E.base`, this yields the exact coefficient bound `d ≤ 2 * E.base - 2` needed by `fixedBound_put`. Thus each recursive call carries a proved bound for its newly extended prefix.

At each child, `feasible64_eq` receives:

| Required argument | Actual source |
| --- | --- |
| Lower / upper base bounds | Unchanged explicit `hb` / `hb32` |
| Initial ten frozen coefficients | Unchanged explicit `hfrozen` |
| Assigned coefficient bounds | Newly proved `hnext` |
| Legal frames through horizon | Unchanged explicit `hlegal` |

The bounds concern arbitrary candidate prefixes, not an assumed surviving ordinary trajectory. Each feasibility test restarts the same Program at clock zero; the legal-frame premise therefore needs no clock shift during DFS descent.

The initial frozen bound is correctly explicit. `FrameLegal (frame E 0)` bounds that frame's required next row, so it must not silently replace a bound on `currentCell E 0`.

The recursive hypothesis is used with the updated assigned count, updated digit function, 和 `hnext`. The proof rewrites the actual child guard 和 child count beneath the unchanged branch predicate. Neither guard equivalence nor a recursive count equality is an input hypothesis.

## Literal finite control

| Original C++ operation | Functional model / review finding |
| --- | --- |
| Ascending `d = 0 .. 2*b-2` loop | The same bound `2*E.base-1` in `sumBelow64`; its recurrence appends the final term after the smaller prefix sum |
| Skip an odd final free digit for odd initial length | Reuses unchanged `choiceAllowed`; under the valid recursive domain, `assigned+1=freeWidth` matches the original last-position test |
| Write `digits[assigned]=d` | Same functional `putDigit` at the assigned position |
| Test `feasible(assigned+1)` before recursion | Tests literal `feasible64 E (assigned+1) H (putDigit ...)` at every child |
| Increment leaf count at a completed prefix | Fuel-zero result is the UInt64 value one |
| Main's initial feasibility test | `searchWordLeaves64` checks `feasible64 E assigned H digits` before entering DFS |
| Already full input prefix | The initial check remains; the accepted branch then has zero fuel |
| Fresh per-offset leaf count | Functional result represents leaf accumulation for one search; no nodes/prunes counter or outer-offset aggregation is claimed |

The arbitrary `remaining` refinement theorem compares two total mathematical functions. Actual C++ calls additionally obey `assigned + remaining = freeWidth` 和 `assigned ≤ freeWidth`; the wrapper uses `freeWidth - assigned`, while `PrefixFits` supplies the latter bound for the concrete-continuation corollary. Inputs outside the executable domain do not receive an imperative execution claim.

The immutable update retains arbitrary stale suffix values. The imported Nat DFS prefix-extensionality proof shows why suffix restoration is unnecessary. New guard equivalence applies to every bounded assigned prefix without inspecting that suffix. No array-state, aliasing, stack, or operational execution proof is supplied by this module.

## Horizon zero 和 leaf existence

The equality, modular-count, 和 bounded zero-equivalence statements quantify over arbitrary `H`, including zero. At zero, `hlegal` is vacuous but the explicit base/frozen/fixed bounds remain. `feasible64` still performs its initial odd-centre empty-mask check before the zero-step run; the word wrapper preserves this behavior. The code does not replace zero-horizon feasibility by unconditional truth.

The C++ command-line entry rejects `H < 1`; zero horizon here is a mathematical extension of the shared decision functions.

The concrete nonzero/exclusion endpoints retain `1 ≤ H`, `PrefixFits`, every legal-frame premise, the SAME `ConcreteStep` continuation, 和 the no-wrap bound. `prefixFits_bounds` derives both initial frozen bounds 和 fixed-prefix bounds using legal values within the modeled window; `assignedBound` justifies indices `10+i`.

The imported positivity proof was inspected beyond its header. It chooses `X (10+assigned)`, proves that choice lies in the enumerated range, extends `PrefixFits`, derives the odd-final choice restriction from `centreEven`, obtains feasibility from the existing continuation-retention theorem, 和 inducts on the remaining suffix. The leaf is constructed along that fitting path; no accepted DFS leaf or positive count is assumed.

The final exclusion theorem negates exactly that represented continuation class. It does not establish existence or nonexistence of an ordinary decimal trajectory without the independent physical interpretation.

## Counts 和 no-wrap

`searchWordLeaves64_toNat` gives the exact equation

```lean
(searchWordLeaves64 E H assigned digits).toNat =
  searchLeaves E H assigned digits % UInt64.size
```

It requires no no-wrap premise. Its proof first uses the new whole-search equality, then the existing `searchLeaves64_toNat` API.

Zero equivalence explicitly requires `searchLeaves E H assigned digits < UInt64.size`. Both the concrete nonzero result 和 zero-based exclusion retain that same bound. The module neither infers no-wrap from a zero machine report nor removes it from a positivity claim. The imported power bound is available separately; this module does not claim a concrete run satisfies it.

## Consumed API checks

| Imported API | Use / compatibility |
| --- | --- |
| `feasible64_eq hb hb32 hfrozen hfixed hlegal` | Exact argument order matches WordHorizon; `FixedBound` reduces to its required quantified inequality |
| `putDigit`, `choiceAllowed`, `sumBelow64` | Existing definitions reused unchanged |
| `dfsLeaves64`, `searchLeaves64` | Actual old functions are the refinement targets |
| `searchLeaves64_toNat E H assigned digits` | Exact explicit argument order retained |
| `searchLeaves64_zero_iff_of_bound hbound` | Existing conclusion matches after rewriting the whole-search equality |
| `searchLeaves64_ne_zero_of_concrete` | Every original premise, including no-wrap, is supplied unchanged |
| `PrefixFits` / `FrameLegal` fields | Frozen/fixed values, assigned bound, 和 base bounds are used with their original meanings |

The helper `sumBelow64_congr` is a direct induction on the exact finite summation recurrence. Source reduction of `FixedBound`, induction generalization over the changing prefix, 和 rewrite matching remain subject to actual elaboration; no failing elaboration is asserted.

## Seven imported contracts

A separate structural check compared the actual producer headers, audit headers, 和 binding headers modulo whitespace. Results: seven matching contracts, seven fully applied declarations, seven matching axiom commands, 和 seven matching `#check @...` commands.

| Endpoint | Explicit outer argument order |
| --- | --- |
| `fixedBound_put` | `E assigned digit digits hfixed hd` |
| `dfsWordLeaves64_eq` | `E H remaining assigned digits hb hb32 hfrozen hfixed hlegal` |
| `searchWordLeaves64_eq` | `E H assigned digits hb hb32 hfrozen hfixed hlegal` |
| `searchWordLeaves64_toNat` | `E H assigned digits hb hb32 hfrozen hfixed hlegal` |
| `searchWordLeaves64_zero_iff_of_bound` | `E H assigned digits hb hb32 hfrozen hfixed hlegal hbound` |
| `searchWordLeaves64_ne_zero_of_concrete` | `E assigned H digits X hH hfirst hfit hlegal hstep hbound` |
| `zero_word_report_excludes_concrete` | `E assigned H digits hH hfirst hlegal hbound hzero` |

Every outer parameter appears explicitly in its imported theorem application. No lint suppression, `sorry`, `admit`, `native_decide`, or new axiom declaration was found in the new producer/audit text. This is a source inspection, not an executed lint or transitive-axiom result.

## Handoff

No producer repair is requested from this review. Acceptance still requires the separately owned Word40 final audit, DFS16 verification, 和 the new WordDFS producer/imported audit/axiom checks through the designated route. This packet remains outside active native gates.

Physical lattice/carry realization, executable storage/arithmetic behavior, completion/coverage of the outer search, a justified concrete count bound, 和 actual196 entry remain outside the proved-source claim. P196 remains unresolved.
