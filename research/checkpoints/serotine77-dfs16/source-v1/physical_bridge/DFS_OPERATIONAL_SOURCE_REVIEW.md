# K1 DFS operational source review

**Status: READ-ONLY SOURCE REVIEW. No concrete specification correction identified in the inspected packet. This is not compilation, kernel replay, imported-audit acceptance or C++ execution verification.**

## Exact inputs

| Input | Bytes | SHA-256 |
|---|---:|---|
| `manager88_k1_dfs/DFS.lean.txt` | 15,467 | `282ec74ed9a1e1bd4efe424c9cfe66f3de107a788f4cf6265b87f5f1591c4e5e` |
| `manager88_k1_dfs/ImportedAudit.lean.txt` | 6,496 | `4f384513f51b70a666ffd835eaf2c01170275a8e356c90460b5325e7cece6975` |
| `manager88_k1_source_recovery/Horizon.lean.txt` | 7,255 | `2d1e6939a0db6dd975f671e35b12c90dfac78fa22916b377768d5efd0f777ce8` |
| Original `kinkdfs_mask.cpp` | 5,347 | `289455f35f689c4f4eb331f987ae4fba51816c973ca5cd63e67ca2d95122ef76` |

The C++ source was freshly fetched from `taco-jpg/p196-algorithm` at commit `5e2c65788a842d3848ce9f3319e04894f2a3d1cb`, path `calculation/decimal_frontier/lattice_formats/agent4_mask_soundness/kinkdfs_mask.cpp`. Returned Git blob `e84723cbd3d0d0c4321701227a2d623895af86e6` matches the declared target. The fetched UTF-8 bytes were independently hashed. The former local reference path was absent after workspace recovery; no substitute source was used.

## Literal control comparison

| C++ behavior | Inspected Lean model | Finding |
|---|---|---|
| `dfs(assigned)` increments a leaf only at `assigned == w`. | `dfsLeaves` contributes one exactly at remaining depth zero. The entry depth is `freeWidth-assigned`; retention carries `assigned+remaining=freeWidth`. | Matches legal calls with `assigned≤freeWidth`. Arbitrary invalid argument values are mathematical function values, not an asserted CLI simulation. |
| Every digit `0..2*b-2` is visited in increasing order. | `sumBelow (2*base-1)` visits indices below that bound in increasing recursive-sum order. | Exact range under the original base bounds. |
| Only a final free digit of odd parity is skipped when initial `n` is odd. | `choiceAllowed` tests `assigned+1=freeWidth` together with `isOdd initialLength`, then requires `digit%2=0`. | Equivalent on reachable calls. It correctly uses initial length, not a future horizon length. |
| Assign current digit, call `feasible(assigned+1)`, then recurse only on success. | `putDigit`, the child feasibility guard, then depth decrement. | Correct ordering; no leaf is assumed before the guard. |
| `main` tests `feasible(prefix.size())` before the first DFS call. | `searchLeaves` tests initial feasibility even when remaining depth is zero. | Full supplied prefixes retain the initial check; a full prefix does not bypass the centre parity rejection. |
| Each fresh `Search` starts `leaves=0`; terminal calls perform unsigned increments. | `searchLeaves64` sums one modular contribution per reached leaf from zero. | Correct unsigned-count interpretation, subject to the separately outstanding operational execution correspondence. |

`nodes` 和 `prunes` have no influence on branch decisions in the inspected C++; omitting their values from a leaf-count model does not change the logical search tree. Their storage/arithmetic behavior is not newly certified here.

## Mutable suffix issue

The C++ does not restore later `digits` entries after recursive children return. The functional model passes immutable rows, so suffix independence is necessary.

The inspected `feasible_eq_of_prefixEq` proof derives equality of the actual `initialRaw` masks from equality only below `assigned`. Frozen positions read the lattice; assigned free positions read the supplied digits; unassigned positions use `fullMask`. `initialMask` 和 `feasible` then inherit this equality. No assumption about stale suffix values enters that result.

`prefixEq_put` transports prefix equality through overwriting the next digit. `dfsLeaves_eq_of_prefixEq` uses the transported child-prefix relation for both the feasibility decision 和 recursive count. This is the appropriate functional suffix-independence statement.

The C++ source itself writes only `digits[assigned]` before recursive calls at `assigned+1`, so its executed descendants preserve positions below their entry depth. A fully formal imperative simulation would additionally encode that frame property 和 connect the running counter to this functional count. No such machine-state theorem is present in this packet; the packet already lists operational C++ execution as a remaining obligation. It should not be advertised as a completed C++ correctness proof.

## Noncircular existence argument

`dfsLeaves_lower_of_retained` follows the same concrete initial row `X`. Its selected next coefficient is `X(10+assigned)`, whose legal digit range comes from `PrefixFits.values`. `prefixFits_put` preserves the same row witness after extending the prefix. `fitting_choice_allowed` obtains the final parity condition from the same initial centre coefficient.

The intermediate retention premise concerns only feasibility of fitting prefixes. It does not assert a DFS leaf or accepted search result. The public `searchLeaves_lower_of_concrete` endpoint discharges that premise by reusing `feasible_of_concrete_continuation` with the original future `FrameLegal` 和 `ConcreteStep` hypotheses. Therefore no circular leaf-existence assumption was identified.

## Unsigned count 和 zero interpretation

The UInt64 model retains modular addition. Its intended equality is an `ofNat` image of the natural leaf count, followed by the precise `.toNat = naturalCount % UInt64.size` equation. It does not silently equate a wrapped UInt64 counter with an unbounded natural count.

`searchLeaves64_zero_iff_of_bound` requires the strict bound `naturalCount < UInt64.size`. The final zero-exclusion theorem retains this hypothesis. `searchLeaves_no_wrap_of_power_bound` supplies only a sufficient condition from `(2*base-1)^(freeWidth-assigned) < UInt64.size`. The upper-bound proof allows rejected branches, hence remains valid without assuming every completion survives.

These statements do not establish the no-wrap bound for every allowed width. A zero report alone still cannot exclude a positive count that is a multiple of `2^64`. Nothing in this review alleges that a historical run actually wrapped.

## Remaining acceptance boundaries

The DFS guards use Nat `feasible`; literal C++ uses UInt64 masks. The separate word40 equivalence must be applied to every tested legal prefix before the functional count can represent actual C++ decisions. Exact lattice/carry/growth instantiation, signed arithmetic/storage, actual completed execution, prefix/offset partition coverage 和 no-wrap evidence remain explicit obligations. The final theorem excludes only the represented continuation class; it makes no original196 membership or all-time avoidance claim.

The imported audit contains explicit expected-type examples for the sixteen selected source endpoints. No concrete mismatch in the inspected operational contracts was identified. Parent review owns the full proof-body/type-audit assessment. All new source endpoints remain UNCOMPILED.

No author-owned source was edited. No compiler, checker, native theorem process, workflow, Git ref or remote mutation was invoked. **Original decimal P196 remains UNDECIDED.**
