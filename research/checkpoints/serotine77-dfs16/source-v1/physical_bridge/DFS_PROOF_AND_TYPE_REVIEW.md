# DFS proof 和 imported-type review

READ-ONLY SOURCE REVIEW. No compiler, checker, imported audit, workflow or source edit was performed. No new endpoint is accepted by this review.

## Bound inputs

| Input | Bytes | SHA-256 |
|---|---:|---|
| DFS.lean.txt | 15467 | 282ec74ed9a1e1bd4efe424c9cfe66f3de107a788f4cf6265b87f5f1591c4e5e |
| ImportedAudit.lean.txt | 6496 | 4f384513f51b70a666ffd835eaf2c01170275a8e356c90460b5325e7cece6975 |
| Horizon.lean.txt | 7255 | 2d1e6939a0db6dd975f671e35b12c90dfac78fa22916b377768d5efd0f777ce8 |
| kinkdfs_mask.cpp | 5347 | 289455f35f689c4f4eb331f987ae4fba51816c973ca5cd63e67ca2d95122ef76 |

The complete DFS source 和 all16 imported examples were read. The separate DFS_OPERATIONAL_SOURCE_REVIEW.md binds the freshly retrieved original C++ blob e84723cbd3d0d0c4321701227a2d623895af86e6 at commit5e2c65788a842d3848ce9f3319e04894f2a3d1cb.

## Conclusion

**No concrete specification defect or circular leaf-existence premise identified.**

The generic retained-prefix theorem assumes only feasibility of every prefix fitting the SAME concrete initial row. It assumes no accepted leaf, successful DFS path or positive count. The concrete theorem discharges retention with frozen Horizon.feasible_of_concrete_continuation for each fitting prefix. At each depth it chooses X(0)(10+assigned), derives its allowed coefficient range 和 centre parity, proves feasibility, then applies the induction hypothesis. assigned+remaining=freeWidth is retained, so the internal zero-fuel leaf corresponds to the actual assigned==w branch.

Prefix extensionality is sufficient to ignore stale unassigned suffix values in this functional model. initialRaw depends on the supplied digits only below assigned. prefixEq_put preserves the extended prefix, 和 dfsLeaves_eq_of_prefixEq inducts over the recursive count. An imperative C++ state/count simulation is still a separate obligation; no suffix-restoration assumption is made.

The initial search feasibility check remains present even for a supplied full prefix. The last-digit skip matches assigned==w-1 on reachable calls, using the original initial-length parity. PrefixFits supplies assigned<=freeWidth; the total Lean functions' behavior outside that parser contract is not asserted as a valid C++ invocation.

The count upper bound uses every legal coefficient branch before pruning. The UInt64 count retains modular addition; zero-based exclusion retains the strict natural count bound below UInt64.size. The sufficient power bound is not presumed for every width. No historical-overflow claim follows.

## UInt64 API check

The official Lean4.19 source was read at:
https://github.com/leanprover/lean4/blob/v4.19.0/src/Init/Data/UInt/Lemmas.lean
Git blob e4cac63281f67a2b8e4a1dd26611b688d5247464.

The actual UInt64.ofNat_add orientation expands ofNat(a+b) into ofNat(a)+ofNat(b), matching sumBelow64_refines. UInt64.toNat_ofNat' provides the modulo identity; UInt64.toNat_ofNat_of_lt' provides its bounded specialization. This confirms the inspected named APIs only, without native elaboration evidence.

## Imported types 和 remaining acceptance

The imported audit has exactly16 complete expected-type examples 和16 matching axiom queries. Manual comparison preserves each public theorem's full binders, including H>=1, initial/legal frames, SAME PrefixFits/ConcreteStep witnesses, strict no-wrap bound 和 model zero. The final statement excludes exactly the represented finite-H continuation class.

Actual strict compilation, SAME-object official replay 和 imported type/axiom execution remain pending. Completing the C++ theorem also requires word-feasibility equivalence for every tested prefix, imperative simulation, runtime completion, signed arithmetic/storage, partition coverage 和 concrete lattice realization. No author-owned source was changed or correction requested.
