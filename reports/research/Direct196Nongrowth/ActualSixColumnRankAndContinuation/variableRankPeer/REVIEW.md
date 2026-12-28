# Actual196VariableWidthRank — independent source/API review

Verdict: PASS 277 checks / 12 findings. Selected source 9699be0fc2061bd78f8d418dd65a4ccd070cac6c; audit 0e18299384494cb162c0db7148340bbdf486dabf. Both are unchanged.

One new independent comparison checked 16 source calls / 69 operands, 15 audit operands, 22 imported type contracts, seven new affine/index certificates. No rank induction, orbit-50 evaluation, inverse enumeration, ancestor comparison, or native compilation was executed.

## Mathematical scope

`checked_prefix_rows_closed` has three explicit inputs. Membership in `longPred k w` reduces to membership in the complete prefix predecessor list in its true length branch; the false branch is empty. The existing checkedRows_closed result supplies the exact smaller-rank witness requested by RowsClosed. This proof does not need a new row-length assumption.

`numeric196_time_le_rank` has twelve explicit inputs. It retains 1 ≤ k, k ≤ 24, 50 ≤ t, the user's exact Canonical (orbit 196 t) d L, complete checked rows, the exact rank of that canonical column prefix. Its conclusion is t - 50 ≤ r.

Time transport uses 50 + (t - 50) = t, orbit_add, the imported orbit196_50 equality. canonical50 at width24 supplies the unchanged iterPairs representation. canonical_unique compares the SAME current orbit value, yielding width equality plus in-range digit equality. The two reflected column indices are checked in range; total digit-function equality is never assumed. The current prefix room follows from k ≤ 24 ≤ iterated width. Bounded projectK congruence plus both projectK_long rewrites transfer the exact rank. The final rank_long call uses only its existing long-row domain.

## Exact provider qualification

Long196 source e565d0acd510736b09c055917496bc6ab67f5be4 and its required current API/import paths were whole-read. Forward, PrefixL/LeadOne/PrefixR/PrefixK, ActualPrefix, FastRowsBase/LongRowsBase, PrefixCertificate, PrefixInverse, PalindromeBridge, Foundation bodies are included in the independent input. Only the required signatures/import connections were reviewed; existing proofs were reused.

Current Long196 object compatibility remains unbound. The disclosed bounded filename search finding is not a global absence claim. This receipt does not assert Lean compilation, replay, audit execution, object admission, or a new native budget.

## Reproduction

Concatenate the fifteen independent input parts without separators, parse JSON, execute the saved review checker as a function whose argument is INPUT. The manifest identifies the computed whole input digest; that whole blob was not separately created. The saved selected report was produced once. Every review member is a genuine complete object with exact whole readback.

Author173/14 is bound separately through its immutable complete capsule and binding; it was not replayed. Preparation history records the byte-helper input-type mistake, bounded declaration-reader limitations, the predispatch interruption, and their resolution before the selected comparison. There was no failed substantive comparison or candidate source/audit correction.
