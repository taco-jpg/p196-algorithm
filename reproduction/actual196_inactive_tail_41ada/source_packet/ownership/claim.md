## Source-only claim / 41ada — original-DFA inactive-tail canonicalization

Following the accepted reachable ordering in comment8023360382, this lane owns one new same-state-count normalization. For an original folded DFA with `ReachableNormal M K`, reset transitions from states `q >= K` on letters `0..18` to state0, 和 reset their final flags to false. The planned proof preserves every valid-letter run from the start, exact original `Admissible` / `foldPrefix` acceptance, `Closed`, `Safe`, actual196 seed acceptance, native anchors 和 the existing reachable/anchor ordering.

The total `DFA.step` accepts arbitrary Nat letters. This claim does not assert language equivalence on every raw `Word`; that stronger statement is not justified by valid-alphabet reachability. The cutoff remains unknown with `20 <= K <= N`, 和 the counted state set remains N. No invariant witness, new state bound or P196 verdict is claimed.

Dedup checked current main `7212e978a1cf1ba623020eb305c88e0a9ba5ab86`, all2110 current issue comments, the existing padding/relabeling/reachable-normal APIs, 和 both sibling owners. No equivalent reset theorem or competing owner was located. Padding adds new self-loop states; reachable normalization leaves the old tail unchanged. Existing accepted modules will be imported without rebuilding or replaying them.

Status: source preparation only; no Lean/proof/control/query execution. Frozen original36 construction 和 its separate terminal/candidate consumers remain unchanged. New work will be isolated under `inactive_tail_canonicalization/`.
