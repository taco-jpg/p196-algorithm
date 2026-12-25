# Middle finite simplification repair

This source-only candidate preserves the complete original mathematical statement and audit. The actual retry3 original failed at the expanded finite implication decision step; no theorem or object was accepted. Its complete binary diagnostics and original ZIP are preserved at b49af3430f3558ee9dc9b1a8f4a0613a4e485772.

The sole change replaces `all_goals decide` with `all_goals simp` after the original finite quantifier and conjunction splitting. All helper definitions in the leaf are already unfolded. Independent source review and actual compile/replay/full imported audit remain required. The complete 304-assignment arithmetic check has zero violations and is explicitly not Lean acceptance.
