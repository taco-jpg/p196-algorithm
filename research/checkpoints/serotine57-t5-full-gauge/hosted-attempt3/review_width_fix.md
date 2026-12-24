# Width reverse-order fix

Reviewed canonical `Width.lean` SHA256 `d4739df072d895918467caaa378aca630e6ece81165c0115f55eabc5fc968167`.

**Static PASS** for the reported reverse-simplification error. `congrArg List.reverse hrev` yields `(a :: tail).reverse.reverse = (b :: rest).reverse`. The ordered rewrite `rw [List.reverse_reverse, List.reverse_cons] at he` first removes the left double reverse, then expands the right reverse-cons. Its result is exactly the required equality `a :: tail = rest.reverse ++ [b]`; it avoids expanding the inner left reverse before cancelling the outer pair.

This local proof edit leaves the theorem statement, hypotheses, 和 all mathematical scope unchanged. Compilation 和 proof acceptance remain the hosted gate's responsibility. This reviewer performed source reads only; native proof executions: zero.
