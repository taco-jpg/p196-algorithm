# Exact physical-middle adapter — source-only checkpoint

The retained centre computation is insufficient at late first-hit clocks: the accepted time100 anchor forces the same R row to have at least47 digits, hence at least23 folded columns. Its earlier finite centre exclusions reach only R≤33. No all-width exclusion is claimed.

This checkpoint supplies the actual Lean source for the missing one-row semantic bridge. For any coefficient function q and cut k with width L=2*k+n, normalizeMiddle of the actual interval [k,L-k) returns the actual output digits on that interval and carry q (L-k). In the overflow branch, delayedMiddle appends precisely the saved high-side output digit. Pairing the resulting digit interval therefore gives exactly the interval of nextColumns at the same cut.

The three public declarations are normalize_actual_window, actual_middle_step, and actual_middle_step_at_width in namespace Direct196Overflow.AZeroActualMiddle. There is no width upper bound and no independently selected middle or carry. The complete draft is excluded from the verified source tree until its own required verification succeeds.

The model dependency is the source-only masked-centre model at705ef213e8c6645d23e3723979100aa68d706e7b. Its earlier table enumeration is not used by the new mathematical argument, although the current model import transitively contains that data. A later separation of definitions from finite data may reduce the closure if justified by an actual integration need.

Runtime status: NOT COMPILED, NOT REPLAYED, NOT AUDITED. No sorry, admit, custom axioms, extra transition search, or claimed new accepted result is included.

The simultaneous diagnostic review concerns only extracting the first actual AZeroSecondHold compiler failure from run51680240912. The original287-input intake and all12 negative/control fixtures passed before that failure. The proof source is not repaired from guesses.
