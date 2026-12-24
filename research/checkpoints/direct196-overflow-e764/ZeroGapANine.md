# Complete A nine-filled predecessor contract

Source:lean/P196/Direct196Overflow/ZeroGapANine.lean
Blob:b2b7846fb3ec92630466d52e6b4313e9445dc528
Status:source draft, compilation and independent review pending.
Endpoints:predecessor_contract; actual_nine_predecessor; first_hit_full_A_nine_predecessor.

The surviving first-hit complete-A case has the exact full coefficient word[14,14]++9^(m+1)++[14,14] at actual time t-2, with oddm. Its leading14 rules out an overflowing predecessor. Therefore the next actual predecessor has the same full widthm+5 and zero final carry.

The symbolic proof reuses the existing ZeroGapBSecond.State, low, high and six edges for an emitted nine. It changes only the terminal target[14,14], whose exact inverse suffixes are:
state00:[7,7]; state01:[17,6]; state11:[16,16]; state10:[6,17].
The initial target[14,14] forces source prefix[7,7] and state00.

Full reflection requires the final source coefficient to be7, which only the state00 suffix has. Thus the actual middle is a state00-to-state00 path of lengthm+1, and every actual middle reflection equation is retained. The graph's return blocks have descriptive form4,9^a,14,14,9^b,4. No separate block-decomposition or arbitrary-depth theorem is claimed.

The actual endpoint retains Canonical(orbit196(t-3)), widthm+5, actual carry0, and the complete word[7,7]++middle++[7,7]. It composes the existing FirstHit A reduction at t>=102; the no-earlier-palindrome premise remains explicit. No arbitrary accepted prefix is declared physically realized.

A single readback of the already extracted accepted4194-key FwdW3 table found that the forced first-three word[7,7,4] (wordCode9523) IS present. Hence this immediate existing forward guard does not eliminate the surviving family. This is saved-table membership evidence only, not a new closure. Source guard artifact:ff59fd1c50e53d77cbe684440e550304c09e95c6, sourcecommitdc6189d0309460e41e5e2418a4c90b54c75dfcc3.

No inverse graph, fixed-width root, source trajectory, forward closure, or numerical automaton layer was generated.
