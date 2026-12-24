# Verified SixteenTail exclusion

## Statement

For \(k>0\), assume the original \(\operatorname{ReturningRightCaps}(304k,R)\). Writing \(W_t=\operatorname{word}(t)\mathbin{+\!\!+}R_t\), no list \(P\) satisfies
\[
W_0=P\mathbin{+\!\!+}[16,9,0,1,1,4].
\]
The free-cap corollary retains the eight-cell bulk inside \(P\). Cap width is unrestricted. The [accepted Lean source](https://github.com/taco-jpg/p196-algorithm/blob/c975307f3c07d7dc1fee68bfebec8a8a13ccb1a3/research/checkpoints/2fda-native-symbolic/accepted/P196/NeutralNineCap/EightBulkSixteenTail.lean) is authoritative.

## Actual-row contradiction

The bulk has length8, so the prefix before the six-cell tail contains at least two cells. The existing SixteenPredecessors theorem extracts those actual predecessor cells 和 yields
\[
W_5=P_5\mathbin{+\!\!+}[9,9,16,11,6],
\qquad \operatorname{exitCarry}(P_5,\operatorname{lowIn}_5)=0.
\]
Every prefix below is produced by splitting the corresponding physical window.

| Phase | Forced suffix | Constraint |
|---|---|---|
| 5 | \([9,9,16,11,6]\) | Prefix exit0 |
| 6 | \([9,9,13,3,13]\) | Actual prefix exit \(c_6\in\{0,1\}\) |
| 7 | \([(9+c_6)\bmod10,3+c_6,7,7]\) | \(c_6=1\) contradicts the existing small-predecessor theorem |
| 7, surviving case | \([9,3,7,7]\) | \(c_6=0\), actual prefix exit \(c_7\in\{0,1\}\) |
| 8, after the physical crop | \([18,6,14,14,10]\) or \([9,7,14,14,10]\) | The alternatives correspond to \(c_7=0\) or \(c_7=1\) |
| 9 | \([B,x,10,6]\) | \((B,x)=(15,11)\) or \((16+c_8,12)\), \(c_8\in\{0,1\}\) |

Hence \(B\ge15\). The existing correlated phase8 predecessor law, applied to the same actual edges through phase15, requires the phase9 prefix before \([x,10,6]\) to have exit0. Its row description 和 the calculated row description are
\[
W_9=Q_9\mathbin{+\!\!+}[x,10,6]
   =P_9\mathbin{+\!\!+}[B,x,10,6].
\]
Cancellation gives \(Q_9=P_9\mathbin{+\!\!+}[B]\). Therefore
\[
0=\operatorname{exitCarry}(Q_9,\operatorname{lowIn}_9)
=\left\lfloor\frac{B+\operatorname{exitCarry}(P_9,\operatorname{lowIn}_9)}{10}\right\rfloor
\ge1,
\]
a contradiction. The equality of the actual prefixes is essential: the carry constraints apply to that same prefix.

## Verification 和 limits

Hosted14 compiled the source with warnings treated as errors, officially replayed the identical object, 和 audited all three imported endpoints. The [primary](https://github.com/taco-jpg/p196-algorithm/blob/c975307f3c07d7dc1fee68bfebec8a8a13ccb1a3/research/checkpoints/2fda-native-symbolic/hosted14/PRIMARY_TERMINAL_BINDING.json) 和 [secondary](https://github.com/taco-jpg/p196-algorithm/blob/c975307f3c07d7dc1fee68bfebec8a8a13ccb1a3/research/checkpoints/2fda-native-symbolic/hosted14/SECONDARY_TERMINAL_BINDING.json) independently bind those receipts 和 bytes.

Source SHA256: `d42a9f13fafc5983e67f081e778c3f5cd289404d706f1d566a2197476c6a0b1b`.
Object SHA256: `77f097ee59956ffffe8774562d8e3e22b61a4734fc7a6ba56974a0cb66307fab`.

All three endpoint axiom lists contain only `propext`, `Classical.choice`, 和 `Quot.sound`. This excludes the stated tail family in the original eight-cell cap model. The decimal196 entry theorem 和 universal cap exclusion remain open; P196 remains unresolved.
