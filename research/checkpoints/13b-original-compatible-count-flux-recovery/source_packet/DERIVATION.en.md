> **English reading copy.** The [preserved original document](https://github.com/taco-jpg/p196-algorithm/blob/2e2c3125be9db7d813c7f10d55c2db8d5907b38f/research/checkpoints/13b-original-compatible-count-flux-recovery/source_packet/DERIVATION.md) remains byte-for-byte unchanged for its recorded source and verification bindings. This copy restores English prose only; its mathematical statements and historical verification claims are unchanged.

# Original compatible count flux

Status: uncompiled source only.

Let M(t) be the sum of the actual original row at t modulo228. Let C(t) be the sum of outgoing carries in both actual normalizations. The existing exact physical law is M(t+1)+9C(t)=2M(t)+K(t), with phase offset K of period76.

For Delta(t)=M(t+76)-M(t) and D(t)=C(t+76)-C(t), subtraction gives Delta(t+1)+9D(t)=2Delta(t). The accepted actual three-lap mass relations give Delta(0) modulo9 in {3,6} whenever the full-root mass is nonzero modulo3. This propagates to every phase by the exact gap law.

Equal adjacent-lap counts over n edges double their nonzero mass gap n times. Its absolute value is at least3*2^n. A physical width-w row has mass between0 and 18w, yielding2^n<=6w.

If all THREE phase-matched counts agree, this argument applies to all three pairs, including the true wrap from the third lap to the first. Their masses are pairwise separated by at least3*2^n. Their range is therefore at least6*2^n. The same18w range yields2^n<=3w. The Lean proof uses the three pairwise inequalities directly; no lap ordering is assumed.

For compatible caps the joined row is P++[9,9,9,9]++R. The actual forward free-LEFT exit is c; the actual reverse free-RIGHT exit is1-c. Each nine preserves its inlet. The collar adds4c+4(1-c)=4 to the SUM of both carry totals and 36 to row mass. These exact fixed contributions cancel between laps. The mass interval becomes[36,36+18W], where W is the sum of both free widths. The budgets become6W and 3W.

The exact196-entry corollaries reuse existing OrbitSeparation to obtain nonzero FULL joined-root mass modulo3. They do not construct entry or substitute a residue match for exact equality. Terminal-carry periodicity is not an aggregate-count equality premise.

Existing generic carry-total decoding, moving-corridor accounting and the accepted ThreeLap full-history theorem remain prior work. This packet specializes actual original accounting, uses the three-lap residue spacing, and removes the neutral collar from the width budget. An actual original/compatible witness or a global impossibility proof remains unresolved.
