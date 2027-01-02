# Exponentially large actual growth fibers and a counting bottleneck

This checkpoint proves an explicit family for **every** integer (k\ge0). It concerns true ordinary decimal reverse-add, not a simulated alternate map. The family is terminating, so this is a scoped counting obstruction, **not** a Lychrel witness or impossibility theorem for all weighted counting arguments.

Let the folded raw row have ordinary pair sums
[
[13,5,4,5,4]\;W_1\cdots W_k
]
and true center raw value 16 (center digit 8). Each (W_j) is chosen independently from
[
[14,4,5,4],\quad [14,4,14,4],\quad
[14,13,5,4],\quad[14,13,14,4].
]
The original five-column growth prefix enters the full carry/delay state ((g,l,h,d)=(1,0,1,5)). Each four-column block returns there with output (9,9,9,9); the true odd center emits a last pair 11, not an assumed infinite tail. All (4^k) distinct folded source words therefore have exact G image with folded pair sums
[
[4]9^{4+4k}[11],\quad \text{even width }12+8k.
]
The next true F gives ([9]^{5+4k}[3]). This row necessarily reaches a palindrome at the next F (all ordinary pair sums are at most 9). The original source and both intermediate numeric rows are nonpalindromic by an odd ordinary pair sum. All source widths are (11+8k).

Since folded words with equal true-width pair sums and center have the same next **numeric** value, every chosen source has the same actual age-two value and first hits a palindrome at age three. The Lean theorem `arbitrary_terminating_fiber` explicitly constructs an injective function from `Fin (4^k)` to positive natural-number sources and proves the common second literal value and first-hit property. `widths` proves the exact true widths for all realizations. The carrier-to-numeric bridge uses the existing original `NeutralSwitchNumeric` and `FoldedAliasHitTime` modules; the carry walk itself is finite, with induction on an arbitrary finite list of tile choices.

## Counting implication

There are exactly (18\cdot 10\cdot19^{4+4k}) realizable folded raw words of odd width (11+8k): leading pair sum 1 through 18, (4+4k) unrestricted ordinary pair sums, and a ten-choice center. The following even width has (18\cdot19^{5+4k}) folded words. Under uniform source folded-word mass, pushforward onto this one specific safe folded target by a *genuine width-growth step* has density at least
[
\frac{4^k}{180\cdot19^{4+4k}}\Big/\frac1{18\cdot19^{5+4k}}
=\frac{19}{10}\,4^k
]
relative to the uniform target folded-word measure. Thus no width-independent pointwise domination constant can hold for those two uniform measures, even if the family is restricted to currently nonpalindromic sources and immediate nonpalindromic outputs. This does **not** rule out nonuniform distribution-dependent measure estimates, estimates on aggregate hitting mass, or a genuine infinite safe trajectory. The explicit target is in the terminating basin.

## Verification

Exact source blob `2c62585a2ad7501d626ebda163cca8023a6e3533`: strict Lean 4.19.0 and an independent official kernel replay passed all nine printed endpoints. `stepG` is axiom-free, and all other endpoints use only standard Lean axioms. No `sorry`, `admit`, or `native_decide`. Build with the original repository Lean path and the published `NeutralSwitchNumeric` / `FoldedAliasHitTime` checkpoint dependencies.
