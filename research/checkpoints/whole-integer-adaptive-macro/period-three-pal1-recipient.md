# Period-three Pal1 recipient of B+A

Use the existing adaptive macro source with true even width 6t+14, t≥3, and ordinary folded raw
[1,4,7] (5,10,12)^t [3,9,11,1].
The existing B+A clock is FFFGGFFFG. Its literal output has width 6t+17, center 0, and ordinary raw
[1,4,5,6,6,8,7,8,7] (2,9,7)^(t−3) [5,14,16,9,4,6,12,8].

New static recipient: X=132426170 (270)^(t−3) 59722480 and P=X reverse(X) literal palindrome. The actual number 10P has that SAME true folded word. The adjacent digit sums of the prefix are [1,4,5,6,6,8,7,8,7], each repeated block contributes [2,9,7], and the suffix contributes [5,14,16,9,4,6,12,8]. The X center-end 0 gives true doubled center 0. Both aliases are nonpal (head raw1), and their exact common next is 11P, nonpal since a raw14/16 forces actual carry and head1 excludes the growth-palindrome condition.

PeriodThreePal1Recipient proves this for all k=t−3≥0 in original Lean 4.19, conditional ONLY on the displayed B+A endpoint's true width and raw profile. It does not promote the upstream numerical macro into a universal Lean theorem. Root independently verified exact source e5a3967252fffd99659a255a8845b1125645961e with strict Lean/official lean4checker (five endpoints, only standard axioms).
The companion exact integer checker reruns the existing nine-clock macro, no new trajectory horizon except the shared next, for t=3,4,5,6,8,9,14,20,31,50,100,200 (PASS12, widths35–1217), verifying source and endpoint widths, actual F/G, samefold, exact common next and nonpal safety. Root independently replayed checker e7e2c5749a4c6ecf8cb3193c1d020427fcb71949.

This is one actual source-linked finite component recipient. The raw p3 body has lost copies; no nondepleting parameter return, infinite component, or Lychrel proof is claimed.
