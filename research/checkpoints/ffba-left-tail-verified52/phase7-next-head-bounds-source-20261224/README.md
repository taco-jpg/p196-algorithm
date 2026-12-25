# Same-Q phase7 conditional next-head bounds

For bounded original A, actual a=7 or16, 1<=d<=8, phase6Residual A a=U++[4], and U.head=d+7, the draft endpoint selects the SAME A=m::G with m=d or d+9, retains phase6Residual G m=U.tail++[4], and bounds U.tail.head by d+10. Both empty-tail cases are retained.

The physical producer keeps every earlier Q6/Q7/Q8 word and actual carry. Its d=4 and d=6 projections bound the third coefficient by14 and16 when the second is11 and13. These would remove B10 (11,17) and B12 (11,16)/(13,17), after composition and native verification. Existing accepted digit-preimage arithmetic and the already reviewed exact residual-cons identity are reused.

Status: source-only; independent review and native compile/replay/imported audits pending. Prospective34; frozen33 remains unchanged. P196 remains undecided.
