# Exact second ninth-prefix control and coalescence

Status: independent arithmetic check passed; Lean source remains uncompiled.
The source and arithmetic receipts bind the exact saved diagnostic inputs,
first terminal index, every recovered path edge, both initial coefficient
words, both complete first-image coefficient words, and all eleven numeric
iterates. No new graph search or transition generation was performed.

The old control seed is3391995599996000070007, with prefix[10,3,9].
The new seed is9991995599996000070931, with prefix[10,12,18].
Their initial coefficient words agree at every index3 through18. Their
first iterates differ:10392695606995956061940 versus11382695606995956062930.
Nevertheless the ENTIRE23-column coefficient words at that same step agree.
Both second iterates equal15308761566956615691241. Determinism then gives
identical numerical futures for all k+2; the Lean draft proves that equality
by induction and reuses the old control's tail statements.

The new trace has widths[22,23,23,23,23,24,25,25,25,25,26] and carries
[1,0,0,0,1,1,0,0,0,1]. Every complete canonical join is retained. It first
reaches a palindrome at step10, passes all ten old W3 source guards, is
divisible by11 throughout, and has mod9 equal to orbit196(k+2). At step9
it reaches6600000000550660000000055, exactly the proposed value family at
m=8; step10 is12100000001211210000000121.

This pair prevents rejecting the second prefix solely from the shared
subsequent coefficient history or this exact-family value. It is a control
for different seeds, not actual196 membership. No universal branch-swap
lemma, additional necessary restriction for every middle, or P196 result
is claimed. Both imported pending modules must pass their own gate before
the new continuation can receive Lean acceptance.
