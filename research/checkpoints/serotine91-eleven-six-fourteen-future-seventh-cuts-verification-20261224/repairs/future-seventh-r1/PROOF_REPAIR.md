# FutureSeventh R1 proof repair

The original run51831012506 remains failed (native1, accepted0). The five recorded omega diagnostics are the only repair targets.

At line82, u6<=3, carry(u,6)=1 and carry(u,L-7)<=1 imply both arguments of the two remainders in uEmit are below10. Reducing those exact remainders yields T6=2*u6+1+carry(u,L-7)<=8. This is the existing intended local bound, with no new premise.

In the Q5=16 and Q5=17 branches, explicitly changing the branch hypothesis to the local Q alias makes the unchanged equation Q5=14+2*TB6+RB6 available to omega. With TB6,RB6<=1, the two cases force (TB6,RB6)=(1,0) and (1,1). The existing generic endpoint gives RB6=RB7. Explicitly changing the last field to the local R alias makes that equality apply to the precise goal.

All five edits reverse exactly to the actual failed source. Full2 public declarations, the audit and imports are byte-exact. This is a static repair package awaiting independent review and a new original verification attempt; no compilation has been performed by its author.
