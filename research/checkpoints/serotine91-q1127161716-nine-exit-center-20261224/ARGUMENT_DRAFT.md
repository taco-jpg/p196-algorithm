# Ordinary nine-tail center restriction — argument draft

Proposed generic endpoint: for SAME admissible q and G-NG-NG successors S,Z,W, previous coefficient9 and the accepted ordinary carry state (Q low1/back0, S low0/back1, Z low1/back0), uniformW<=9, exitq_i in{0,1,2,4}, and2*i+1<=L, proveq_i=0 or2*i+3<=L.

Reuse the accepted NineTailStep endpoint. Let beta andgamma be the actual next backward S andZ carries. The endpoint givesq_i2=>beta=gamma=0 andq_i4=>beta1,gamma0. Physical emission equations supply the low carries. No reflected bit is independently chosen.

If the margin fails, L=2*i+1 orL=2*i+2.

Odd center: parity excludesq_i1. Forq_i2, S_i12 gives next low S carry1; beta is that SAME carry, contradicting beta0. Forq_i4, S_i14 andbeta1 giveZ_i9. Incoming low Z carry1 gives next carry1; gamma is that SAME carry, contradicting gamma0.

Even center: q_i=q_(i+1), next low Q carry0, soScenter=2*q_i with low S carry1. Forq_i1, Scenter2 givesZcenter6 with low Z carry0, thenWcenter12, contradictingWsmall. Forq_i2, Scenter4 givesZcenter10 with low Z carry0, soits next carry1 contradictsgamma0. Forq_i4, Scenter8 with low carry1 gives next S carry0, contradictingbeta1.

Zero remains explicit. This does not prove actual196 exclusion or global realization. Lean construction andindependent review remain pending. Ordinary ports differ from the mirrored center theorem andR126/W20 concrete interfaces.
