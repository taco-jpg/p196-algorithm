# Coupled fifth columns in the low16840 history

Status: SOURCE_ONLY_UNCOMPILED. The full parent ca0b162b49ed90dc40dde98c006e54837b0eca2b is a pending source dependency, not an accepted theorem. This source and its full theorem/predicate audit require all four native gates after the parent.

Retain the SAME actual rows U=[1,0,10,4,...] at t−4, V=[10,9,0,4,...] at t−5 and W=[9,9,10,3+9b,...] at t−6. The last nongrowing entrance link fixes U's reflected carry4=1, so the next reflected recurrence gives U4>=9.

Let f be V's reflected carry4, h W's reflected carry4, and g V's next reflected carry. The full actual maps yield U4=(V4 mod10)+4+f, V4=((W4+b) mod10)+((3+9b+h) mod10), and f=floor((V4+g)/10), with b,h,f,g binary. The second equality gives V4<=13. Values10..13 force f=1 and U4<=8; values below5 force f=0 and U4<=8. Hence5<=V4<=9.

The accepted growing_source_balance theorem applies with A=3, B=V4−3, p=b and z=h. The same W fourth and fifth reverse carries supply its remaining hypotheses. It gives W4=V4−3+9h and W's low carry5=h. Thus W4 lies in2..6 when h=0 and11..15 when h=1. BOTH b cases and both h cases remain.

At width7, W symmetry gives W4=W2=10, contradicting that exact relation. Therefore W has width>=8 and the original16840 row has width>=10. The principal result is the all-width fifth relation. The complete original history and both nested growing histories remain in LowBranchFifthsAt; no occurrence, physical orbit cycle or P196 counterexample is claimed.

The proof imports the accepted carry recurrence, bounded carry, growing emission and interior balance helpers. It does not repeat a classifier. The finite scalar diagnostic only checks the displayed equations and is not a native acceptance. Execution remains unavailable after the shared host went offline.
