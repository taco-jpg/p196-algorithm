# Original incoming10176, fourth coefficient8 or18: fifth restrictions

Status: source-only; no new native result is claimed.

The supplied single q-word is Admissible and is the original row before the actual growth/nongrowth/nongrowth/nongrowth future, with q0=10,q1=17,q2=6 and its actual successor s1=9. The accepted fourth consequence supplies L>=5 and s3=14 for q3=8, or s3=15 for q3=18. The accepted carry cuts give carry(q,3)=0. Original word symmetry excludes L=5 (q1=q3) and L=6 (q2=q3), hence L>=7 in either branch.

Put x=q4, d=carry(q,L-4), e=carry(q,L-5). These are the actual carries in q; they are not existential choices. The original high carry transition gives d=floor((x+e)/10), with x<19 and d,e in{0,1}. Delayed growth emission gives:

- q3=8: lowcarry4=0 and s4=x mod10+(8+d) mod10.
- q3=18: lowcarry4=1 and s4=(x+1) mod10+(18+d) mod10.

The original full-row two-nongrowth adjacency supplies Compatible(s3,s4). A transparent Lean decide certificate over exactly19*2*2 original scalar possibilities yields:

|q3|d|q4|s4|
|---|---|---|---|
|8|0|1,2,3,6,7,8|q4+8|
|8|1|10,11,12,15,16,17|q4 mod10+9|
|18|0|0,1,2,5,6,7|q4+9|
|18|1|9,10,11,14,15,16|q4|

Each theorem retains its actual high carry and successor coefficient, with L>=7. The canonical and original196 wrappers preserve the exact original1000 clock and palindrome at t+4; they do not introduce a future coefficient-set premise. The separate Q9/Q17 source/error scope remains18-owned. No backward7114/719 classification is reproved here. These necessary restrictions do not prove impossibility of a whole branch or settle P196.

Verification obligation: strict compile, official SAME-object kernel replay, all six full imported types and six axiom queries; two predicate expansions are included. No accepted theorem is claimed before those original receipts exist.

