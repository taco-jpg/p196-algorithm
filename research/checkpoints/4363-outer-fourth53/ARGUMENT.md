# Coherent fourth-column continuation at53

Status: **finite arithmetic diagnostic completed; Lean arithmetic leaf uncompiled; actual-cap adapter in progress.**

This checkpoint extends the depth3 carry source82f900d3. It is separate from the accepted joint53..61 pair theorem and from494839's Terminal53/backward/OuterSecond51 work. No native query, propagation, new graph census, compiler, or constructor input change occurred.

## Original physical scope

Start with actual prefix [12,y,z,x] at t=53+80*k, k=0,1,2, and the accepted fourteen (y,z) pairs. Four original partialEdgeB transitions retain the same four-coefficient prefix through t,t+1,t+2,t+3. The moving edge at t+3 drops its first raw cell and leaves a three-coefficient target. Every physical high exit, consumed coefficient, target headDomain, accepted middle prefixes [7,6] and [14,12], and actual target second in {2,7,9} is retained.

The four binary free inputs in this necessary prefix diagnostic are the high carries AFTER coefficient index3. The depth3 high carries are computed through the same fourth coefficient at each time. No repeated-row equality across the three offsets, low-exit completion, scalar-boundary completion, full cap, or witness realization is asserted.

## Exact completed calculation

One execution tested4256 source/carry assignments at each independent start53,133,213. Each start accepted1920 complete carry histories. The same actual source, target prefixes and carries were retained; no history was collapsed before checking. Exact comparison of all three completed arrays passed.

The accepted source triples number149. The earlier threshold-nine restrictions would retain194 of the266 candidate source triples, so the coherent fourth extension removes45 more per offset. All fourteen initial (y,z) pairs still have local extensions. This is not an actual cap or an infeasibility result.

The full completed result was4479525 bytes with SHA256 f4196214ab11968b50af417c94800807f04f0e43574095f590c3c6f085697f96. Its repeated arrays are losslessly factored into result-factored.json plus accepted-traces.jsonl. The latter contains all1920 accepted shared traces; each offset_run in the former refers to exactly that array after an explicit equality assertion in the executed producer. No computation is needed to recover the original results array.

## Small mathematical target

For actual third coefficient z=6, the fourth coefficient x must lie in {12,13,14,16,17,18}. For z=16 it must lie in {11,12,13,16,17,18}.

Let beta=0 for the joint pair(10,6), beta=1 for(14,16), and let a,b,c be the actual depth4 high inlets at53,54,55. The depth3 history gives H53(3)=H55(3)=1. The SAME actual fourth coefficients therefore satisfy

    x54 = (x+beta)%10 + (x+a)%10
    x55 = (x54+1)%10 + 4 + (x54+b)/10
    (x+a)/10 = 1
    (x55+c)/10 = 1

with x<=18 and a,b,c<=1. Here the third coefficient at54 is14, its low outgoing carry is1, and its high incoming carry is (x54+b)/10. This is the missing coherence that the earlier threshold alone did not enforce. The formula never fixes H54(3) independently.

SixFourthArithmetic.lean.txt supplies two small closed finite checks and the general arithmetic consumer for these equations. The actual-cap adapter must still transport original edgeB to these equations; no theorem acceptance is claimed before the owner's sole gate. The full149-triple diagnostic is retained as preliminary data, not promoted to a larger finite theorem.

## Files and reproduction

inspect-coherent-fourth.js is the exact4519-byte function executed in V8. input.json pins the original source blobs and full exterior rows. result-factored.json and accepted-traces.jsonl preserve the full output without repeated identical arrays. The function inspectCoherentFourth(input) can be evaluated from its exact source in a JavaScript context; no external package is needed.

The accepted full-cap predicate remains unchanged. Any future encoding requires a separately accepted Lean consumer and a safe constructor epoch. No SAT benefit is measured here.
