# Generic nine-tail column step

The supplied row q has width L. Its first successor s has width M=L+1 because the supplied carry is one. The next two rows t 和 r use the same width M because the next two supplied carries are zero. No earlier prefix is reconstructed.

Write v=q(i), a=s(i), b=t(i), z=r(i), 和 let eta, beta, gamma be the actual reflected carries of q, s 和 t immediately beyond index i. Admissibility bounds each of these carries by one. Let c, d 和 e be their actual next low carries.

The supplied current carry state 和 q(i-1)=9 yield exactly:
- 0=(v+eta)/10, c=(v+1)/10, a+10c=v+10.
- 1=(a+beta)/10, d=a/10, b+10(d+1)=2a+beta.
- 0=(b+gamma)/10, e=(b+1)/10, z+10e=2b+1+gamma.

These are the existing reflected recurrence 和 growth/nongrowth column balances. Every variable above is an expression in the same supplied rows; none is a free carry witness.

The unchanged scalar argument first gives v≤9. For v=9 it forces eta=0, beta=1, gamma=0, a=b=z=9 和 c=1,d=0,e=1. For v≤8 it gives c=0,a=v+10,d=1 和 b=2v+beta. If b=9, then v=4,beta=1,gamma=0. Otherwise b≤8 和 the given z≤9 force b≤4, hence v≤2. In the v=2 case beta=gamma=0. This yields precisely the five values 和 all stated correlated next cuts.

The sole room assumptions are 1≤i<L. They imply i<M 和 justify all coefficient 和 carry-bound uses, including i+1 at the boundary. The q_i=9 conclusion supplies the next low/reflected carry state. A further application still requires its own room 和 next third-row smallness; this source does not assert an unrestricted induction.

The scalar lemma is copied from the reviewed Q16 pattern, with the root-confirmed R1 rename of its redundant bound ha to _ha. The three physical helpers are copied exactly. This package contains source 和 static structural checks only; no Lean process, native gate, inverse query or enumeration was run.
