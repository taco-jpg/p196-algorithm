# SAME growing-column join
Status: SOURCE_ONLY_UNCOMPILED.

The unchanged original nine-input result retains the entire c356 parent.
The new result uses its SAME w/W, v/V, u/U, r/M and a/L. No predecessor is
introduced by this increment.

Write c_i=carry a i and beta_i=carry a(L-i), and b=carry q 5. The existing
parent supplies a0=10,a1=18,c1=c2=beta1=1; r2=9,r3=3; r4=3+b; the r5
bands7..9 when b0 and10..12 when b1. The new proof uses the actual growing
a-to-r equations, not independently selected reflected bits.

1. Column2 yields a2=0/c3=beta2=0 or a2=9/c3=beta2=beta3=1.
2. Column3 yields a3=3/c4=beta3=0 or a3=12/c4=beta3=1. The a2=9 arm
   requires the latter. In all cases a3+c4=3+10*beta3.
3. Actual column4 therefore reads b+10*c5=a4+beta4. Both true quotient
   recurrences give c5=beta4 and a4=b+9*c5. If b0 and c5=1, beta5=1.
4. Actual column5 reduces to r5+10*c6=a5+b+beta5. Its low and reflected
   quotients are c6=(a5+c5)/10 and beta5=(a5+beta6)/10.
5. For b1 and10<=r5<=12, c6=0 forces a5=9,c5=0,beta5=beta6 and
   r5=10+beta5. c6=1 forces a5=18,beta5=1 and r5=10.
   Thus r5<=11. The existing SAME-r equation u5+20=2*r5+beta_r6,
   beta_r6<=1, gives u5<=3. This removes the prior u5=4 boundary.
6. For b0, the two alternatives remain: a4=c5=beta4=0 and
   a5=r5,c6=beta5=0; or a5=r5+9,c6=beta5=1. No q4=8 exclusion follows.
7. Width room is derived before index5: L>=5 follows from the parent;
   L=5 contradicts true a1/a3 reflection. The resulting a5 is never10,
   so L=6 contradicts true a0/a5 reflection. The raw conclusion has L>=7.

The Actual attachment derives101<=t-9 from the original ht>=110. It copies
the existing exact actual_prefix_mem transport from b5e4. The accepted
A124 orbit100 seed, representation, width uniqueness, invariant, closed
and init APIs attach membership to the SAME canonical a/L at that age.
No alternate canonical a is chosen.

The original CodeCert theorem wordCode_eq identifies base19 foldl from1.
Exactly two queries of the unchanged original fset were inspected:
[10,18,0] ->10811 ->some0 and[10,18,9] ->10820 ->some0. Complete lookup
paths and the exact data/source identities are retained separately.
The source theorem original_ten_source_words checks those two memberships
by kernel reduction when eventually compiled; no such new compilation
has occurred. These memberships are compatibility only, not exclusions
or actual196 occurrence.

The new source, public6/49 audit and whole86/423 audit remain uncompiled.
The later Root OneTen admission fc5484e71e67c1d312b1d86298bae31444ee5f1a
is an existing-dependency qualification only. Parent source comments and
its original source-only packet are unchanged; canonical integration is
still pending in that Root record.

Remaining obligation: use the same retained downstream columns and whole
SourceGuard to distinguish u5=0,1,2,3 in the q4=17 arm. The q4=8 arm and
the other original q3 branches remain untouched. No prefix-only ancestor
search, new seed, finite sweep, host action or native gate is part of this
increment.
