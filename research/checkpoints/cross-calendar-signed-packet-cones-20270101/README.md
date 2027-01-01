# Cross-calendar signed-packet width potential and boundary charge — 2027-01-01

Status: exact paper arithmetic and integer regression, **not Lean-checked and not Lychrel existence**. Distinct from fixed K-type products or extending finite safe horizons.

## Physical bridge

For canonical positive decimal digits d_i indexed from units, true width w, q_i=d_i+d_(w-1-i), c_0=0, c_(i+1)=floor((q_i+c_i)/10), z_i=q_i+c_i-10c_(i+1). Append a leading 1 iff g=c_w=1; true next width w+g. The odd middle q is twice the actual center digit.

Guard10 (q_0=10) necessarily grows. Two guard10 numerals with the same next integer have the same source width and folded word: the symmetric coefficient difference H has |H_i|<=18 and H(10)=0. If j is its first nonzero coefficient, |H_j|>=10 by divisibility by 10. Symmetry makes k=w-1-j its last nonzero coefficient with that magnitude. All lower terms total <2*10^k, a contradiction. Equal folded words suffice for equal next integers. This is a rendezvous in the actual canonical operation, not a padded integer identity.

Compare two variants within each branch, sharing true width and actual calendar within the branch; branches may have different calendars and guards. At rendezvous, corresponding endpoints have equal folded words (e.g. guard10 same-next). Let H=q^+-q^-, C=c^+-c^-, zero extend only for algebra. C_0=C_w=0. Put E_i=C_i-10C_(i+1), K_i=E_i+E_(w+g-1-i). Subtracting the literal digit equations gives exactly

    H'_i=H_i+H_(i-g)+K_i.

The appended leading digits cancel when G. No free carry tape or fictitious middle.

## Local backward cones

For f flat and g growth clocks, the polynomial recurrence is

    H_T=2^f(1+x)^g H_0 + sum_t 2^f_>t(1+x)^g_>t K_t.

Fix j with initial H_j=a!=0,H_(j+1)=b; require H_i=0 for j-g<=i<j and K_(t,i)=0 on j-g_>t<=i<=j+1. No condition outside the cone. Then final coefficients at j,j+1 are exactly

    (2^f a, 2^f(b+g a)).

With the same initial pair and equal final coefficients, cancellation forces identical total F/G counts. Different total counts therefore require a differential carry forcing event in at least one cone. Different orderings of the same counts are not excluded. For selected packets separated by more than max(g_A,g_B)+1, their cones are disjoint, so every preserved packet needs its own such event. Outer-only changes are insufficient unless they reach the packet.

## Global width potential under nonuniform role changes

Allow initial pairs (a,b) and (A,B) to differ, both first coefficients nonzero. Let initial true widths w,v and common endpoint width W=w+g_A=v+g_B. With the two quiet cones and equal final pair, division of the second pair equation by the first gives

    B/A-b/a=g_A-g_B=v-w,
    (b-w*a)*A=(B-v*A)*a.

Thus Phi=w-b/a is invariant through arbitrary chains of such coalescences, tracking a selected signed packet relative to the aligned index, even with different packet types and nonuniform calendars. Every physical difference is in [-18,18], hence |b/a|<=18. **Any two endpoints in an arbitrarily long quiet chain differ in true width by at most 36.** This is a global migration budget, not a finite time bound. Unbounded width migration requires genuinely carry-active cones, loss of the selected packet, or rebasing outside the initial margin hypotheses.

Signs of a,A agree; v2(|A|)-v2(|a|)=f_A-f_B. The cumulative signed F-count discrepancy is at most 4 in absolute value since 1<=|a|<=18. A closed cycle of packet roles has zero net signed G/F discrepancies.

For active cones write (P,R)=(2^f a+alpha,2^f(b+g a)+beta), with alpha,beta the exact two convolution-sum coefficients. If P!=0, the corrected-slope increment is exactly

    [R/P-(w+g)]-[b/a-w] = (a*beta-(b+g*a)*alpha)/(a*P).

Common endpoint corrected slope forces the difference of the starting slopes to equal the difference of these two impulses. For macro calendars with at most M G clocks per branch, |v-w|<=M per edge. Each carry-active/rebased edge with nonzero selected coefficients changes Phi by at most M+36; quiet edges do not change it. Net width displacement D therefore requires at least ceil(max(0,(D-36)/(M+36))) active/rebased edges. No claim that the required actual edges exist.

## Charge law, even with arbitrary internal forcing

For next true width w'=w+g set J(i)=C_i-C_(w'-i). Then

    K_i=J(i)-J(i+1)-9*(C_(i+1)+C_(w'-i)).

Track an interval [l,r) to [l,r+g). With Q=sum H_i on the source interval, exact telescoping gives

    Q'=2Q + g*(H_(l-1)+H_r)+J(l)-J(r+g)
       -9*sum_(i=l)^(r+g-1)(C_(i+1)+C_(w'-i)).

Boundary leakage zero mod9 implies Q_T=2^T Q_0 mod9, regardless of internal carry activity. Matching isolated packets of equal initial charge Q across an elapsed-clock difference D requires (2^T_A-2^T_B)Q=0 mod9: D odd forces 9|Q; even D not divisible by six forces 3|Q; 6|D imposes no additional condition. In particular separated +1/-1 packets cannot retain their individual roles across a five-versus-four-clock rendezvous with isolated cuts, despite zero total charge. Nonzero boundary flux or role change is needed.

For different packet roles the necessary compatibility is Q_B(pi(i))=2^(T_A-T_B)Q_A(i) mod9 (negative exponents via inverse). A unit-charge role permutation for delay one must contain the full six-cycle 1,2,4,8,7,5; charge 3/6 can form a two-cycle. These are permissible arithmetic patterns, NOT constructed physical renewals.

## Verification and remaining gap

Local exact-integer checks PASS: 8079 physical paired clocks, 6437 G and 1642 F, 4098 even and 3981 odd source widths, 4000 guard10 pairs, 24237 exact packet charge checks. Separate arithmetic diagnostics: 3000 arbitrary forcing-cone controls, 1332 count-unique signed initial pairs, 5328 clock-residue controls, 697 variable-role common-endpoint controls. These are regression checks, not an exhaustive orbit search or a proof of existence.

Consulted prior work: lean/P196/Foundations/LychrelDigitSums.lean (physical semantics and same-calendar rigidity); research/checkpoints/strict-gf-autonomous-reduced-ray/TwoGrowthComplementRay.lean; research/checkpoints/mixed-clock-ordered-carry-debt-2027-01-01.md; research/checkpoints/phase-adaptive-overlap/carry-defect-memory.md; research/checkpoints/packet-boundary-flux-20270101/README.md; research/checkpoints/chiral-two-front-charge/README.md. Issue #962 direct lookup returned 404; its macro was supplied in the task. The standard physical recurrence and modular tools are not claimed as new.

Standalone Lean 4.19 arithmetic proof candidates were saved in the originating chat artifact, with Std only, no admitted proof commands, and axiom-print requests. **They have not been compiled**: no Lean executable, and installation blocked by network access. No checked certificate or actual axiom audit. The physical bridge and all-time invariant are not yet formalized.

Unresolved: construct a nonempty physically realized renewing class with carry-active packet cones, appropriate boundary flux or role cycling, real guard rendezvous, true center/width, and nonpalindromicity at every original clock. Guard10 ensures only its next numeral is nonpalindromic (leading 1, units 0), not every intermediate state. No finite example has been promoted to a Lychrel witness. No scheduled task, task-slot modification, or paid execution was used.
