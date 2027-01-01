# Growing scalar precision: exact signed resource and maximal-carry obstruction

Status: partial paper result, not a decimal Lychrel witness. Independent continuation of the scalar-ray arithmetic lane. The original map is n -> n + reverse10(n), with width determined by the actual positive decimal integer. No Lean kernel verification is claimed for this checkpoint.

## 1. Exact physical cap update, including width debt

Write the decimal word as A r^m rev_k(B), with A a k-digit positive integer, B padded to k digits, k>=1, m>=2, 1<=r<=8. Let q=10^k, a=rev_k(A), b=rev_k(B), e=floor(2r/9), r'=2r-9e, C=A+B+e, and ell=floor((a+b)/q). Put g=[C>=q], delta=[ell!=e]. The exact integer identity is

    step(n) = C q 10^m + r' q (10^m-1)/9 + (a+b-eq).

Because 1<=r'<=8, the possible one-digit boundary correction cannot propagate through the scalar stock. In the following table, the right cap is specified in physical order (reverse it to obtain B').

    case        K       left cap       right cap                 middle width
    F,delta=0   k       C              a+b-eq                    m
    F,delta=1   k+1     10C+r'         (r'-e)q+a+b                m-2
    G           k+1     C              (r'-e)q+a+b                m-1

All caps are padded to K digits on the right-cap side. The left cap is genuinely K digits. This follows by splitting the exact integer identity at the two decimal boundaries; 0<=(r'-e)q+a+b<10q. In particular g is the true growth bit, not a prescribed clock. Let u=max(g,delta) and trim h common inner r' digits from the two K-digit caps (while keeping precision >=1). Then

    k'=k+u-h,
    L'=L+g,
    m'=m-g-2(1-g)delta+2h.

Thus at every time t the exact width debt is

    m_t = m_0 - G_t - 2 M_t + 2 H_t,

where G_t counts growth, M_t counts flat boundary mismatches, H_t sums actual common-scalar releases. A scalar construction keeping m_t>=2 must satisfy G_t+2M_t-2H_t<=m_0-2 at EVERY prefix. Conversely, provided the actual cap updates continue and this bound holds, the true center remains in the scalar interval. The asymmetry of the physical boundaries is accounted for; no padded center is being substituted. If growth is unbounded, a policy with only finitely many releases cannot suffice.

## 2. Quantitative low-flat resource and the signed two-clock balance

Let s(X) denote the decimal digit sum; S=s(A)+s(B), P=S-9k. For low r (e=0) and F, use carry bits t_0=0, t_k=0 in the ordinary k-digit addition A+B. Let H_c=sum(t_i,1<=i<k) and R=sum(t_i 10^(k-1-i),1<=i<k). Then

    9 H_c = S-s(C),
    H_c >= max(0,ceil(P/9)),
    R >= (10^H_c-1)/9,
    (a+b)-rev_k(C) = 99 R.

The last equation follows by multiplying each carry-column identity by its reversed place value and telescoping. In particular P>0 forces a low-F nonpalindrome, with unpadded defect at least 11(10^ceil(P/9)-1). More locally, if s_j is the folded digit sum at depth j (1=outermost), then R >= sum_{j=2..k, s_j>=10}10^(j-2). This bound can be saturated. For F high r, a central raw column 2r>=10 supplies an actual carry. For any flat step, a palindrome forces every carry bit to vanish: equality of mirrored output digits implies equality of the incoming bits and equality of the outgoing bits separately (the bits lie in {0,1}, so their difference cannot equal a nonzero multiple of 10). Starting with the zero exterior carries then forces all carries zero.

For G, the equal-width caps in the table have residues modulo 9 differing by 2e-r', which is nonzero for r=1..8. A palindrome would require identical reversed caps, hence equal residues. Thus any true G under the scalar-fit premise is safe; this is not an assertion that nonzero global n mod 9 implies safety.

Choose the r=3,6 cycle. Let D=s(n)-rL=S-2rk, T the number of true outgoing carries across all L input columns (including possible growth). Digit-sum accounting gives D'=2D+9(eL-T)-g r'. For a low then high pair of clocks, write T_l for low carry count, Z_h=L_h-T_h for high noncarry count, and g_l,g_h for the genuine growth bits. Then

    D_next = 4D - 18T_l + 9Z_h - 12g_l - 3g_h,
    P_next = 4P + 12k - 3k_next - 18T_l + 9Z_h - 12g_l - 3g_h.

This is the signed resource: high-phase NONcarries replenish it; low-phase carries consume it. A large unsigned lower bound on low carries is not by itself a lower bound on the next low resource. For example, an inductive certificate can maintain P>=1 at every low phase using the exact second inequality P_next>=1, and keep the cumulative width debt bounded at every ordinary clock. Together with an initially nonpalindromic finite positive seed, these inequalities suffice for all-time safety. No invariant domain satisfying them has yet been produced.

## 3. Uniform obstruction: maximum weighted carry and arbitrarily large surplus still terminate

For every k>=3 and m>=4 use the genuine decimal word

    n0 = 1 6^(k-1) 3^m 9^(k-1) 4.

Here A=1 6^(k-1), B=4 9^(k-1). The folded outer sum is 5 and every other cap pair is 15. Thus the first step is F, all k-1 internal carries in A+B are 1, R=(10^(k-1)-1)/9 (its exact maximum), and P=6k-10 grows without bound. Actual addition gives, in symmetric cap notation:

    n1: left=6^(k-1) 5 6, scalar=6, m1=m-2,
        reversed-right=55 6^(k-2) 7
    n2: left=122 3^(k-3) 24, scalar=3, m2=m-3,
        reversed-right=12 3^(k-3) 243.

To check the first line directly: C=6^(k-1)5 and a+b=1 6^(k-2)55, so the lower carry mismatches e=0; substitute in the F mismatch row. For the second line, both cap sums in n1 are >=10, the true middle raw sum is 12, and all physical columns carry. Consequently C'=A1+B1+1 is the stated (k+2)-digit left cap, and the G row gives the stated reversed-right. These decimal string additions are uniform in k: repeated internal digits produce the same single-column carry, so each repetition extends the displayed repeated run by exactly one.

All pair sums of n2 are <=7, including its genuine scalar core (sum 6). Therefore the third step is flat with every carry zero and is a palindrome. n0 is nonpalindromic from the outside digits 1 and 4. The first two outputs are nonpalindromic by the above carry and G arguments. The exact clock is F,G,F. The physical scalar width stays >=1 (and >=2 if m>=5). For the last low phase D2=-7, since D0=9k-10, T_l=2k-2, Z_h=0, g_l=0, g_h=1. Thus P2=-3k-13. The stock loss is only three digits, and m can be arbitrarily large independently of k. This excludes any proposed inductive resource that accepts this family merely because its initial low-F digit surplus is large, its weighted prefix carry is maximal, or its initial central reserve is arbitrarily large. It does NOT exclude phase-sensitive resources or other scalar constructions.

## 4. Alternate bulk choices / next obligation

For a homogeneous interior folded sum s in 10..18 surrounded by a sufficiently long stock, the local two-clock value is 4(s-9) modulo 18, using representative 18 for zero when both clocks carry. In particular s=15 becomes 6, explaining exact erasure of its original high stock; s=18 locally remains 18. A 9-digit stock is therefore a more useful possible positive resource than a 15-pair stock. Its finite interfaces and actual growth shifts must still be controlled; the local calculation alone is not an invariant. Structural tests with r=3 and r=4, p=5, one homogeneous outer stock and one scalar center gave no all-time width/resource certificate (see checker). These are finite diagnostics, not an exhaustive exclusion.

A constructive continuation must derive a coupled inequality providing both (i) enough signed high-phase noncarry charge at the next low events, or a localized carry witness that bypasses P, and (ii) enough actual releases to pay the exact width debt. A bounded-root inverse approach must independently establish a uniform root bound; arbitrarily increasing m in this obstruction or in any protected finite prefix is not enough.

Companion checker: scalar_precision_resource_check.py. It uses direct integer reverse-and-add and independently computed column carries, verifies the table, checks the two-step balance and the uniform family on regression inputs. It is not a Lean proof or an all-time witness.
