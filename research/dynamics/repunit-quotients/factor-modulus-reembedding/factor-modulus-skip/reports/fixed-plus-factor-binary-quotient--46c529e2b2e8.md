# Fixed plus-factor binary quotient: all-time no-go and first-overlap rank-up obstruction

Original decimal reverse-add throughout. Let B be a positive decimal integer with only digits0,1 and true length L; let k=10^r+1. The actual source n=9kB. Multiplication of 9B by k uses raw digit column sums9(b_i+b_(i−r)); outgoing carries c_i in{0,1}, c_(-1)=0. First r outgoing carries are0. Highest raw column at index L+r−1 equals9. Let e be final multiplication overflow (0/1), actual n width H=L+r+e. As polynomial N=(1+z^r)(9B(z))+(z−10)C(z), true reversal at width H yields
f(n)=9k(B+10^e rev_L B)−99 RC,
where RC is numeric padded reversal of C at width H−1 (no final zero carry included). This follows rev_H((z−10)C)=(1−10z) rev_(H−1)C; at z=10 gives −99 RC. The polynomial for kB convolution reverses with factor z^e. If f(n)=9kB′ same fixed k and B′ positive binary decimal, then X=11RC/k is a nonnegative integer directly from same-class equality, and B′=B+10^e rev_L B−X. No assumption that k divides RC is needed (odd r can share factor11).

No product overflow e=0: highest c_(L+r−1)=0 forces prior c_(L+r−2)=0, because highest raw sum9 retains incoming carry. Thus RC units0, X units0 (k≡1 mod10), and B′ units=b0+1 ≤1 ⇒ b0=0,b′0=1.

Product overflow e=1: highest c_(L+r−1)=1 forces prior c_(L+r−2)=1, so RC mod100=11. For r≥2, k≡1 mod100, hence X mod100=121 mod100=21. Then B′=B+10rev B−X; units+ tens together give B′ mod100=10b1+b0+10−21 mod100=10b1+b0−11 mod100. Binary result forces b0=b1=1 and b′0=b′1=0. The first r original carry bits zero imply RC<10^L/9 (its highest r padded digits zero), so X<11·10^L/(9k)≤(11/909)10^L<.013·10^L. Since b0=1, 10rev B≥10^L, B≥10^(L−1), hence B′>10^L. Also B+10rev B< (11/9)10^L<10^(L+1). Thus B′ has true length L+1 and leading1 at index L. In X=B+10rev B−B′, top coefficient cancels; next coefficient at L−1 is b_top+b1−b′_(L−1)=2−b′≥1, lower coefficients≥−1. Therefore X≥10^(L−1)−(10^(L−1)−1)/9>(8/9)10^(L−1), contradicting upper X<.013·10^L. This uses L≥2 automatically from b1=1. For L=1 overflow impossible as first r carries0 and no overlap.

So any same fixed-r (r≥2) binary-class next step must have e=0 and send trailing0 to trailing1. No successor can have another same-class step (normal requires trailing0, overflow impossible). No infinite such class, regardless RC/k decimal digits or sign pattern. Scope literal equality with fixed r; doesn't rule out coalescent representatives or variable ranks.

## One natural rank-up seam

Let L≥2 and r=L−1; ask whether one literal original step gives f(n)=9(10^L+1)B′ for any positive binary B′. Set X0=10^(L−1), k=X0+1, k′=10X0+1; gcd(k,k′)=1 (common divisor divides9 and k≡2 mod9).
If b0=0, no multiplication carry; product no overflow; f(n)/9=k S, S=B+rev_L B<(2/9)10^L<k′. Thus impossible.
If b0=1 and low-end run of ones has length s<L, only initial overlapping multiplication column (index L−1) starts carry; it persists exactly through s high copies of trailing-one digits, then resets forever. Product no overflow. RC=(X0−Z)/9 with Z=10^(L−s−1). Exact f(n)/9=k S−11(X0−Z)/9. Mod k′, multiply90 to eliminate fractions and use10X0≡−1; equivalently
81S+110Z+11=j k′ for some integer j. Since S≤2(10^L−1)/9 and Z≤X0/10, j≤19. Mod9 gives j≡2, so j=2 or11. Yet b0=b_top=1 implies S≥2X0, incompatible with 81S= j(10X0+1)−110Z−11≤11(10X0+1)−11<110X0<162X0.
If s=L, B is repunit (10^L−1)/9. Product overflow and RC=B, so f(n)/9=11kB−11B=11X0 B. k′ coprime X0 and B (divides of B are divisors of10^L−1, k′ odd), hence k′ would divide11, impossible L≥2.

Thus immediate literal rank r=L−1→r′=L is excluded for arbitrary positive binary B′ (indeed divisibility alone). No delayed or deeper overlap rank claims.

Finite literal sanity replay (not proof) all B at lengths1..10, r2..min(L+1,6): 5089 cases, 456 same-class one-step, zero same-class two-step, zero overflow same-step; first-overlap rank+1 all binary cases zero. Analytic proofs above all widths/ranks in scope.