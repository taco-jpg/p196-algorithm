# The decimal 99-quotient palette 0..4 cannot hold forever

For positive n write f(n)=n+rev(n) with actual unpadded decimal reversal. Define C_k as n=99B with B positive and every decimal digit of B in [0,k]. No actual orbit remains in C_4 forever (whether or not it visits palindromes).

## One C4 step collapses the quotient alphabet to 0..2

Write d=width(B), B=sum b_i 10^i, b_i zero outside [0,d-1]. Put L=d+2. The signed coefficients alpha_i=b_(i-2)-b_i give N=99B. Normalize by actual borrow bits w_0=w_L=0, w_(i+1)=[alpha_i<w_i], n_i=alpha_i+10w_(i+1)-w_i. These digits belong to 0..9; they give N with width d+1 or d+2, since B lies in [10^(d-1),4(10^d-1)/9], and N lies in [99*10^(d-1),44*10^d). Let W=sum_{i=1}^{d+1}w_i 10^(d+1-i), and R_d(B) be padded reversal. The L-padded reversal of the alpha polynomial is -99R_d(B). The borrow correction contributes exactly 99W to this padded reversal: this follows by subtracting the reflected sums of 10w_(i+1) and w_i; endpoints w_0=w_L=0. Therefore the true next quotient is B'=B+W-R_d(B) if N has width L, and B'=B+(W-R_d(B))/10 if N has width L-1.

If N is short (width L-1) then the leading original b_(d-1)=1, otherwise N >=198*10^(d-1)>10^(d+1). Its padded top zero gives w_(d+1)=1. Thus the units of W and R_d(B) cancel exactly in the short formula.

For full width, the signed coefficients of B' are t_i=b_i-b_(d-1-i)+w_(d+1-i) for 0<=i<d, with extra t_d=w_1. For short width, they are t_i=b_i-b_(d-2-i)+w_(d-i) for 0<=i<d-1, with t_(d-1)=1+w_1. Each is in [-4,5]. If B' belongs to the C4 quotient palette, no coefficient is negative: at the first negative coefficient from the units end no earlier carry/borrow can occur (all previous coefficients are 0..5), so that digit would normalize to 6..9, impossible. Consequently all coefficients are their actual digits. In a reflected pair the sum of the two t coefficients is just the sum of two borrow bits, hence at most2. This also applies at a self-mirrored position. The extra leading coefficient is at most2. Thus B' has digits0..2.

The proof covers d=1, empty interior, and short width without any padding of actual f.

## No infinite C2 suffix

For B digits0..2, a short N necessarily leads9, and a full N leads h=1 or2 (since N<22*10^d). Let b be B's units digit. If the next value is also in C2, its quotient units b' satisfies b'=b-h mod10, because N units is -b mod10 and reversal units is h.
- Full input forces b>=h and b'=b-h <=1. If the clock grows (G), n'<1.22*10^Lactual since n<2.2*10^(Lactual-1) and rev(n)<10^Lactual. So n' leads1 (full), with units b'=0 or1. The former forbids another C2 step. The latter forces next full clock to G (head1, last9) and b''=0, also precluding further C2. Thus no full G can occur in an infinite C2 suffix.
- Full F therefore requires b>h, since b=h gives leading+trailing sum10, forcing growth. The only choice is h=1,b=2. Then n units8; its flat successor leads9 (sum of outer digits9 and no high overflow), is short, and b'=1.
- Short input needs b'=b+1<=2, so b is0 or1. A short F (no width growth) has b=0 because b=1 gives head9+last9=18; it remains short with b'=1. A short G has new leading1 since n+rev(n)<2*10^Lactual, and so is full with b'=b+1. In an infinite suffix every such full input must be h=1,b'=2, hence short G requires b=1.

Thus after at most the initial short F, infinite C2 would require strict alternating F,G with raw outer sum q0=9 in the full F phase and q0=18 in the short G phase.

## Exact physical head gate for that forced FG cycle

Widths grow unbounded on every positive orbit because f(n)>n, so there are at least two ordinary reflected pairs eventually. Let q0,q1 be their digit sums (outside inward), l_i carry entering from low end, h_i carry outgoing toward high end (l0=0, h0=0 in F, h0=1 in G). Each ordinary pair emits low digit q_i+l_i-10l_(i+1), high digit q_i+h_(i+1)-10h_i.

F with q0=9 implies l1=h1=0. Hence q1+h2<=9 and l2=0. Its successor raw q0'=18 and q1'=2q1+h2. On the following actual G, l1'=1, and the second new ordinary pair matches low emission from old pair1 with high emission from old pair0. Thus q1''=(q1'+1)%10+8+h1' >=8. Since the next F phase again requires q1''<=9, after one successful pair the second sum must belong to {8,9}. But q1=8 yields q1'=16 or17, h1'=1, and q1''=16 or17; q1=9 forces h2=0, q1'=18,h1'=1, q1''=18. Both contradict the next F gate. The check is independent of the true center because both pairs are ordinary. This proves infinite C2 is impossible, hence infinite C4 is impossible.

This is an analytical obstruction for literal consecutive palette membership only. It does not exclude variable quotient palettes, skipped/reentry macros, or imply palindrome termination. No Lean verification is claimed.