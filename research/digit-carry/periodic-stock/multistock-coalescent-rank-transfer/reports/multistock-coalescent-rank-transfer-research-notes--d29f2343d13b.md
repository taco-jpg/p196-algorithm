# Nonuniform multi-stock transfer and compulsory periodic rank changes

2027-01-01, independent researcher 1111. Status: exact paper derivations and a small arithmetic Lean draft, **not a kernel-accepted result**. No decimal Lychrel seed is established. The task is a genuine decimal reverse-and-add construction, not a modified operation. No cap/width/horizon census is used.

## 1. Exact physical notation

Let n>0 have true width L, digits d_i indexed from the units end, and raw reflected sums q_i=d_i+d_(L-1-i), 0<=i<L. Thus q is symmetric, takes values in 0..18, and q_0>=1. Set c_0=0, c_(i+1)=floor((q_i+c_i)/10), e_i=q_i+c_i-10c_(i+1). The true next integer has these digits, with e_L=1 appended exactly when g=c_L=1. Its new raw word is q^+_i=e_i+e_(L+g-1-i). Write F for g=0, G for g=1. In particular, these formulas include dropped reversal leading zeros without padding the true integer.

A flat output is palindromic iff all carries vanish: palindrome forces c_i-c_j=10(c_(i+1)-c_(j+1)) at j=L-1-i, so both differences vanish. Comparing neighboring indices yields c_(i+2)=c_i; c_0=c_1=0 since c_L=0. Conversely zero carries leave the symmetric q as digits. Any high q>=10 therefore proves F safety. A G output has head 1; q_0 mod 10 !=1 proves G safety.

## 2. Constructive stock transfer, including an actual cancelled growth seam

Use two independent integers h>=2 and w>=4. Let the period word (units first) be

    T0 = 6,6,4, 9^h, 18^w, 9^h,4
    p = 2h+w+4.

The actual finite source raw word is T0 T0 6,6 of true width L=2p+2. It is symmetric: it is B C B C B, with B=(6,6), C=(4,9^h,18^w,9^h,4) both symmetric. L is even, so there is no unsupported odd center. Realize each mirrored pair by choosing the high-side digit min(q_i,9) and the low-side digit q_i-min(q_i,9). The leading digit is 6, the units digit 0, and the actual positive seed is nonpalindromic.

Define a p-periodic extension of the raw word on Z, symmetric about (L-1)/2. Its periodic carry is unique whenever it contains a non-nine (a non-nine synchronizes either binary incoming carry). In general it need not agree with the true physical initial carry.

For a periodic raw word, compute periodic normalized digits E. If its carry at 0 is zero, the true output agrees on 0..L-1. A G additionally needs E_L=1 for literal periodic extension of output. There is another exact possibility:

* periodic carry at 0 is 1, q_0>=10, q_(-1)=q_L=9, and physical growth occurs;
* the true units digit is E_0-1, while the true new leading digit is 1 and E_L=0;
* every other digit agrees (the high q_0 synchronizes at once), so these two errors cancel in the new raw sum at both endpoints.

This is an exact equality of the **actual next raw word**, hence of the subsequent numerical next, not an assertion that the altered digits equal the actual integer. If the current raw word is admissible, the calculation uses its actual canonical width and all carries.

For T0 the periodic normalized digits are

    6,6,4,9^h,8,9^(w-1),0^h,5.

The first clock is F, and the second is the exceptional G just described. The actual periodic raw words after each clock, with L_t changing by the indicated genuine calendar, are exactly:

    T1  F: 12,12, 9^(h+1),17,18^(w-2),17,9^(h+1)
    T2  G: 3,6,3, 0^h,8,17,18^(w-3),17,8,0^h
    T3  F: 6,12,6, 0^h,17,15,18^(w-3),15,17,0^h
    T4  F: 13,4,13, 0^(h-1),1,15,12,18^(w-3),12,15,1,0^(h-1)
    T5  G: 4,8,8,4, 0^(h-2),1,7,9,12,18^(w-4),12,9,7,1,0^(h-2).

All words have the same period p; an exponent zero means the empty run. The true width is L,L,L+1,L+1,L+1,L+2 respectively; the true word is the restriction of the indicated periodic extension, not an arbitrarily padded representative.

Verification by columns: T1 has all coefficients >=9, so its periodic carries are all 1 and E=(3,3,0^(h+1),8,9^(w-2),8,0^(h+1)). Its q_0=12, q_(-1)=9, giving exact cancelled G to T2. On T2 the head digits 3,6,3 are carry-free; the high body 8,17,18^(w-3),17,8 normalizes to 8,7,9^(w-3),8,9, yielding T3 by reflected pairing. On T3 the head 6,12,6 normalizes to 6,2,7; its high body 17,15,18^(w-3),15,17 normalizes to 7,6,9^(w-3),6,8 and emits 1 into the first subsequent zero. This gives T4. The T4 head 13,4,13 normalizes to 3,5,3, with genuine extra leading 1; the exterior zero run has length h-1>=1, so this G has the literal periodic boundary. Its body 1,15,12,18^(w-3),12,15,1 normalizes to 1,5,3,9^(w-3),3,6,2; reflected pairing with the one-position growth shift gives T5. These checks are independent of h,w.

Safety through all five clocks: source endpoints differ; the three F clocks have high coefficients; the two G clocks have actual units 2 and 3, respectively, instead of the leading 1. Thus this is a genuine all-parameter safe multi-stock transfer with a nonliteral seam, not an all-time proof. In this displayed macro the zero stock is consumed by 2 and the centered 18 stock by 4 relative to its starting exponent; no renewal to T0 is established.

## 3. Exterior stocks and why literal cap-free renewal fails

For a symmetric extension put u_j=q_(-1-j)=q_(L+j), a_j=c_(-j), b_j=c_(L+j), x_j=e_(-1-j), y_j=e_(L+j), j>=0. Actual column equations on both exteriors are

    x_j+10 a_j=u_j+a_(j+1)
    y_j+10 b_(j+1)=u_j+b_j.

All carries are binary and digits in 0..9. If u has exactly z initial zeros, the next exterior is u^+_j=x_j+y_(j+g).

With a_0=0 and F (b_0=0), z^+ is z if a_z=0, else z-1. With a_0=0 and G (b_0=1) and literal extension y_0=1, necessarily u_0=0 and z^+=z-1. Proof: zero columns give a_j=b_(j+1)=0, x_j=a_(j+1), y_j=b_j. At the first nonzero boundary the only possible earlier loss is the one column containing a_z=1. In G, at j=z-1 the sum a_z+y_z is positive: if a_z=0 then 1<=u_z<=9 and b_z=0, so y_z=u_z. Consequently L+z cannot increase on coherent literal cap-free steps; positive actual orbits have unbounded width (each adds a positive reverse).

The exceptional G is a genuine escape from this potential: with a_0=b_0=1 and an initial run of exactly h>0 nines, both carries remain 1 throughout the run, x_j=y_j=0 there, and y_h>0 since u_h!=9 and b_h=1. The next exterior has exactly h-1 initial zeros. Moreover an F exterior prefix 4,9^h,18 (a_0=b_0=0) transforms into 9^(h+1) followed by 16 or17: the high 18 forces the backward carry 1 throughout the intervening nines; the forward carry remains 0 until that high coefficient. If the physical head is high after F, the exceptional G can therefore transfer all h units into a zero reserve, as in Section 2. This is not a reusable source of fresh nines without a further collision/regrouping mechanism.

## 4. Same-next rigidity and stock provenance

For equal true widths, numerical same-next is equivalent to equality of raw q. To prove the nontrivial direction let a symmetric difference delta_i in [-18,18] evaluate to zero at 10. If nonzero, take its least nonzero position j and its reflected highest position k. Reduction modulo 10 after dividing by 10^j forces delta_j=delta_k=+/-10. The highest term then dominates the sum of all smaller terms, whose absolute magnitude is <2*10^k. Contradiction. Different-width same-next representatives have widths differing by at most one; in fact a longer F representative of a shorter G must output leading 1 and has raw head 1, so its units are also 1, forcing the shorter G head 11. A G of head 10 or 12 cannot be compressed that way.

A constant raw stock q_i=x on inclusive interval [a,b] remains constant on [a+1,b-1] after F, or [a+1,b] after G, with new residue 2x mod 9. Indeed a non-nine homogeneous column settles its carry after one column, and a nine run transmits a constant carry from each end. Apply the exact reflection formula; only the endpoints need removal. Inductively after t actual clocks with G_t growth events, its surviving core is

    [a+t, b-t+G_t],  value congruent to 2^t x mod 9.

This is valid whenever the interval is nonempty, for any calendar, and not a finite-horizon search.

At a terminal same-next reembedding of width L+delta, delta in {-1,0,1}, trim two further positions at both sides of that surviving interval. On the remaining interval J, the common output has constant low-side digit u and constant reflected digit v in the new width; u=v or {u,v}={0,9}. Write the alias carries C and reflected index j=L+delta-1-i. Symmetry gives

    u-v=(C_i-C_j)-10(C_(i+1)-C_(j+1)).

If u-v=+/-9, the alias raw coefficient is 9 throughout J. If u=v, both differences vanish. Comparing neighboring positions yields C_(i+2)=C_i. Hence the alias raw stock is two-periodic (including constant); its adjacent pair sum is 2u+9(C_i+C_(i+1)), congruent to 2^(t+1)x mod9. Explicit constant possibilities are u or u+9, alternating possibilities u-1,u+10 (only for 1<=u<=8). Thus aliases cannot create distinguishable new long stocks in a surviving homogeneous core. Consecutive aliases preserve the next integer, so the actual orbit is independent of intermediate representative choices. Safety must nevertheless be checked on true integers, not arbitrary representatives at time zero.

## 5. Global obstruction: fixed raw periods cannot survive forever

This remains true even allowing the exceptional cancelled seam. A finite raw word has period p>0 if q_i=q_(i+p) whenever both indices are in the true word. Suppose L=k p, k>=2, and q has period p. If the actual clock is G, q_0>=9 by symmetry and the high-end carry. The carry map through one period is an order-preserving map {0,1}->{0,1}, hence idempotent. Starting at zero, actual carries at p,L-p,L all equal 1. (If the period is entirely nines, growth is impossible.) Periodicity gives q_p=q_(L-p)=q_0. Therefore

    q^+_0 = (q_0 mod 10)+1
    q^+_p = 2*((q_0+1) mod 10).

For q_0=9 these values are 10 and 0. For q_0 in 10..18 they are q_0-9 and 2(q_0-9), unequal. Hence the actual next raw word **cannot have period p**.

Every positive actual orbit has unbounded width and each width increment is 0 or 1. An orbit retaining one fixed p forever would reach a multiple kp>=2p and eventually grow from that width, contradiction. The argument does not assume a particular head calendar or nonpalindromicity.

### Variable-period rank-jump requirement

If a current raw word of true width L has period p<=L, extend it periodically to Z. A periodic carry exists: any non-nine synchronizes, or the all-nine extension uses constant zero. The actual and periodic carries synchronize within the first p columns. For a true next width L'=L+g, the hypothetical periodic reflected output formed from the periodic normalized digits is p-periodic and equals the actual raw next on the central inclusive interval [p,L'-1-p]. Both digit indices there are in the settled actual region. Thus agreement length is L'-2p.

If the actual next has another period p'<=L', extend it periodically as well. Two bi-infinite words of periods p,p' agreeing on p+p' consecutive positions are equal: on p consecutive positions compare a position and its p'-translate inside the common interval, giving p' as a period of the first word; now use p' consecutive agreed positions. Hence if

    3p+p' <= L',

the actual next retains period p. This uses no cap-free assumption at the seam. It applies to the true raw word of the common numerical next even when an alias representation was used to compute it.

Corollary: in every positive decimal reverse-and-add orbit there are infinitely many times when the **least raw period is > L/4**. Otherwise choose a late starting time with p<=L/4 and with every subsequent least period p'<=L'/4. Widths are nondecreasing, so 3p+p'<=L' at every future clock. The original p persists forever, contradicting the multiple-of-p obstruction. In particular an eventual bounded-period or sublinear-period template cannot be an all-time actual construction.

The escape target is a genuine collision/regrouping with large period relative to true width, or a nonperiodic template: one cannot freely promote a shorter repeated stock to a new independent periodic rank. Large-period reembeddings alone are not evidence of safety. For example any finite symmetric raw word can be periodically extended with an arbitrarily long exterior zero gap between copies, providing an arbitrary finite reserve even for terminating seeds. It must not be confused with a finite-stock invariant.

## Next proof obligation

Find a physical collision-scale macro whose actual endpoint (or same-next representative) has renewed neutral/high stock in a new large-rank geometry, with both the head and true center checked. The explicit five-clock transfer above establishes a valid stock exchange but does not give this rank-changing return. The companion Lean text is a standalone draft for the periodic-multiple arithmetic and width-crossing core; it has not been compiled or connected to the original digit API here because the toolchain is unavailable. Do not register it as an accepted theorem.
