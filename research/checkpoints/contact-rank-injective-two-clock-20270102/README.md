# Forward contact-rank injectivity through three clocks (2027-01-02 UTC)

Status: unrestricted paper proof, executed Python regression, no Lean kernel verification, no all-time witness. Original definitions unchanged.

Sources read from current main: affine-run-existence-20261231/README.md blob 66ad84aefb47ecf4e51fba825def85b58aa57e96; three-flat-contact-relay-20270102/README.md blob cb0e0477d4f7f7eff8efe52678dcdebcdfc73fa2; centered-nine-master-debt-contact-20270102/README.md blob 19a0802d3939cc01fe3033342fd18502a76b8cef; contact-immediate-rebirth-20270102/README.md blob 153876c23f527c78067b7ed296d8acee6ec6cf73; lean/P196/Foundations/LychrelDigitSums.lean blob 8a865176625283648a8a20dd2411ed77670eb0a2; lean/lean-toolchain v4.19.0. Recent commits reviewed through 357043460848eb83806783b0820f67f2ab4b544a (stock epoch rank budget). Pivot from extending selected dead-prefix backward relays to exact forward contact arithmetic.

## Theorem

For every positive stock length s (both parities), let X_s be the literal numeral 904 9^s 508, let tau(s) be its first centered-nine exhaustion or overshoot contact, and let W_s=orbit(X_s,tau(s)). For each fixed j in {0,1,2,3}, the map

    s -> orbit(W_s,j)

is injective on all positive s. This includes all ranks of the earlier odd/even spatially pumped families. It does not exclude later coalescence, different postcontact offsets, or a regenerative return to X itself.

### Different contact times

Use the exact autonomous master cap process of the cited checkpoint. Its cumulative stock consumption D_t is nondecreasing, with each step consuming 0,1 or2, each growth consuming 1, and every five consecutive clocks including a growth. Thus tau(s)=min{t:D_t>=s}, and for adjacent stock lengths tau(s+1)-tau(s)<=5. Indeed if D_tau(s)>s the times coincide; otherwise the next block of at most five clocks increases D. Put G_t equal to total growth clocks up to time t. Contact width is exactly

    w(s)=6+s+G_tau(s).

For s'<s swap labels; assume s'>s. Width difference is Δw=Δs+ΔG>0. After j clocks two contact outputs cannot coincide unless Δw<=j, since each physical clock adds either zero or one digit. All initial X_s have residue 8 mod9; exact reverse-and-add doubles residue. Therefore equality at equal offset j requires tau(s')-tau(s) a multiple of 6, since 2 has order 6 modulo 9.

If the contact times differ, this difference is at least 6, so Δs>=2 (adjacent bound) and ΔG>=1 (five-clock bound). Hence Δw>=3. This excludes offsets 0,1,2 immediately.

For j=3, equality forces Δs=2, ΔG=1, Δw=3. The time gap is exactly 6: a gap of 12 or more would require at least two growth clocks by the five-clock bound. To close the width gap in exactly three clocks the shorter contact must grow on every clock, the longer on none. Write q for the initial outer raw pair sum. Any growth requires q>=9 and sends it to 1+(q mod10); this is because the new leading digit is 1 and the units digit is q mod10. Three consecutive growths therefore require initial q=18: q=9 yields 10 then 1, q=10..17 yields 1..8, only 18 can yield 9 then 10. The shorter contact's exterior digits coincide with the exterior digits of the virtual master cap state at its contact time, even in the overshoot case H 8 T versus virtual caps 10H+9, 8p+T (p=10^m, m>=1). The larger stock is still present at that time. Thus its next master clock has q=18 and must grow. But the six-clock interval has exactly one growth, leaving five consecutive flat clocks, impossible. This excludes all distinct-time equal-offset collisions through three clocks.

### Same-time siblings: exact piecewise center transport

Two distinct stocks contacting at the same time must be consecutive, with a flat borrow loss of two. Their actual contact numerals have literal forms H 8 T and H 98 T, with equally long caps H,T of width m>=1 and T padded. Let p=10^m, a=floor((T+R_m(H))/p), L=(T+R_m(H)) mod p, H'=H+R_m(T)+1. Direct integer addition gives

    step(H 8 T)  = H' (6+a) L,
    step(H 98 T) = H' 8 (7+a) L.

Here a is 0 or1, H' has m or m+1 digits, and L is padded to m digits. This proves exact common exterior caps, the correct first-clock width gap of one, and no first-clock coalescence.

For the second clock, if H' has m digits, the true central blocks have raw center 2(6+a) versus mirrored pair 15+a. Both are >=10, so the outgoing central carry is 1 in each case. If H' has m+1 digits, remove its last digit d into the middle: the shorter central pair has raw sum q=d+6+a, whereas the longer central triple has outer sum q+1 and actual center 8. Define C_q(b)=floor((q+b)/10). For a common incoming low carry b, the shorter central block sends C_q(C_q(b)); the longer sends C_(q+1)(C_16(C_(q+1)(b))). The latter is at least the former by monotonicity of the carry maps (q<=16). Outside this central packet, the symmetric raw columns coincide. Hence the outgoing carry of the longer number at the leading boundary is never smaller than that of the shorter. The second clock either gives both the same growth bit, or only the longer grows. Their widths still differ by at least one, proving injectivity at offset 2.

If the second-clock width gap is two, no third-clock equality is possible. If it is one, both second-clock growth bits agree. Their units digits agree (same outer raw sum before that clock), and their leading digits differ by at most one: in G both are 1; in F the leading digit is the common outer raw sum plus a binary incoming high carry. Thus their outer raw sums differ by at most one. But any two positive numbers with widths differing by one and equal next output must have shorter outer raw sum 11 and longer outer raw sum 1. To see this, the shorter must grow and the longer must be flat; the common output starts with 1, so the longer raw outer sum is 1 and its incoming high carry zero. Common output units digit 1 then forces the growing shorter's raw outer sum to be 11. The required difference of ten contradicts the bound of one. This proves third-clock injectivity for same-time siblings, with physical carries and the true center in both disjoint width regimes.

### General necessary condition beyond three clocks

For an equal-offset collision j with different contact times, necessarily Δt=6h (h>=1), Δs>=2, and Δs+ΔG<=j, with ΔG>=floor(6h/5). Also if Δw=j, every shorter clock must grow, so j<=3 by the outer-pair recurrence. Consequently any distinct-time equal-offset collision must have j>=4 and Δw<j. These are restrictions on genuine forward paths, not merely on selected inverse-prefix certificates.

## Executed verification

audit.py at cab1bcb3ad70ad19c8b1553a226f256a1d71b469: executed equivalent local Python source, 9,000 exact paired-center controls for all width-two caps H,T, and 180 independently computed literal first contacts. Injectivity at all four offsets was verified on these controls. Output: paired center controls 9000 literal contacts 180 collision-free offsets 4. The unbounded proof is the arithmetic and carry argument above, not the finite controls.

## Decisive remaining obligation

This eliminates the first three equal-offset postcontact clocks as a cross-rank coalescent compression mechanism. It does not yet establish a safe rank-increasing return, and does not rule out a direct X-to-X return without cross-rank coalescence. Next derive a variable-clock contact map with a true forward regenerative edge, or exploit the new necessary conditions at offset >=4 to construct a nontrivial reachable invariant. Do not extend the tests as a substitute for closure. Local Lean/lake unavailable; no kernel claim, no new axiom or original definition changes. Serotine not used to avoid displacing other agents. Repository-wide novelty unconfirmed. DecimalLychrelExistence remains unproved.
