# Flexible macro radix transfer and exact periodic-body renewal

Status: analytical derivations and independently executable finite checks; NOT a decimal Lychrel existence proof, NOT an original Lean checker certificate, NOT kernel-checked. Original decimal reverse-and-add only. No changes to Lean definitions.

## Exact half-line dynamics

At position i >= 0 from the exterior towards the center, let q_i be the raw sum of the two reflected digits (0..18). Write a_i for the carry incoming from the exterior, b_i for the carry outgoing toward the exterior. Then

a_0=0, a_(i+1)=floor((q_i+a_i)/10),
b_i=floor((q_i+b_(i+1))/10),
l_i=q_i+a_i-10*a_(i+1),
h_i=q_i+b_(i+1)-10*b_i.

The genuine growth flag is g=b_0. For g=0, q'_i=l_i+h_i. For g=1, q'_0=l_0+1 and q'_i=l_i+h_(i-1) for i>=1. These follow from the original decimal addition, with the leading 1 included on growth.

Let w be a periodic reference raw word of fixed period p, not identically 9 at any phase. Its cyclic carries a^r,b^r are unique: any coefficient other than 9 resets the carry. The reference evolves using the genuine g, not necessarily its own virtual exterior clock: w'_i=l^r_i+h^r_(i-g). Assume q and w differ at finitely many indices; carry differences likewise have finite support. Put alpha=a^r_0, beta=b^r_0, e=h^r_(-1), and

D=sum_(i>=0)(q_i-w_i)*10^i,
V=sum_(i>=1)(b_i-b^r_i)*10^(i-1),
E=sum_(i>=0)(q_i-w_i)*10^(-i),
U=sum_(i>=1)(a_i-a^r_i)*10^(-(i-1)).

Summing low-digit differences at radix 10 telescopes to D-alpha. Summing high-digit differences gives D-10*(g-beta)-99*V. At radix 1/10 the respective sums are E-alpha-(99/10)*U and E-10*(g-beta). Include the difference 1-e at i=0 on growth. The resulting exact identities are:

F: D'=2D-99V-alpha+10beta.
G: D'=11D-990V-alpha+100beta-99-e.
F: E'=2E-(99/10)U-alpha+10beta.
G: E'=(11/10)E-(99/10)U-alpha+beta-e.

In particular, modulo 99 the cap width and both carry-defect polynomials disappear:

F: D'=2D-alpha+10beta (mod 99).
G: D'=11D-alpha+beta-e (mod 99).

This applies to arbitrary autonomous schedules. On a path of T clocks with G growths, the multiplier is 2^(T-G)*11^G. A closed reference-body path with additive flux c requires (1-M)D=c mod99. For G>0, the mod11 component is uniquely reset; the mod9 obstruction is gcd(2^T-1,9) | c. With the two macros A=FFFGFFG and B=FFFGG, multipliers mod99 are 11 and 77 respectively (mod9: 2 and 5). Thus a body/head macro graph can be lifted with nine residues, recovering the unique mod11 endpoint at the last growth. This is a width-independent necessary filter, not a sufficient cap existence test.

## Exact flexible reference-body cycles

Use the period-12 raw sum word W=693F9CC9F396, where A..I denote coefficients 10..18. Both of these macro words return the reference word in its original exterior coordinate and return the residue D=10 mod99:

- BABABABABABA (6 A, 6 B; 72 clocks; 24 growths).
- BBBBBABBBBABABBBABABABBB (6 A, 18 B; 132 clocks; 48 growths).

Every constituent step has a cyclic mirrored-digit mismatch l_i != h_(i-g) at some position. Neither path passes through an all-9 reference. The initial reflection is i -> -1-i modulo 12; each G increases the reflection-axis coordinate sum by one, and F leaves it unchanged. Each odd-width reference center has an even raw coefficient. Total growth is a multiple of 12 in both cycles. Both macro words are legal in the supplied abstract two-position head grammar [1,4] --B--> [1,4] or [1,8]; [1,8] --A--> [1,4]. Thus arbitrary concatenations preserve reference-body, reflection, safety-witness, residue, and abstract-head closure. They do not establish that a real head of any width realizes either path.

For comparison, period-18 reference D4A484A4DD4A484A4D under (BA)^9 returns after 108 clocks, 36 growths, but the affine phase flux from D=0 is 58 mod99 (4 mod9). A cap cannot return after this single reference-body period. This obstruction disappears after a suitable multiple; no all-period exclusion is claimed.

## Physical gluing criterion, including actual center

Represent a half-line state by a finite prefix followed by w_i indexed in the fixed exterior coordinate. Set q'_i by the genuine carry recurrence above; discard any reference phase that is all 9. To update exactly, evaluate the prefix followed by p+3 additional reference entries, obtain the incoming inward carry at the right endpoint from the cyclic word, run both carry scans, compute the next word, and trim the prefix to the last disagreement with the new reference. The bound is sufficient because within each p consecutive reference symbols there is a carry reset; any outward discrepancy propagates at most through the first such reset, plus one position for the G shift.

Suppose a finite exact half-line trajectory returns to its original entire state (prefix and globally indexed periodic word), with positive total growth, true clock at every step, and a mirrored-digit mismatch at each output step. Suppose its initial reference has reflection w_i=w_(m0-1-i) for some arbitrarily large even m0 (choose a residue class), and let m0 be large enough to leave at least p+3 reference entries between the longest prefix and the actual center. Each F preserves the reflection and each G advances it by one in the doubled-axis coordinate. The finite actual raw word is obtained by reflecting the half word across the true center. In the periodic region, both carries agree with the reference away from the prefix, because both directions encounter a non-9 reset within a period; the exact half-line formulas therefore give the finite next raw word, including the odd center when applicable. The center coefficient is twice the actual digit: when growing to odd width, the two summands coincide by the shifted reflection; for odd flat width the two inward carries coincide by reflection. Positive growth preserves the required margin at subsequent returns. Every constituent output is nonpalindromic by the digit mismatch, with enough reference cells to realize a cyclic witness. The initial raw word is realizable by a positive finite integer: split each coefficient into two digits in 0..9, with a nonzero leading digit since q_0>0. If needed take the first successor as seed, so the initial realization itself need not be nonpalindromic. This is an exact constructive sufficient condition, not a claimed returning cap.

## Exact no-go for a cap confined to one raw position

This result allows arbitrary actual F/G scheduling, all fixed reference periods p, and any time dependence of the cap entry. It assumes sufficient periodic interior to match the cyclic carries as above.

If only position 0 may differ before and after each step, let h=q_0, x=w_0, delta=h-x, c=b^r_1. For F, comparison at position 1 forces a_1=a^r_1. Since g=0, a_1=0. For G, comparison at position 2 forces a_2=a^r_2. Thus if the two a_1 differ, w_1 is not 9 and the low-digit difference at position 1 is a_1-a^r_1. Comparing the high digit from position 0 at output position 1 gives

delta=10*(1-beta)-(a_1-a^r_1), beta=floor((x+c)/10).

With h,x in 0..18, a_1=floor(h/10), a^r_1=floor((x+alpha)/10), and h+c>=10, the only possible differences are delta=0 or delta=9. The latter requires beta=0, a_1=1, a^r_1=0, x in 1..9.

Any positive orbit has unbounded integer size, so its width eventually reaches a multiple of p and subsequently grows at that width. At that aligned G, the true reference symmetry gives w_-1=w_0 and alpha=beta. If delta=0, then x=h>=10: x=9 with c=1 would give a_1=0, a^r_1=1 and violates the G comparison. The next actual head is x-9 and the next reference head is 2(x-9). If delta=9, then beta=alpha=0, the next actual head is x and the next reference head is 2x. In either case delta'<0.

Immediately after the aligned G, reference reflection is i -> -i, so alpha=b^r_1; this remains true through any subsequent F steps. For such an F, a^r_1=a_1=0 implies x+alpha<=9, so neither reference carry at position 0 wraps and delta'=2delta-alpha<0. The next G would require delta in {0,9}, a contradiction. Thus a single-position cap, including the empty cap, cannot remain valid forever. This does NOT exclude larger caps or nonperiodic bodies.

## Computation and limitations

The forward autonomous half-line sweep on the independently found BA ring profiles tried 12,960 variable-prefix trajectories, with no returning entire cap. A focused forward sweep on W, abstract head [1,4], and exact D=10 mod99 generated 19,532 valid initial caps (variable lengths), 5,011 of which matched a first B macro. The longest matched head-grammar path had eight macros BBBBABBB, initial prefix 14335IEFBAB5F, with cap length 39 at the last matched boundary. No full physical cap return was found. These are finite samples, not exhaustion or exclusion. The companion Python verifier checks the exact reference cycles, residue identities, and finite original-integer replays; it is not a substitute for the project's original Lean kernel checker.

Next actual construction target: match the complete cap over either of the two residue-compatible paths, or find a relative-front invariant with the actual center margin. Do not treat abstract head grammar, a cyclic carry profile, or the radix residue alone as a finite decimal seed certificate.
