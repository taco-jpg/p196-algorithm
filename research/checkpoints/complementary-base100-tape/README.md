# Complementary base-100 bit tape: exact ten-clock transport with true finite head and center

This is a positive **finite macro for arbitrary inserted binary words**, not an inductive recurrence. All additions are original decimal reverse-and-add. The two consecutive five-clock body roles preserve an explicit bit-dependent affine block formula. Their final palette and head do not restore the source.

## Literal source and true arithmetic

Index two-decimal-digit blocks from the units end, and use the fixed bit guard

    P = 001110100.

For any finite bit word W, let B=P W P. Form the full block word, units-first,

    [39,18] · (18+45B) · (18+45·reverse(1−B)) · [23,10].

Here numerical expressions on words are elementwise, and each 0..99 value is rendered as exactly two decimal digits. The top block 10 makes this a positive decimal integer with literal width 80+4|W|. Put m0=40+2|W|, the source block count. The interior bit tape b_i is defined on indices 2..m0−3 and satisfies b_(m0−1−i)=1−b_i. This is an actual full-word anti reflection, not a hypothetical folded center.

At a clock with m full blocks z_i and possibly a single leading digit H (H=0 for even width), write r(z)=10(z mod10)+floor(z/10), the exact reversal of two digits. The true raw block sum is

    Q_i = z_i + r(z_(m−1−i))          for even width,
    Q_i = z_i + 10 r(z_(m−1−i))       for odd width.

The grouped initial carry is H. The emitted block and next grouped carry are

    z'_i=Q_i+C_i−100 C_(i+1),
    C_(i+1)=floor((Q_i+C_i)/100).

The new high endpoint is H+C_m (omit if zero; one decimal digit if <10; a full block otherwise). This is exact integer arithmetic for n+rev(n), including the shift of the reversal axis at growth. Grouped carries range 0..1 for even width and 0..10 for odd width.

## Exact interior filters

Write a=b_(i−2), p=b_(i−1), b=b_i, n=b_(i+1). The following table specifies the actual block at index i and the grouped carry leaving that block. This last carry is denoted K_t(i)=C_(i+1).

| age t | Z_t(i) | K_t(i) (outgoing) |
|---:|---|---|
|0|18+45b|b|
|1|54−10b+p|6−b−n|
|2|99b|9−8b|
|3|99−91b−8p|8n+2b|
|4|99−93b−6p|6n+4b|
|5|99−97b−2p|1−b|
|6|76p+23b|9−2p−6b|
|7|99−2a−50p−47b|6p+2n+1|
|8|4a+90p+5b|9−4p−4n|
|9|99−10p−89b|9p+1−b|
|10|9a+69p+21b|—|

The claimed actual calendar is GFFFG GFFFG (1000110001). Before clock 5 there are m0 full blocks; before clocks 5..9 there are m0+1. Thus when applying the reflected source filter to index i, its bit offset k is replaced by 1−b_(i−δ−k), with δ=0 before clock5 and δ=1 after. The final even width has m0+2 full blocks. For each clock substitute this exact reflection into Q_i above, and use K_t(i−1) as incoming carry. The identities

    floor((Q_i+K_t(i−1))/100)=K_t(i),
    Q_i+K_t(i−1)−100K_t(i)=Z_(t+1)(i)

hold for every possible local bit window. The checker verifies all 1280 window assignments (128 per clock; some bits are unused), including carry bounds. Thus the formulas do not assume a periodic or uniform interior, or extrapolate from sampled words.

## All-width boundary splice proof

Use the literal W empty row as the fixed finite reference; its physical grouped arithmetic, exact original integer addition, actual widths and carries are independently checked. For every W let the central code interval be the original block indices

    I = [8,m0−9].

At each age 0..10, maintain exactly Z_t(i) on I; maintain the literal reference's first eight blocks on the units side and its unchanged remaining high-side suffix beyond I (aligned by the increase 2|W| in original block count); maintain its true leading digit H. The source satisfies this immediately from construction. Bits at both edges of I have fixed neighborhoods from P.

Suppose these identities hold at age t<10. On block indices i<8, the reflected block index m−1−i is beyond I, since m=m0+δ where δ∈{0,1}. Thus all raw blocks through the units-side fixed cap agree with the reference, starting with the same initial carry H. Their outgoing carry at i=7 agrees with K_t(7) by the literal reference calculation. At internal indices of I whose reflected blocks also lie in I, the arbitrary bit identities give exactly the next filter and outgoing carry successively. The sole possible exceptional reflected index is i=8 for δ=1, whose partner is the first fixed high-side block. This local neighborhood is fixed by P and equals the reference, so the reference verifies the same formula there too.

At i=m0−9 the outgoing K_t agrees with the reference because its local bit neighborhood is fixed by the outer guard. For the remaining high suffix, reflection reaches the unchanged units-side cap (or the fixed-neighborhood block at i=8 when δ=1). It follows by the deterministic grouped carry recurrence that the suffix and new true leading endpoint are exactly those of the reference. This proves the inductive splice for the whole integer. In particular neither a head carry nor a new top digit is chosen artificially. Every G/F bit is forced by the actual width.

The true decimal middle is inside a fixed-neighborhood region at the junction of the final P and its reverse complement. Inserting W and its reflected complement increases the index of that junction by |W| but leaves its local bit neighborhoods unchanged. The true odd center therefore agrees with the reference: its decimal digits at ages1..4 are 4,9,8,6, and at ages6..9 are 2,5,0,1. Even ages0,5,10 have no middle digit.

Finally, the reference's first differing mirrored digit indices (counting from zero at the ends) at ages0..10 are

    0,0,8,2,0,0,0,4,5,0,0.

Every such index is within the two unchanged exterior caps (which are eight blocks or more on each side). Thus no actual row at any age 0..10 is palindromic for any inserted W. The checker independently tests ordinary integer addition on all127 bit words of lengths0..6, including true middle, fixed cap port histories and these safety witnesses, in addition to the symbolic all-window identities. The splice induction is what extends the result to arbitrary finite W.

## No recurrence claimed

At the two macro boundaries the raw head triples are [10,3,10] at ages0 and5, but [10,3,8] at age10. The final interior block expression 9a+69p+21b is not the source palette 18/63. It does not recover that palette through a trivial next-G alias either: write f(a,p,b)=9a+69p+21b. At the final true block axis the raw grouped sum is f(a,p,b)+r(99−f(b,p,a)). The eight assignments give exactly the set {30,72,96,99,102,126,168}. Normalization with any incoming 0/1 carry cannot yield the original first-G palette 44,45,54,55. Pairing blocks at a one-decimal-digit shifted alignment gives digit sum floor(f(a,p,b)/10)+(f(p,b,n) mod 10). Its sixteen assignments give the set {0,1,2,3,6,7,11,12,15,16,17,18}, never nine. These are algebraic role incompatibilities, not additional forward clocks.

The source is actual and the ten-clock transport is cofinal in both width and arbitrary nonuniform payload. It is not an all-time invariant, and no finite decimal Lychrel seed or Lean kernel certification follows.
