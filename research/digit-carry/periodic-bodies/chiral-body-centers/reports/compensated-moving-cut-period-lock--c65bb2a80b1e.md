# Compensated moving-cut period lock and true-center obstruction

Status: exact mathematical proof for a restricted construction class, not a proof of DecimalLychrelExistence. No Lean kernel execution is claimed for this checkpoint. This is an analytic continuation of PureRingHeadObstruction.lean, covering its compensated raw G loophole when the raw path extends all the way to the actual center. No fixed clock, fixed cut, or fixed declared period is assumed.

## Exact model

Use the original State, Transition, emit, Terminal, terminalExtra and terminalCenter from lean/P196/FoldedCarryTransducer/Definitions.lean. At clock t let L_t=2m_t+epsilon_t be the physical decimal width, g_t in {0,1} the actual overflow bit, c_t the physical center (none at even width, some even coefficient at odd width). Thus L_(t+1)=L_t+g_t. A positive all-time orbit has cofinally many growths: reverse-and-add strictly increases a positive integer, and a step adds at most one decimal digit.

Suppose the whole physical folded pair word at every t is represented by the first m_t letters of a raw periodic row Q_t: N -> {0,...,18}, with positive period p_t. The raw origin is the *current physical head*, so arbitrary changing rotations/cuts are already allowed. Raw ports S_t(i) form a periodic genuine Transition path; their carries are bits, overflow is g_t, started=true, and the G delay is the preceding high residue, including at the cyclic cut. Define E_t(i)=emit(S_t(i),Q_t(i),S_t(i+1).high).

Single-seam hypothesis:
* F: S_t(0)=(0,0,0,-1,true); physical head differs only in started.
* G: S_t(0)=(1,1,1,0,true), Q_t(0)>=10; physical head is initial 1=(1,0,1,1,false).
* The physical path synchronizes with S_t(i) for every 1<=i<=m_t, including the true terminal. There is no additional independent center collar, mismatch, or port defect. For m_t>=1, this ensures the actual next folded word begins with E_t(0),...,E_t(m_t-1).

Indeed at G the first old q is 10..18. Both raw and true outgoing low carry equal 1, high carry is the same, and next delay is the same. The raw first emission (q+1)%10+0 equals the true first emission q%10+1. At F the first output and outgoing port agree directly. The cyclic predecessor at G must have q=9: its high residue (q+1)%10=0. This is precisely compensated, not physical, wrap.

## Lemma 1: changing period and changing cut cannot defeat a long overlap

If f has positive period p, h has positive period r, and f(i)=h(i) for 0<=i<p+r, then f=h on all natural indices.

Proof: for 0<=i<p, f(i+r)=h(i+r)=h(i)=f(i). Reduce an arbitrary i modulo p; both f(i+r) and f(i) are p-periodic, so r is a period of f everywhere. Now f and h are both r-periodic and agree on the first r indices. QED. (The sharper Fine-Wilf threshold is unnecessary.)

## Lemma 2: any period of the raw letters is also a period of the raw ports and emissions

For a fixed clock, the low carries obey a(i+1)=floor((Q(i)+a(i))/10); high carries obey b(i)=floor((Q(i)+b(i+1))/10). For Q(i) != 9 the map on carry bits is constant; for Q(i)=9 it is the identity.

If Q is not identically 9, each period contains a reset letter. On the bi-infinite periodic extension, the preceding reset uniquely fixes each low carry, and the following reset uniquely fixes each high carry. Translating by any period of Q preserves these resets and hence both carry sequences. If Q is identically 9, each carry sequence is constant. The overflow and started flags are constant; the F delay is -1 and the G delay is the preceding high residue. Thus every period P of Q is a period of S and E. QED.

## Theorem: no eventual small-overlap sequence of compensated raw bodies

There is no positive physical all-time orbit satisfying the single-seam model above and

    p_t + p_(t+1) <= m_t

at every sufficiently late clock t.

Proof: choose T sufficiently late that m_T>=1 and the inequality holds thereafter. The actual output prefix and next input agree on m_t letters. In particular E_t and Q_(t+1) agree on their first p_t+p_(t+1) indices. By Lemma 1 they agree everywhere, regardless of the newly declared period or rotation. By Lemma 2, P=p_T remains a period of every later Q_t and S_t by induction.

Take a later growth clock u at a physical even width L_u=2kP. Such a clock exists because widths visit every sufficiently large integer and growth is cofinal. The terminal cut m_u=kP has raw port equal to S_u(0)=(1,1,1,0,true). Its true even terminal is valid, but terminalCenter is some 0, and no extra pair is emitted. The next width is odd and the folded pair count remains kP.

At every subsequent flat clock before the next growth, the same terminal cut is congruent to zero modulo P. Its terminal port is (0,0,0,-1,true), and terminalCenter(some 0)=some 0. Thus at the next growth clock v, the actual center is still some 0 and the terminal port must again be (1,1,1,0,true). The original Terminal condition for an odd center requires floor((0+1)/10)=1. This is false. Contradiction. QED.

This is an exact true-center obstruction, not a finite spatial/temporal enumeration. The existence of a positive seed, no-palindrome property, arbitrary calendar, or rotating cut cannot remove this obstruction within the stated class.

Corollaries:
1. Every bounded-period single-seam scheme fails, even if the period and raw cut vary nonperiodically.
2. Every sublinear-period scheme p_t=o(m_t) fails. In fact a putative survivor must have infinitely many transitions with p_t+p_(t+1)>m_t. Since m_(t+1)-m_t is 0 or 1, limsup p_t/m_t >= 1/2. This applies also when the chosen p_t are the primitive periods.
3. If the whole physical folded word always consists of complete raw cycles (p_t divides m_t), the center argument alone rules out three cofinal growth clocks, even without overlap or period lock: choose the first growth at even width (at latest the second), then the next growth at odd width.
4. A local period-lock run cannot continue for 2P+1 growth clocks after its first row with inherited period P: within at most 2P-1 growths the width reaches an even multiple of 2P, and two further growth clocks cause the contradiction.

Scope: this does not exclude a second independently evolving center/interface defect; a raw row whose period is genuinely comparable to the full folded width; a compensated cut with a different, not immediately synchronizing carry mechanism; or arbitrary decimal Lychrel existence. It does not refute the two verified chiral center cycles, which use nontrivial center collars. Any proposal claiming the single-seam model with variable period must establish a macroscopic period change or invalidate one of the explicit synchronization hypotheses.

## Concrete exact check of the obstruction

Take physical seed 46209999. The initial folded pairs are (13,15,11,9) and the center is absent. A raw circular four-letter body admits the exact sequence

    G (13,15,11,9) -> (4,10,8,2)
    F (4,10,8,2)   -> (9,0,17,4)
    F (9,0,17,4)   -> (18,1,14,9)
    G (18,1,14,9)  -> raw next row

All four raw head gates are valid; the actual decimal values in the first four rows are 46209999, 146200263, 508202904, 917405709. The last three have true center 0. The fourth raw row's G terminal would have low=high=1 and center 0, impossible. The actual next value is 1824910428, with folded pairs (9,10,6,4,10), and the raw prefix agreement breaks. This is an explicit illustration, not a proposed Lychrel seed.

## Constructive pivot: changing anti-period

A raw ring complement Q(i+r)=18-Q(i) is preserved by the raw F and G maps: complementing Q and both carry bits complements each emitted one-sided digit, and hence each pair emission. But if an old raw image with anti-period r and a new representation with anti-period r+d agree on an interval [0,M), then for every 0<=i<M-r-d (d>0),

    Q(i+r+d)=18-Q(i)=Q(i+r).

Thus the overlap forces d-periodicity on the long translated interval. For d=1 this is an exactly uniform stock. A one-cell period renewal that keeps a long unchanged nonconstant chiral overlap cannot simply relabel the anti-period; it must use a real defect or uniform reservoir. This identifies a precise target for the next constructive attempt: a real stock-changing interface that transports this forced uniform interval without losing a high and nonexception witness. No such closed all-time family has been established here.

Verification: the analytic arguments above use exact original carry/terminal equations. The finite example is independently executable; it does not certify the theorem by itself. Local Lean 4.19 was unavailable, and no kernel-verified theorem is asserted for this new source.
