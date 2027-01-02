# Run 26 — unbounded exterior-language obstruction and three-traversal charge gate

2027-01-02. Recovered current main README/check.py, Run19/23/24/25. Issue506 remains OPEN; latest inspected Root comment 8314521038 explicitly says Original196/all-N OPEN; 8314534034 also disclaims existence. Public MathWorld/OEIS remain conjectural. Serotine AGENT_LIMIT; local Lean/lake unavailable.

## A. Exact simultaneous transfer on arbitrary-length exterior words

Retain the Run25 lambda5 pump U, complementary K, actual overlap O and repaired A=12 true center. Let the exterior prefix consist of n pairs (a_j,b_j,e_j), j=0..n-1, n even, with (a0,b0,e0)=(10,4,0), a_j+b_j=14 at even indices and 4+9e_j at odd indices, even e=0. The first U pair is (a_n,b_n)=(12,2). No limit on n or on odd defect variation; this includes all longer exteriors in this grammar, not a finite seed-width grid.

An actual growing ancestor must admit three simultaneous inward G traversals:
1. high exterior (a1,...,a_(n-1)) from (9,0,1) to H=(9,1,0);
2. reflected cap (b_(n-1),...,b0) from some member of K to an arbitrary state l;
3. third overlap from l through (4,14,4,b0), then through a_j+b_(j+1) for j=0..n-1, arriving at H. The unique inlet of U and O is essential here.

Read the exterior in increasing j. Store high state, the backward traversal of the reflected cap (using exact inverse edges of G), overlap state, previous pair, parity, previous e, and four binary normalization carry bits. The four bits at j are forward incoming at a_j, forward outgoing at b_j, reverse outgoing at a_j, reverse incoming at b_j. For each next pair A,B with bit E, enforce:
- raw lanes (A,a_j+B,b_j) in 0..18 and exact digit-split interval containing 9+10E-e_j;
- forward carry retention at the actual bond a_j+B: component outgoing carries are floor((a_j+af)/10), floor((B+bf)/10); their sum <=1 and equals floor((a_j+B+af+bf)/10);
- reverse carry retention at the SAME bond: guess reverse outgoing at A and reverse incoming at B, check the two component carries against the stored bits, then impose the same sum equality;
- simultaneous G high edge on A, backward reflected G edge on B, forward overlap G edge on a_j+B.

At j=0, forward incoming a0=0; forward outgoing b0=0 because b0=4; reverse outgoing a0=1; reverse incoming b0 is unrestricted. The reflected cap end l is arbitrary compatible; invert b0 from l and initialize the third state by G(l,[4,14,4,b0]). There are 12 initial product states. Every actual admissible prefix gives a path in this graph by induction on j, irrespective of n; omitted terminal and reflected split conditions can only further restrict actual realizations. Thus exclusion in this necessary graph is valid even without proving sufficiency. The state space is finite independently of n, and exhaustive reachability until no new state remains covers arbitrary lengths, including loops.

Executed Python closure with fixed e1=1 reaches 272 states and no even-length prefix with high H. Then independently relaxed e1 to 0 or 1, giving 69,787 reachable states, 568 even-length high H states, 32 of those with reflected port in K, and ZERO with third-overlap inlet H after the junction. This is a complete unbounded-language exclusion in the specified lambda5 pump/exterior grammar. It does not enlarge a finite grid of seeds or ranks. It neither excludes flat ancestry nor every signed-factor construction.

## B. Analytic charge gate and useful redesign constraint

Write t=p-10a+b for G state (p,a,b). Its exact defining equation yields t+t'=v+11(b-a), so t' = v-t mod11. Let S_A and S_B be alternating sums of the even-length prefix, even indices positive. Let initial high charge t0=10, high target charge h=-1, reflected pump charge k=2. General lambda triple is (9-lambda,9+lambda,9-lambda). Denote reflected cap end charge l, start of overlap charge o, final overlap charge z. Exact modulo11 equations:
    h+t0 = a0-S_A;
    l = k+S_B;
    o = l-9+3lambda+b0;
    z = o-S_A+S_B-b0+b_n.
Hence z-h = k+2S_B-9+3lambda+b_n+t0-a0 (mod11).
For the current lambda5 geometry, a0=t0=10, b_n=2 and k=2. Requiring z=h implies 2S_B+10=0 mod11, i.e. S_B=6 mod11, S_A=1 mod11 and S_A+S_B=7 mod11. Each even/odd pair contributes 1 (ordinary spike) or -1 (defect) mod11 to this last sum. This is a length-independent signed stock condition.

All 32 relaxed high+low product boundary states instead have predicted third charge 5 at b_n=2 (not H charge10). Their actual possible third states are (4,0,1),(14,1,1),(5,0,0),(15,1,0), all charge5. Thus all have S_B=9 mod11, which exposes the mismatch before the true center. Keeping these exteriors and both H/K charges would require b_n=7 mod11, so b_n=7 in the even total14 pair, a_n=7. But G(H,7) is empty directly: d=0, r=7-10+10c; c=0 gives negative r, c=1 gives r=7 and floor((r+1)/10)=0. Changing only the first pump pair cannot solve it. For the same 32 boundaries and b_n=2 a redesigned reflected pump charge would instead need k=7 mod11. The old middle triple (A,2,14-A) has charge 12-h=2 mod11 independent of A; simply changing A cannot achieve k=7.

Next: change the complementary-center charge and/or use genuinely different high/overlap ports (not merely a longer cap, first spike, A, or the first U pair). One concrete new variable is the parity of h: the self-complementary center at even h has total14 and a_h=b_h=7 rather than 2. Re-derive the true half and three-port charge equations for that geometry, then use exact local integration/retention and simultaneous port constraints before attempting a physical growing predecessor. Alternatively redesign the stock word with different three-port phase charges. Ultimately require a closed original-word forward renewal with growing rank/width/quotient and changed mod9 payload, not an inverse language alone.

## Evidence

- Executed fixed-e1 graph: run26_exterior_graph.py commit 9e4e91508b05745ee6b719fa43b650d10caabbcb; exact main blob 927e21b9a288fc74cb85ddb5e1ec7cf35df47173 matches local git hash-object; SHA256 7cc5b191143a0995f04755574f06b99398a26a6007203aa7726bc354deb305bb.
- Executed relaxed graph and terminal charge distribution: run26_relaxed.py commit ed897abe5a4359f988aa25ed7ef04df6d680999e; exact main blob 7a2597d958d2834dbfa889cbd55dbf47e2b98e0b matches executed local source; SHA256 bdb4826a32e992c8211b927291d6e80976a342f807d25072de2a505c1fa064b4. These are local transfer checks, not new actual integer trajectories.
- Run26Charge.lean commit a5e6048582c7e3607a57696483dfdfd11d990ef5: source-only analytic charge lemma draft, uncompiled. No Lean execution or kernel acceptance. No new actual original integer trajectory and no global return or existence proof. Serotine AGENT_LIMIT; no post.
