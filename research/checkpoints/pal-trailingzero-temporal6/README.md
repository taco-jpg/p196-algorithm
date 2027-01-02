# Temporal-six pal trailing-zero FG half-ray: exact empty product

This is a scoped negative for a **temporal period6 fixed half-ray** of the pal trailing-zero coalescent CA, imposing palindrome carry tapes C and D at each phase. The intended finite-seed criterion below is exact, including advancing true center. It does not exclude nonperiodic rays, other temporal periods, nonpal C, or intervening nonpal repair phases.

## Exact coalescent CA
Let P be an actual palindrome of width d and leading/units8, M=10P. Suppose ordinary first reverse-add is F, N1=11P has width d+1 and leading9, units8 (guaranteed if first multiplication incoming carry at the high endpoint is1). Then next actual clock is G. Write p_i for P digits outside zero. In the full d+1-digit N1,
  t_i=p_i+p_(i-1), C_i=floor((t_i+C_(i-1))/10),
  n_i=t_i+C_(i-1)-10C_i.
Here i=0..d, C_(-1)=0, C_d=0. If first carry tape C is palindrome, raw symmetric digit sums U_i=n_i+n_(d-i) reduce to
  U_i=2t_i-20C_i+C_(i-1)+C_(i+1), taking C_(d+1)=0.
Both left and right carry recurrences must hold for C since t symmetric; this checks palindrome C without assuming away raw9 runs.

Let D_i=floor((U_i+D_(i-1))/10), initial0, final1 (actual G). If D palindrome, both directional D recurrences hold. Then Q_i=U_i-9D_i are literal digits0..9 of a palindrome Q of width d+1 with endpoints8. The actual grown numeral B2 has polynomial digits U_i+D_(i-1)-10D_i (extra leading1), i.e. evaluated polynomial B2=Q+(z-1)D at z=10. Since Q and D are reciprocal of degree d, reversing in width d+2 gives R(B2)=10Q-9D. Thus B2+R(B2)=11Q=F(10Q), and full raw equality to 10Q by summing the polynomial with its reflection. All three actual states M,N1,B2 nonpalindrome by their unequal outer digits 8/0,9/8,1/7. So an indefinitely closed pal-Q macro from any finite seed would prove a decimal Lychrel.

## Temporal-six fixed half-ray product
Seek six lower-half digit rays P^t (t modulo6) with p_i^(t+1)=Q_i^t. The spatial state before column i holds six values of p_(i-1), C_(i-1), C_i, D_(i-1), D_i. Choose the six C_(i+1) bits. The exact recurrence for each temporal phase is
  p_i^(t+1)=2p_i^t+2p_(i-1)^t-20 C_i^t+C_(i-1)^t+C_(i+1)^t-9D_i^t.
Going around six phases gives 63 p_i^0 = minus the exact weighted sum of the six inhomogeneous terms. Thus p_i^0 is uniquely determined (and must be an integer digit); all remaining five digits follow. The verifier also independently enumerates all ten possible p_i^0 instead of using this linear solve and compares every edge. For each digit vector require both original directional C recurrences, 0<=U_i<=18, both D recurrences, and actual temporal output equality. Enumerate all six D_(i+1) bits. This is an exact spatial graph independent of width.

At the real head every phase has p0=8,C0=0,C1=1,D0=1, and predecessor carries/digits zero. The head U0=17 confirms this. All64 choices of the next D bits are included.

## True center and cofinal width condition
Suppose the seed P^0 has even width2m (there is no loss choosing even parity for an indefinitely growing temporal6 chain: a later odd seed becomes even, relabel its phase). At prospective spatial index i=m+j, the even quotient phase t=2j mod6 has true center multiplication column t_center=2 p_(i-1)^t. Require its C_i^t from that sum and Cprev, its symmetric U_center=4 p_prev-20 C_i+2 Cprev, its true D_i using Dprev, and actual center output U_center-9D_i=p_i^(t+1). This ensures the even-width P truncation maps to the prescribed odd-width center digit.

For the following odd quotient phase t+1, the two middle multiplication columns are equal, and carry-pal requires C_i=C_(i+1), D_i=D_(i+1). Impose these on the same spatial edge for that phase. Its next Q has even width and mirrored middle digits. These two conditions ensure true center closure for both successive actual macros; after passing them, increase spatial index and phase t by2. After six macros t returns and true quotient width has grown6 (center moves3). Therefore a spatial ray with arbitrary finite head prefix, followed by an infinite path through these cyclic center-labeled edges, would construct a finite starting palindrome P of width2m and an actual all-time safe orbit using the exact coalescent macro; no unbounded initial seed is assumed.

## Exact result
The verifier generates all free-prefix states and edges from the 64 heads, checks the linear temporal solve against direct digit enumeration, and computes the center accept masks on every edge. It returns:
  heads 64
  reachable free spatial states 576
  edges 512
  center edges at phases 0,2,4 respectively [0,0,0]
  free topological processed 576
  max free path depth 1 after head
Thus no prospective finite seed can activate even its first true center step in this particular product; indeed no infinite free temporal6 half-ray exists. No larger period or cap search is included. This is unrelated to finite nonperiodic pal relay / repair successes, which remain open for renewal. No Lean verification is claimed.