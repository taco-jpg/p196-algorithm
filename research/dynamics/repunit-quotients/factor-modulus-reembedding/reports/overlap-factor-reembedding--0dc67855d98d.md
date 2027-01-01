# Same-folded repunit-factor reembedding
Scope: exact algebraic finite continuation, not a regenerative Lychrel proof.

Let (R) be ordinary decimal reversal (leading zeros discarded), (F(n)=n+R(n)). For a length-(L) numeral take its mirrored digit sums, including the unpaired center digit if odd. These determine (F) exactly.

## General selector

For (r\ge1), let (M=10^r-1); group digit positions (LSD index 0) by their residues (j\bmod r). Mirror swaps residues (j,j^*=(L-1-j)\bmod r). A raw mirrored digit sum (q) allows the digit in either residue to range over the integer interval ([\max(0,q-9),\min(9,q)]), with the complementary digit fixed. At the leading position impose digit at least one. Thus for each distinct residue pair, its total (T_j=t_j+t_{j^*}) is fixed and (t_j) has an exact integer interval obtained by summing the independent intervals. Self-mirrored residues have fixed total; the actual unpaired center is fixed too.

Let (k=\lceil L/r\rceil). A representative is divisible by (M) iff there exist cyclic carries (c_{-1}=c_{r-1},0\le c_j\le k) satisfying (t_j=10c_j-c_{j-1}) and the above residue pair constraints. Indeed multiplying by (10^j) and summing telescopes to (c_{r-1}M). Conversely if (\sum t_j10^j=K M), start with (c_{-1}=K) and successively divide (t_j+c_{j-1}) by 10 (integrality follows by the running congruence). The final carry is (K); all carries bounded by (k). Once (t_j) chosen, distribute integer excess greedily across each independent mirrored digit pair, giving an actual same-width representative and exactly the same next numeral. The supplied DP joins the 4-variable constraints on the cyclic mirror ladder, with exact frontier projection and optional reconstructed representative. Tested against exhaustive digit-split witnesses for 2,287 small (n,r) pairs, zero mismatches.

If also reversal divisible and (k\le9), reversing residue columns shows (99C\equiv0\pmod M) for the reversed carry digits (C). Hence carry digits have period 1 for odd (r), period dividing 2 for even (r). This follows from (\gcd(M,99)=9) for odd (r), 99 for even (r), and decimal repunit or two-digit block expansion. The one-side selector is less restrictive and finds a longer coalescent continuation.

## All-parameter continuation after factor overlap

Set (P=10^m,m\ge3,Q=100P-1). The previously verified seven-step factor macro starts ((15P-4)(10P-1)) and ends (N_7=(176P-66)Q). Then
- (N_8=83600P^2+35464P-363).
- (N_9=157300P^2-28083P+275).
- (N_{10}=729300P^2+691097P-6974).

Define (M_7=(740P+410)Q\), (M_8=(903P+34)Q\), (M_9=(1310P+7105)Q\). Then (F(M_i)=F(N_i)=N_{i+1}) for (i=7,8,9), at the same actual length. This is an original arithmetic identity, not merely equal quotients.

For an elementary all-parameter proof, use the following digit words (juxtaposition is concatenation, (d^j) means (j) repeats of digit (d)). The exact displayed words hold for every (m\ge3), eliminating all carry ambiguity under reversal:
- (N_7=175\,9^{m-2}\,3224\,0^{m-2}\,66);
- (N_8=836\,0^{m-3}\,35463\,9^{m-3}\,637);
- (N_9=1572\,9^{m-3}\,71917\,0^{m-3}\,275);
- (M_7=74\,0^{m-2}\,4025\,9^{m-2}\,590);
- (M_8=903\,0^{m-2}\,2496\,9^{m-2}\,66);
- (M_9=131\,0^{m-3}\,70918\,9^{m-3}\,2895).
Reversing these words and summing gives the stated polynomials and identical successors. Endpoints of all six words differ (or the last digit is zero), hence all are nonpalindromic. Direct literal check from original (N_0) at (m=3..40): 114 same-next identities, including noncanonical factors after their literal disappearance. Further factor redecompositions may exist, no all-time closed family established.
