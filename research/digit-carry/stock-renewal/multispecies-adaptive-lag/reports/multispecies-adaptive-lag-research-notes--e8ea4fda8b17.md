# Multispecies adaptive lag / signed-contact ledger (2027-01-01)

**Scope:** exact variable-length eight-clock physical relay and adaptive internal resegmentation, not an all-time existence proof. Independent of the failed t18 gate and q8/q10 alias lane. No horizon search or fixed-width cap grid was used. The local Python replays below use the original integer operation. The Lean file is an uncompiled arithmetic-core draft; a complete formalization of the physical relay is not claimed.

## 1. Arbitrary nonuniform graph-walk sources

Use low-to-high base-100 blocks, k even. Let x_i lie in {-1,0,1,2,5,6,7,8}, a_i=1[x_i>=5], x_0=0, x_i+x_(k-1-i)=7 and a_i+a_(k-1-i)=1. Consecutive pairs (Dx,Da) are (0,0) or (s*m,s) with s=+/-1 and m=6,7,8. Thus plateaus can have arbitrary lengths. Require a fall and j=first rise>=2. The restricted two-amplitude version uses x in {-1,0,7,8}, m=7,8 and permits j=1.

On the first half choose d_i=x_i+1 if x_i>=0, otherwise -9. Reflect by d_(k-1-i)=-d_i. Put sigma_i=1[d_i<0]; then x_i=d_i+9*sigma_i-1. Choose each first-half block with units minus tens=d_i, e.g. 10*max(-d_i,0)+max(d_i,0). Choose B_0=89 (d_0=1) and B_(k-1-i)=99-B_i. In particular the true top block is 10 and the seed is positive, even-width, nonpalindromic. The reflection rule is physical digit complementation, not an assumption about a padded reversed integer.

Write N_t for the t-th original reverse-add iterate. G means growth by one decimal digit; F means no growth. Every admissible tape above has calendar GFFFGFGF, and N_0,...,N_8 are nonpalindromic.

### First growth and three flats

The initial raw digit pair in block i is (9+d_i,9-d_i), because the reflected block is 99-B_i. Its outgoing block carry is sigma_i, regardless of the incoming bit. The resulting N_1 digits, with sigma_-1=0, are
    L_i=x_i+sigma_i+sigma_(i-1),
    H_i=9-x_i-2*sigma_i,
followed by the genuine leading 1. All L,H lie in [0,9]. Reflection of this odd-width row gives raw odd sums 9, even internal sums 9+Dx_i, and both endpoint sums 1.

For an odd-width raw tape with endpoints e, odd sums 9 and internal even sums 9+Dv_i, let b_i be its outgoing block carry. If v has a nonzero rise, the corresponding carry is 1; if it falls, 0; on a plateau the carry propagates. When b_0=0 and e+b_last<=9, the normalized output is
    L_0=e, L_i=9+Dv_i+b_(i-1)-10*b_i (i>=1),
    H_i=9*(1-b_i), leading=e+b_last.
If b_i+b_(k-1-i)=1 and v has constant mirror sum, the next raw tape again has odd sums 9, internal even sums 9+D(2v-11b), and endpoint sums 2e+1 when b_last=1.

For the first two flats v=x and v=2x-11a, b=a, because 2m-11 is positive for m=6,7,8. Endpoints e=1 then 3. For the third flat v=4x-33a, e=7 and all nonzero signs reverse, since 4m-33 is negative for all three m. Consequently
    b_i=1-a_i-u_i,   u_i=1[i<j].
The third flat has leading 7. Since the tape has a fall, some a_i=0 occurs after the first rise; its odd digit is 0 while the reflected odd digit is 9. Thus N_4 is not a palindrome. N_1,N_2,N_3 have distinct endpoints (0/1, 1/2, 3/4).

### Fifth physical clock: adaptive segmentation, three amplitudes

Define delta_i=8 Dx_i-55 Da_i. On an edge the possibilities are:
    amplitude m    delta on a rise    delta on a fall
         6               -7                 +7
         7               +1                 -1
         8               +9                 -9
and delta=0 on plateaus. In particular the sign of delta is not simply the sign of Da.

Reflecting the explicit N_4 digits yields endpoint raw sums 14; outside the central interval the raw odd sums are 18 and the interior even sums are 18. For j<=i<k-j raw odd sums are 9. The raw even sum is 9+delta_i in the strict interior, and 8+delta_i at i=j,k-j. The same delta occurs at the two boundary edges by reflection. These are ordinary digit sums in [0,18].

For j<=i<k-j set the **virtual** c_(j-1)=0 and
    c_i=1 if delta_i>0; 0 if delta_i<0; c_(i-1) if delta_i=0.
(The real carry into block j is 1, canceled by the -1 correction to its even raw sum.) Thus N_5 has the exact base-100 blocks
    94, 99^(j-1),
    (99+delta_i+c_(i-1)-100*c_i) for i=j,...,k-j-1,
    88+delta_j+c_(k-j-1),
    99^(j-1), 15.
All values are valid blocks. At the final boundary the raw odd sum 18 forces outgoing carry 1 regardless of the incoming bit. The genuine new leading block is 15, low digit 4. This is already an adaptive segmentation: the carry wall locations are selected by delta, and repeated signs on distinct original edges merge the original plateaus into one carry region.

### Sixth through eighth clocks: actual width and endpoints

Reflect the N_5 blocks at the new block axis i -> k-i. In the strict central interval j<i<k-j, the next raw pair (u_i,v_i) is exactly
    u_i=18+delta_i+c_(i-1)-10*c_i-9*c_(k-i),
    v_i=18+delta_i+c_(k-i-1)-9*c_i-10*c_(k-i).
For delta=0 both equal 18-9(c_i+c_(k-i)), hence one of 0,9,18. For delta!=0 put s=1[delta>0]; both c_i,c_(k-i) equal s, so the two raw sums are 18+delta-19s plus their respective incoming carry bits. Their difference is at most 1. Thus the two physical carries can be matched or split depending on actual adjacent edges, not on a fixed calendar scan.

For j>=2, the raw outer pair on N_5 is (5,14) and its reflected pair (14,5); all intervening outer plateau pairs are (18,18). Thus N_6 has low block 45, top block 65, block 1 equal 99, block k-1 equal 98 or 99. It has even width 2k+2 and is safe (endpoint digits 5/6).

N_6 has raw outer pair (11,9), reflected (9,11), and grows to N_7. The genuine low block is 01, high old block 20, with new leading 1. The outer second digits are 0 and 2, so N_7 is safe. Its first four reflected raw sums are 2,2,9,p with p=17 or 18. The next clock is flat, and the low second digit is 2 while the high second digit is 3: the high copy of raw 9 receives a carry forced by p>=17. Thus N_8 is safe.

The j=1 case is covered separately for m=7,8 in verify.py: if the first-rise amplitude is 7, N_7 has first odd raw sum 10, forcing final carry into the high endpoint of N_8, whereas if the amplitude is 8, its first raw sums are 2,2,6,13, so the two copies of the 6 give distinct third digits. This is not an assertion about j=1 for arbitrary m=6,7,8.

## 2. Restricted two-amplitude lane: exact adaptive edge-cluster ledger

In the restricted graph define epsilon_i=Dx_i-7 Da_i (0 on amplitude-7 edges, +/-1 on amplitude-8 edges), f=epsilon_j in {0,1}. The N_5 central block becomes 99*(1-a_i)+8*epsilon_i, and its right contact block 89+8f.

After the sixth clock, the strict central N_6 raw pairs for the seventh clock become equal:
    r_i = 9 - 8 Da_i + 16 epsilon_i in {1,9,17}.
Here r=1 or 17 resets both physical carries to 0 or 1, respectively, and r=9 propagates them. Repeated signs on consecutive original edges can arise precisely because of the amplitude change. They cause genuine coalescence of carry regions, with nonuniform gaps. The exact outer contact formulas (including j=1) are in verify.py.

For general even-to-odd growth, denote old raw pairs (u_i,v_i), carry after the low digit t_i, outgoing block carry b_i, and reflected index R_i=k-i. Then
    p_i=u_i+v_i+t_i+t_Ri-10*(b_i+b_Ri)
    w_i=u_i-10*t_i+b_Ri
    E_i=b_i+b_Ri-t_i-t_Ri.
Direct physical digit normalization and the shifted reflection axis give
    q_(2i+1)=p_i,
    q_(2i)=p_(i-1)+w_i-w_(i-1)+11 E_(i-1).
These are exact integer identities, not congruences. They hold on all interior positions and include the finite contact terms. At the actual seventh clock q_0=q_last=2; the only possible nonzero E is at the two boundary contacts j,k-j, equal to (1-f)*(1-b_(k-j-1)). In particular first-rise amplitude 8 removes this contact ledger exactly.

On strict central equal-pair positions the new (p,w) species are
    edge r=1                  (2,1)
    edge r=17                (16,8)
    plateau (b,b_R)=(0,0)    (18,9)
    plateau (b,b_R)=(0,1)    (9,10)
    plateau (b,b_R)=(1,0)    (9,-1)
    plateau (b,b_R)=(1,1)    (0,0).
This is an actual six-species lag code with split/rejoined carry regions.

At the next flat step, write t',b' for the physical internal/outgoing carries. The new exact raw ledger is
    p'=2p+t'+t'_R-10(b'+b'_R)
    w'=2w-10t'+b'_R
    E'=2E+b'+b'_R-t'-t'_R.
In strict interior positions whose two neighbors are also central, define s=1[r=17] on edges. For r=1 or 17, the new outgoing carry is s. Its internal carry equals s when its preceding neighbor is an adjacent equal-sign edge; otherwise it is 1-s. This follows from the six-species table: before an edge, the preceding gap gives raw even sums 10 or 11 when s=0 and 7 or 8 when s=1; a preceding edge gives 2/16 on a repeated sign and 9 on a changed sign, with the known incoming bit. Reflection supplies the identical rule at the other side. Plateaus have zero fresh contact debt. Therefore the fresh ledger at an edge is
    b'+b'_R-t'-t'_R = (2s-1) *
        (1[r_(i-1)!=r_i]+1[r_(i+1)!=r_i]).
Only the ends of contiguous same-sign edge clusters contribute. A complete isolated cluster has total +2 or -2; opposite-sign complete clusters cancel exactly under summation. This applies to arbitrary lengths/gaps where the stated interior hypotheses hold. The original bounded four-vertex path also bounds a same-sign edge sequence (ignoring plateaus) by three edges: sign 17 moves along -1 -> 7 -> 0 -> 8, sign 1 the reverse. Hence merely trying to elongate a same-sign edge cluster in this particular alphabet cannot supply an unbounded renewal mechanism.

The summed ledger can be absorbed into a new signed derivative coordinate by adding 11 times its cumulative sum to w'. This does not itself prove that the resulting baseline alphabet and edge graph regenerate at future clocks. The next species depend on both cluster endpoints and carries; no induction preserving the entire physical renewal class has been established.

## 3. Reproduction / exact status

Run from this directory:
    python verify.py
    python verify_three_amplitude.py

Actual local output:
    verify.py: 2775 cases, 2273 multilevel, 1627 adaptive merges,
               22200 original transitions, 24975 safe rows.
    verify_three_amplitude.py: 4353 cases, 2285 with all three amplitudes,
               34824 original transitions, 39177 safe rows.
Both use deterministic graph walks and long nonuniform plateaus; the cases of the two tests can overlap. The symbolic derivations above, not the number of checked cases, justify the parametric finite-clock assertions.

Example all-three-amplitude tape:
    x=[0,0,6,-1,7,0,8,1,7,7]
    N_0=10989209910890070189
    N_8=23091506777777759528922.
The positive finite source has eight certified-safe clocks only, and is NOT claimed to be Lychrel.

ContactLedger.lean contains draft exact integer algebra and local contact tables with no sorry/admit/native_decide. No Lean executable was available in the local environment, so the file has not been compiled and is not a checked formal proof. There is no all-time closure, bounded-root arbitrary-depth family, or proof of existence. No scheduled tasks were created or modified.
