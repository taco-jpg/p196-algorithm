# Gauge-changing moving-cut extension and two-cell consecutive-flat obstruction

Status: PAPER proof and exact local integer witnesses, not compiler checked. Follow-up to README.md. The equal-port hypothesis there is now deliberately relaxed. The stronger two-cell obstruction below is independent of equal ports and permits complete reassignment of which coefficients are deleted at every clock.

## 1. Exact gauge composition at non-nine separators

For a retained non-nine source coefficient q, set c=0 for q<=8, c=1 for q>=10, d=q-10c, z=d+c=q-9c. Its ordinary outgoing low carry and outgoing high carry are both c, independently of incoming carries. Its low/high emitted digits are d+a and d+b where a,b are the low/high incoming carries from the adjacent cells.

In particular between consecutive non-nine auxiliary cells q_L and q_R, put a=c_L, b=c_R. Inserting a block W at the cut, feed the block true low-in a and high-in b. Compute its real outgoing high-to-left c and low-to-right e by ordinary carries through W (they need NOT equal b and a). Then left retained high digit changes L -> L+c-b and right retained low digit changes R -> R+e-a. Their other emitted digits are unchanged. The real exterior overflow and genuine terminal stay unchanged since the retained non-nine neighbors reset the two carries. This is a physical normalization, not a fictitious port assignment.

On F the two affected retained coefficient values change by c-b and e-a; insert the actual block sums X_j+Y_j between them. If adjacent cuts are occupied, both effects add on the shared retained cell (one on each incoming digit). On G the entire effect is localized to the one auxiliary cross-coefficient C=R+L: replace it by [X_1+L+c-b, X_2+Y_1, ..., R+e-a+Y_s]. Each cut has its own such splice, even adjacent occupied cuts. Coefficient deletion may retain any equal C from the splice and split at that location. When every W symbol also differs from 9 the G formula simplifies to the nearest-neighbor law
   C=z_L+z_R -> [z_L+z_1, z_1+z_2, ..., z_s+z_R].
No equality of old and new cut ports is needed. At 9 separators use the exact transmitting carry recurrence instead; the independent-reset claim does not apply across an unbounded nine run.

An explicit general gauge relation on retained flat cells: writing the port differences as (A_i,B_i) = (lift low carry - aux low carry, lift high carry - aux high carry), equality of emitted pair sums forces
   A_i+B_(i+1)=0,  A_(i+1)+B_i=0,
since their difference is 10 times another integer and the first sum is in [-2,2]. The transfer is (A,B)->(-B,-A). Equality of individual digits instead forces all four differences zero. On a common retained non-nine cell B_i=A_(i+1)=0; on a 9 cell both ports transmit, so a nonzero F-invisible gauge on a common interval of >=2 contiguous retained cells is possible only on an all-nine interval with opposite-port swap. The corresponding G interior cross-coefficient equality forces A_i+B_i=0 and A_(i+1)+B_(i-1)=0. These equations are necessary and sufficient for equality of the indicated coefficient when actual carries are already supplied; they do not supply those carries.

## 2. Actual one-cell G shield, impossible in equal-port model

At an auxiliary G-palindrome clock every q is 0 or 11 (known step_palindrome_iff). At a non-nine cut, z_L=2a,z_R=2b. Insert one non-nine q=10c+d with z=d+c. The two new G coefficients are z+2a,z+2b. Retain C=2(a+b) iff z=2a or z=2b. The only possible inserted values are q=0,2,11. The q=0/11 cases preserve palindrome; q=2 can shield at any cut with a or b=1. Its next excess coefficient is exactly 4. In particular q=2 can yield two digit-mismatched pairs even though one of their coefficients is retained. This is why testing only retained coefficient equality does not imply digit-faithful projection.

Actual even auxiliary n=22200999, q=[11,11,11,0], gives 122101221 (pal), q'=[2,4,4,2], true odd center 0. At cut k=2 insert q=2, changing ports. Actual lift n=2202009299, q=[11,11,2,11,0], gives 12131011321 (nonpal), q'=[2,4,4,4,2], true odd center 0. Delete one interior 4. The next ordinary F outputs of both are palindromic; no infinite claim.

## 3. Actual two-cell F transfer

Take a carry-free F auxiliary clock with strict interior cut between low q_L=u<=8 and q_R=v<=8, with no adjacent 9 (for example all auxiliary q<=4). Insert [10+u, w] with 0<=w<=8. Its first high symbol changes the outgoing high carry at the left cut, its second low symbol resets the low carry. The actual local F coefficient window is
   [2u+1, 2u, 2w+1, 2v].
Delete the two odd coefficients; the original [2u,2v] is retained, with 2u now supplied by the high insertion. Marker responsibility has moved across the retained coefficient: the two excess cells are at successive cuts surrounding 2u. Reflecting the construction gives the analogous right transfer.

Actual auxiliary 10000020, q=[1,2,0,0] -> 12000021 (pal), q'=[2,4,0,0]. Actual lift 103000005920, q=[1,2,12,5,0,0] -> 132500006221 (nonpal), q'=[2,5,4,11,0,0]. Delete 5,11. At the next F, auxiliary q''=[4,8,0,0], lift q''=[4,10,9,2,1,0], so projection fails despite the lift remaining nonpal. This is a genuine moving-cut transfer, not a return.

## 4. Theorem: M=2 cannot shield two consecutive auxiliary F-palindromes

Model: At each of three successive physical states the full auxiliary folded coefficient sequence, including its head and genuine center, is obtained from the lifted one by deleting exactly two STRICT interior paired coefficients, in order. No port-loop condition, fixed cut, or digit-faithful projection is assumed. The two clocks in question are actual F for both (required by equal width gap at all three states). Suppose both auxiliary outputs are palindromes. Then at least one lifted output is a palindrome.

Proof. In the auxiliary source all coefficients are <=4: the first F output is carry-free with folded coefficients doubled (and genuine odd center doubled); its own F-palindrome successor requires these <=9. Thus all retained paired coefficients and center are non-nine, and have zero carries. At the second source they are <=8, also non-nine. The two deleted source coefficients are the only possible high symbols or 9s in the lift. A nonpal F output has an odd folded coefficient: for a paired cell the two digits have equal parity iff the two incoming carries agree, and then differing outgoing carries would give a digit difference of magnitude 10, impossible. Conversely an odd sum is a mismatch. All auxiliary output coefficients are even, so every odd lifted coefficient must be deleted. Head or terminal boundary violations only make the required projection impossible.

If both deleted source symbols are <=9, no carry occurs anywhere and the first lift output is palindromic. Otherwise at least one is high (>=10).

Case both high. If adjacent, the two high cells and their two adjacent retained low cells each output an odd sum (each receives exactly one carry from a high neighbor): four odds, impossible. If separated by >=2 retained low cells, each high cell produces two distinct odd adjacent low sums: again four. If separated by exactly one retained low Q, let the exterior low neighbors be U,V, with inserted H1,H2. The only two odd outputs are at U,V; after deleting them the retained local triple must be
   [2H1-20, 2Q+2, 2H2-20] = [2U,2Q,2V],
contradiction at Q. The rest of the output was unchanged and both odd deletions forced, so no reanchoring can alter this equality.

Case exactly one high H, other marker w<=9. If w=9 adjacent to H, the nine transmits one carry and not the reflected one; its output is odd 9, and the two outside neighboring low cells are also odd. Three odds, impossible.

If w is adjacent to H and <=8, the two odd outputs are exactly the two sides of the high image. For order [H,w] the preceding local window is [2U+1,2H-20,2w+1,2V]. Projection forces H=10+U. After deleting the two odds the new markers surround the retained Q=2U with values A=Q+1 and B=2w+1. Here A<=9. If B<=9, the second lift F output is palindrome. If B>=10, on the second F the low A, retained Q and high B are separated as [A,Q,B]. Both Q and the next retained low V'=2V emit odd coefficients, which must be deleted. The low A emits 2A, the high B emits 2B-20, and all other retained values are unchanged; the required second projection forces 2A=2Q. Contradiction since A=Q+1. The mirrored order is identical.

If w is not adjacent to H, the only odd coefficients are the two retained low neighbors of H (the other marker emits the even 2w, also when w=9 since separated by a resetting retained low). Both odd deletions are forced. They become the next two deleted markers with values 2U+1,2V+1, each <=9 because U,V<=4. Thus the second lift source has no high coefficient, so the second lift F output is palindromic. This does not require matching the intervening retained sequence; any successful first projection has precisely these two deletions.

These cases exhaust the source deletion configurations. Strictly interior cuts ensure a retained paired cell on both sides of each inserted interval; the retained low terminal also resets the carry through the true center, so no artificial terminal exception is used. QED.

Corollary: Every auxiliary G-palindrome output has digits in {0,1,2} (known 0/11 carry formula). Its next two reverse-add clocks are necessarily F-palindromic: first double the palindrome without carry, giving digits <=4, then double again without carry, giving digits <=8. Therefore an all-time two-extra-cell synchronized deletion lift, even with gauge changes and a nonzero mod9 shield against simultaneous G-palindromes, cannot suppress all visits in each such triple. If the auxiliary has infinitely many G-palindrome outputs, this model forces infinitely many palindromes in its lift. This is not a general impossibility for larger marker collections or unsynchronized calendars.

## 5. Scope and remaining gate

The exact gauge composition is a genuine new mechanism relative to the equal-port obstruction. It allows actual local carry changes and marker transfers, including hidden mismatches in retained pairs. The remaining construction must allow at least three excess cells or a changing width gap if it aims to survive arbitrary repeated G-palindrome triples. The two-cell residue shield in README.md remains correct without equal port loops (uses only coefficient deletion and original arithmetic). No genuine all-time auxiliary/marked lift has been found. The local verification script reproduces the concrete examples and limited small-instance falsification tests; the theorem above is an algebraic argument, not inferred from those tests. No Lean compilation, axiom audit, or existence result is claimed.
