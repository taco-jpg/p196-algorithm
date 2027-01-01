# Singleton-ended binary payload: doubled rank persists for four protected clocks

An exact finite all-parameter family, extending non-disjoint-stride-borrow-doubling.md. This is not an all-time recurrence, and no Lean proof is claimed.

## Arbitrary payload and genuine first two clocks

Fix even p=2h≥4, Q=10^p, R=Q². Let V be an arbitrary base-Q binary palindrome of even block length m≥4, with leading and trailing active runs of length exactly one (its two outer bits on each side are 10 and 01 respectively). Thus V≡0 modulo Q+1.

Choose U to be the upper half of V with the lower m/2 blocks set to zero. Then the fixed-width block reversal U* satisfies U+U*=V with disjoint support. The highest block of U is one, the lowest is zero. Let

    Δ = 2·4^(h−1)·5^(h−1)·8,
    K0 = 11Δ,
    Δ + rev_p(Δ) = 11Q/10.

The source is the literal integer N0=(Q−1)(H0+1), H0=Δ U. The exact stride-borrow formula proved in the companion rank-doubling note applies at the true widths:

    rev((Q−1)(H+1))
      = (Q−1)(10^len(H) − rev(H)) + 99 W,

where W is the reversed actual borrow-bit word.

Since all digits of Δ are positive, borrow starts at the first digit of each active block run in U and persists through those whole blocks, clearing at the next zero block (or high tail); the lowest block is zero. The highest product digit is the first digit of Δ, nonzero. Consequently 99W/(Q−1)=(11Q/10) U*. Direct original arithmetic gives

    N1=(Q−1)(H1+1),  H1=Q^m+Δ V.

This is the true digit word leading 1 followed by m whole blocks, each either Δ or 0. At H1 the initial low singleton Δ starts no borrow (the low p positions are complemented directly), and all later Δ runs start after zero and borrow through complete blocks. The final high singleton clears its borrow at the partial leading digit 1, since units(Δ)=8; the highest product digit is 1. Thus its true stride correction is 99W/(Q−1)=11Q(V−Q^(m−1)). Its ordinary reversal is 10 rev_p(Δ) V+1. Combining gives exactly

    N2=(Q−1)K0 V.

As V is palindromic with an even number of block positions, Q+1 divides V, so N2 is divisible R−1. This uses an arbitrary binary payload, not an assumed repeating cap.

## Exact same-payload coefficient map

For the same V, consider N=(Q−1)K V, with

    K=cQ+T, 1≤c≤9, 0<T<Q, T+c<Q, t=units(T)>c.

The quotient for the old rank is H=KV−1. Its entire literal base-Q block normalization is:
- low block T−1 (since the low active bit is one);
- for each subsequent index i, block T v_i+c v_(i−1), where v_i is the bit of V indexed from the least-significant position;
- top partial digit c.

All these blocks are valid because T+c<Q, and T−1≥0. The true width of H is mp+1. Let

    Z = sum_{i=0}^{m−2} v_i v_(i+1) Q^i,
    τ = rev_p(T), J = rev_p(T+c) − τ − c Q/10.

By reversing the literal blocks, using V's palindrome property to reflect the predecessor bit as the next bit and noting that reversing T−1 changes the reversed place by −Q/10, one obtains exactly

    rev(H) = (10τ+c)V + 10J Z − Q^m.

Here is the exact borrow correction (including outer singleton gates). Because t>c, the initial low singleton T−1 followed by marker block c gives no borrow. Every later active run starts from a zero block or a marker c; its units start the borrow (t>c), and remaining positions retain it. A singleton run clears immediately at the following marker since t−c−1≥0. For a longer run, its first full block is T, subsequent full blocks T+c. Let j be the number of decimal carry bits in the ordinary addition T+c, starting at the units position (j=0 if no carry). The first transition T→T+c clears its first j incoming borrow bits, then resumes the borrow at the incremented digit, through all subsequent equal T+c blocks. At the next marker c, exactly j initial borrow bits persist before the first positive incremented digit clears the borrow. This description follows directly from the carry normalization: the low digit drops by 10−c if a carry starts, the intermediate 9 digits become0, and the next digit increases by1. In particular the missing j bits and extra j bits occur in the same block residues. The top singleton clears at partial c because t−c−1≥0, and all higher product digits have no borrow, ensuring the true product width mp+p+1.

Relative to a borrow of all active blocks except the initial low singleton, a longer run starting at low block i, length k, removes the first j borrow bits at block i+1 and inserts them at block i+k. Their reversed weighted difference is a factor of the geometric block sum over the reflected adjacent pairs in that run. More explicitly for each affected within-block position e=0,...,j−1, the difference in W is

    −10^(p−1−e) Q^(m−i−k) (Q^(k−1)−1).

Multiplying by 99/(Q−1) and summing the reflected runs gives exactly 10J Z, since

    J = −99 sum_{e=0}^{j−1} 10^(p−2−e).

The aligned borrow contribution is 11Q(V−Q^(m−1)). Therefore the actual correction is

    99W/(Q−1) = 11Q V − 11Q^m + 10J Z.

It is integral, and the adjacency terms cancel in the quotient update:

    H' = 10^(mp+1)+H−rev(H)+99W/(Q−1)
       = (11Q+K−rev_(p+1)(K)) V −1.

In other words the actual ordinary reverse-and-add is

    F((Q−1)K V) = (Q−1) K' V,
    K' = 11Q + K − rev_(p+1)(K).

Both the old factor Q−1 and the new factor Q²−1 remain genuine. This is an exact arbitrary-payload return law, though its gate is not invariant forever.

## Two further genuine protected clocks and all-time gap

The explicit K0=11Δ has leading digit2, units8. For h=2 it is 27038; for h≥3 its word is 26·8^(h−3)·9·0·1^(h−2)·38 (ordinary adjacent addition by 11). Hence t>c, T+c<Q. The first coefficient K1=11Q+K0−rev(K0) begins53 and ends66 for h=2, or76 for h≥3. To see its first two digits, subtract the leading two digits of the reverse (83) from 27 or26 and add110; for h=2 the lower remainder borrows once and for h≥3 it does not (the next high digit is 9 or8 versus1). Its low two digits are 38 minus72 or62 modulo100. Thus c=5,t=6 and the gate still holds. The second coefficient K2 begins97 for h=2, or96 for h≥3, and ends31 or41 respectively (subtract reverse-prefix 35 from 66 or76). In the leading subtraction, the reverse starts66 or67, and the lower remainder does not borrow: for h≥3 the third high digit7 is larger than the third reversed digit (1 or2), while for h=2 the explicit numeral checks it. So K2 has c=9,t=1, **outside the proved gate**.

Exactly four actual clocks are protected:

    N0 → N1 → N2=(Q−1)K0 V → N3=(Q−1)K1 V → N4=(Q−1)K2 V.

All N2,N3,N4 are divisible Q²−1. We have not established a regenerative continuation at K2.

## All five literal rows are nonpalindromic

- N0 has leading digit2 and units9 by its true borrow walk.
- N1 has leading two digits12 and final two digits41 (complement of the last Δ ending58), unequal under reversal.
- For K=K0,K1,K2, the isolated outer block of V ensures that the leading p+1-digit prefix of N=(Q−1)K V is the high prefix of the single product (Q−1)K, with at most nine added to that product's far low end from all other higher-order placements: after dividing by Q^(m−1), the lower V terms contribute less than (Q−1)K/(Q²−Q)=K/Q<10. Since T≥10 in each case, the low residue Q−T has room and this addition cannot carry across a full p-digit block. In particular the leading p+1-digit prefix is the prefix of K−c−1, and the low p digits equal −K modulo Q because all higher bits begin at index≥2. This also checks canonical width mp+p+1.
  - K0: leading h digits (unchanged by subtracting c+1=3) are 27 for h2 or 26·8^(h−3)·9 for h≥3. The reversed final h digits of −K0 are 26·8^(h−2). These differ.
  - K1: first digit5 while the actual last digit is 4.
  - K2: first two digits are 97 or96 (subtracting c+1=10 does not change them), while the reversed final two from −K2 are 96 or95. These differ.

All arithmetic is original integer reversal, with explicit true width and terminal guards. The companion JS checks all symmetric payload halves of lengths2…7 with the required outer singleton, for p∈{4,6,8,10,14,20}, 378 representative cases, 1512 true transitions, 1890 nonpalindromic rows, and exact borrow/reversal identities at 207222 columns. These diagnostics supplement the above arbitrary-width proof; no new rank-recurrence claim is made.
