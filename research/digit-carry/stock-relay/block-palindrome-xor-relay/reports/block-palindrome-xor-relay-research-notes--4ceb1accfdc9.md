# Decimal block-pal binary XOR relay (scoped)

For any finite binary palindrome u=(u_0,...,u_(m-1)) with u0=1 and at least one adjacent11, and b,c decimal digits with p=b+c in 0..4, let n have units-first triples [1+5u_j,b,c] for j=0..m-1 and literal extra leading1. The tape need not be periodic. Put u_-1=u_m=0, v_j=u_j XOR u_(j-1), w_j=u_j AND u_(j-1), o_j=v_j+w_j=OR. Both v,w are palindromes of length m+1 with v0=vm=1 and w0=wm=0.

The first true reverse-add clock is flat. At the first position of each triple the reflected pair sum is 2+5(u_j+u_(j-1)), including both true boundaries with leading1. Incoming carry is zero, digit 2+5v_j, outgoing carry w_j. Other two mirrored sums are both p, so their digits are p+w_j,p with zero outgoing carry. True leading digit7, no growth. This state is nonpalindromic because an adjacent11 has w_j=1, forcing asymmetric second and third lanes.

The next clock is truly growing: lane0 mirrored sum 4+10v_j, producing digit4, carry v_j. Lane1 pair sum 2p+w_j, incoming v_j, output 2p+o_j and zero outgoing carry (p<=4). Lane2 pair sum 2p+w_(j+1), output that digit and zero carry. True leading 7+7=14 appends1. Thus the new width is 3m+2, units-first full blocks [4,2p+o_j,2p+w_(j+1)] and terminal partial block [4,1]. Its literal first and last digits differ (1 vs4). Original n differs at true endpoints 1 vs6, hence all three states are safe.

The XOR derivative with zero endpoints is an information-preserving natural way to grow a palindromic payload. However no pure pointwise code on the XOR bit can reset at the first event when the original width has increased by three, for any p=0..4, on all such u. Take the single valid tape 1^24 0^24 1^24. At the stopping event both XOR bits at blocks 12 and 36 are zero, whereas the actual emitted units-first blocks differ:

p | true calendar | palindrome ages before stopping | block12/block36
0 | 010100001 | 3 | 606/809
1 | 01010001 | 3 | 271/575
2 | 01010001 | none | 716/444
3 | 01010001 | none | 585/889
4 | 0101001 | none | 515/829

The attached checker verifies 1270 literal arbitrary palindromic tapes for the first two exact clocks and all five exact counterexamples. This excludes only the universal pure-XOR code reset at that particular width event, not possible auxiliary-rich payload encodings, different events, or other finite seeds. Neither the finite relay nor the counterexamples establish all-time existence.
