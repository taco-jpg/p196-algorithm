# Rootlessness of the undecorated asymmetric count-birth sources

The following exact obstructions explain why the finite microstructure births need boundary defects. They are not general no-Lychrel results.

## Digitwise 0/9

A positive nonpalindromic decimal integer whose digits are only 0 or 9 has no original reverse-and-add predecessor. Its leading 9 rules out a growth step (whose output leading digit is 1). For a flat step, initially l=h=0. At any ordinary folded pair with l=h=0, the actual column must satisfy q+h_next<10, so q<=9 and outgoing low carry0. The low output digit is q; since it is 0 or9, the high output q+h_next can be 0 or9 only if h_next=0. Thus all output pairs are equal and carries stay0 up to the true center. The output is palindrome, contrary to hypothesis. This applies without a width bound or a nonpal predecessor assumption.

## Undecorated weighted asymmetric holes

Let L be even, T=10^L-1, K=10^(2s)-1, 2<=C<=10, and N=C T-K sum 10^q over disjoint length-2s zero holes entirely inside the blanket's nine interior, with clear second digits on both ends. Assume the hole starts are not reflected under q->L-2s-q. N has actual width L+1, leading C−1 and LSD10−C, and every interior digit is 0 or9.

Only C=2 could have a growth predecessor (output starts1). A flat predecessor requires high first digit minus low first digit in {0,1}, because q0+h1<10 with l0=h0=0; hence 2C−11 in {0,1}, forcing C=6.

- C=2: a growth predecessor has outer q0=18, and second leading digit9 forces inward h1=1; outgoing l1=1. On every subsequent ordinary predecessor pair, the two target digits (excluding the new leading1) are 0 or9. From matched11, the only possibilities are q9 giving output(0,0) and q18 giving(9,9), each remaining matched11. Thus the excluded-leading-one target interior must be reflected; equivalently the holes must have symmetric starts q->L−2s−q. Contradiction.
- C=6: a flat predecessor must have q0=4,h1=1,l1=0. From Opp01 at the next ordinary column, target equal digits(9,9) are impossible: among target digits0/9, only (9,0) via q9 or (0,0) via q10 are possible. The clear second pair of N is (9,9), contradiction.

Hence every such asymmetric undecorated weighted source is rootless. The symmetric weighted-collapse case is not excluded. The controlled decorated ancestor construction in this checkpoint deliberately uses boundary digits x,x+1 to switch matched11 through Opp10 to matched00 (and reflected), overcoming this obstruction with actual valid G ancestors. Rootlessly born targets are not regenerative sources; the decorated construction supplies one true ancestor but does not prove arbitrary-depth ancestry.
