# Growth safety at larger folded masses and exact occupancy threshold

Paper refinement of README section 4 and HIGHER_MASS section 1. Original reverse-add only; no new kernel acceptance.

Let actual source width be L, odd rank p, and folded coefficient aggregates Q_i=18m for some positive integer m (individual digit balance is NOT required). Suppose an actual G output is literally palindromic of width L+1. Then Y_i=Y_{L-i}. Since Q_i is constant, the cyclic carry derivative U_i-10U_{i+1} is symmetric about L. The same weighted pair chain (rotate by 2a=L+1 modulo p) applies as in README section 2, with all reflected differences divisible by 11.

If every residue carry count U_i<=10, the weighted pair congruence forces the paired entries equal and the chain forces all U_i=c. This hypothesis follows from physical L<=10p, since only the L indices 1,...,L can carry, or from folded mass m<=5 and the maximum argument U_i<=2m.

The exact growth-palindrome first moment then gives

    18m = (20+9L)c - 18(H/p),

where H=sum_j j*c_j and H/p is integral because p is odd and the aggregate is uniform. Hence 9 divides c. Actual terminal carry 1 implies c>0, so c=9 when U<=10. In particular:

- Any folded-balanced G source of actual width L<9p is safe, irrespective of folded mass. Indeed U<=9 and total carry C=9p would exceed L.
- Any folded-balanced G source with m<=4 is safe at arbitrary width, as previously proved.
- For L<=10p (or m<=5), the only possible palindromic G output has exactly 9p carries and balanced output mass 2m-9. This exceptional case requires L>=9p and m>=5.
- Since c=9 is odd, the normalized moment identity reduced mod 2 also forces source width L even. Therefore G from odd source width is safe under these same bounds.

These results protect the odd-width growth stages of candidate higher-mass rank bridges while their physical occupancy is below nine blocks, including the exact 3r->5r family after its first nongrowth edge, conditional on preserving folded rank balance on later inputs. They do not prove a successor remains in that family. For nongrowth, a nonzero carry suffices for nonpalindromicity (the original same-width criterion), so an every-clock folded odd-mass corridor with actual width <9p and at least one carry would be safe. Closure remains the missing construction, and the nine-block global obstruction applies only to actual individually balanced or retained-divisor corridors, not this folded-only alternative.

The source of the new bound uses exactly the same pair-chain and moment arithmetic drafts already preserved; no compiled Lean bridge or new verified declaration is asserted.
