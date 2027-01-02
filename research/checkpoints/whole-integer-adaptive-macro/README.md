# Exact adaptive four- and five-clock whole-integer recurrence

**Conditional original-decimal reduction only.** This module proves the two branches for arbitrary padded K; it does not provide an infinite valid path or a finite Lychrel witness.

For 0 ≤ K < Q=10^m write R for m-place padded reversal and n=1 K 0, the true decimal integer of width m+2 with the indicated padded middle. Start with S=K+R(K)<Q, T=S+R(S).

- **A (FFFG):** T≥Q, V=T−Q, U=V+R(V)<Q, S and U nonpalindromic under padded reversal. Exact actual rows:
  `1 K 0 → 1 S 1 → 3 V 2 → 5 U 5 → 1 K' 0`,
  K'=U+R(U)+1 padded to m+1 places. Width gains one.
- **B (FFFGG):** T<Q, V=T+R(T)−Q with T+R(T)≥Q, E=V+R(V)−Q with V+R(V)≥Q, S and T nonpalindromic under padded reversal. Exact actual rows:
  `1 K 0 → 1 S 1 → 2 T 2 → 5 V 4 → 10 E 9 → 1 K' 0`,
  K'=E+10R(E)+1 padded to m+2 places. Width gains two.

Branch A is the earlier GFFF reduction read from the post-growth head. Branch B is the unrestricted numeric middle-block version of the earlier special `104 H 040` FFFGG construction (it does not require those two inner caps). All actual intermediate rows before the return are nonpalindromic under the displayed guards. The containing width is certified by exact powers-of-ten bounds for every displayed row; the padded reversal is the original numeric reversal through the existing block identity.

The inductive `Macro` relation permits either branch at each epoch. `existence_of_adaptive_path` proves the original `DecimalLychrelExistence` from any one finite initial K and an infinite sequence of valid branch transitions. Its proof covers all original clock indices despite the variable durations 4 or 5.

## Exact verification

- `WholeAdaptiveK.lean` exact blob `f2a42aa8d44c9cdc30d56677467b8a3e71dbd95b`.
- Independent strict Lean 4.19.0 and official lean4checker both passed. The five printed endpoints use only the permitted standard axioms (propext, Classical.choice, Quot.sound as applicable).
- Imports `P196.RenewalSourceObstructions.SourceRigidity.Padded` from original Lean source. Compile with the repository original Lean path supplying this import.
- No sorry/admit/native_decide or alternative reverse-add operation.

The adaptive union is a broader target than a fixed clock itinerary. No forward-closed seed family is currently established.
