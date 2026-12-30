# AgentY13X07Renewal

<!-- organization:coverage start -->
> **Coverage cross-reference:** Mapped subsets and supporting results: [PaperX07NextExit](../../../lean/registry.d/PaperX07NextExit.json), [PaperX07PalindromicSources](../../../lean/registry.d/PaperX07PalindromicSources.json), [PaperX07Predecessors](../../../lean/registry.d/PaperX07Predecessors.json), [PaperX07Renewal](../../../lean/registry.d/PaperX07Renewal.json), [PaperX07Rigidity](../../../lean/registry.d/PaperX07Rigidity.json), [PaperX07SecondDivisors](../../../lean/registry.d/PaperX07SecondDivisors.json). See the [statement-level coverage evidence](../../../reports/verification/paper-statement-coverage.md) and [remaining obligations](../../../docs/FORMALIZATION_BACKLOG.md). This cross-reference does not promote every claim or computation in the original source below to a Lean theorem.
<!-- organization:coverage end -->

**PAPER PROOF · base 10.** Use the [X07 guard](scalar-repunit-quotient-renewal.md) with $M_h=10^h-1$, $0<q<10^h$, $q\equiv2\pmod9$. Count the exit addition in each palindrome-free return to a larger guarded exponent.

- For every even $h\ge42$, the construction gives $S^{11}(M_hq)=17039\,M_{2h}$. Two repeatable digit blocks suffice. The smallest constructed width is 14.
- Every [shortest return](repunit-quotient-three-step-return.md) in three additions has exponent $h+1$ and quotient $11\cdot10^{h-1}$.
- At the next exit after either return, neither of these two types can start. More generally, a return of length $t$ from $h$ to $k$ must satisfy $2(k-h)\le t+1$ if the next exit starts this doubling family, or $2(k-h)\le t+12$ if it starts a three-addition return with $k\ge21$.
- This leaves other returns open. No infinite decimal certificate or Lean verification is claimed.

[Proof and carry table](../../../reports/dynamics/repunit-quotients/repunit-quotient-eleven-step-exponent-doubling.md) · **COMPUTED** with `python3 calculation/new_structures/dynamics/repunit-quotients/exponent-doubling/renewal_identity.py`. The [checker](../../../calculation/new_structures/dynamics/repunit-quotients/exponent-doubling/renewal_identity.py) verifies 11 base steps, 22 block transitions and both finite predecessor tests without truncation. Decimal controls include every even width 42–1000 and all 61,000 nonpalindromic exits at widths 1–6.
