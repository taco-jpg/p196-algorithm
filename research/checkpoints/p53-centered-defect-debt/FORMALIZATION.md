# Lean 4.19 formalization status and compact certificates

The complete P53 persistent-stock exclusion remains an exact arithmetic / finite
graph argument independently replayed in JavaScript. It is not yet an original
Lean theorem. This folder now includes stronger local certificates and checked
abstract Lean lemmas to reduce the formalization work.

## Verified Lean foundation

`AbstractDebtReturn.lean` imports only Std and proves five generic conditional
lemmas: a path-weight bound from an edge potential, tightness when the path attains
the potential equality, the closed zero-debt case, a state-size bound, and
impossibility of infinitely many strict natural-rank returns. Independent strict
Lean 4.19.0 warning-as-error and official lean4checker passed on exact source
5c95157513488ccc1c709094428064b362645237; axioms only propext and Quot.sound.
No original reverse-add adapter is asserted by these abstract lemmas.

## Compact total one-clock potential

From the preceding exact segment certificate, a direct finite local potential
was extracted and then extended to all 205,200 (phase, normalized strict first
defect, first inner high/units pair, second inner raw sum) states. It is a
12,312-hex-character compressed table (10,800 front rows, each constant or
nineteen entries). The standalone checker `total-local-potential.js` verifies
ALL 270,080 local inequalities directly, with NO segment search or macro
reachability assumption. Independent exact replay passed. Values lie in [0,9].

The local model is precisely the original two-inner-pair overapproximation:
when both are ordinary, propagate true low/high carry bits and both output pairs;
if one leading pair erases, next residual endpoints are actual second-pair
outputs; if two erase, the new endpoints obey the immediate actual carry
relation; if three or more erase, a conservative arbitrary reset has debt at
most -6. Unknown remaining raw pair at a post-erase cut is genuinely arbitrary
in this upper-bound certificate. The checker verifies every legal next
possibility, including minima over such resets.

For any actual contiguous trajectory with D>=6, original geometry implies
D_next-D <= local weight (G +1, F no erase0, r erases -2r), and table weight
<= potential_next-potential_now. Thus the checked abstract size-path lemma
gives D_t <= D_entrance+9 in any such contiguous stretch. If D falls below6,
the next large stretch starts exactly6. This is stronger than the prior
conservative +12 bound. It still depends on the actual persistent P53 prefix
and Opp-nine premise; it is not an unconditional Lychrel invariant. The
completed finite return exclusion used the older conservative +12/23 bound,
which remains valid.

## Compact return-abort certificate

The complete actual normalized return graph of 59,666 roots has 83,676
visited states and no cycles. Direct postprocessing assigns a decreasing
natural rank to every valid deterministic transition (max rank20), so every
candidate must violate the persistent continuation premise within21 local
clocks. The standalone `return-abort21.js` checks this directly, without
memoization or a rank-table dependency: all 59,666 analytically justified
roots, 171,651 local clock evaluations, maximum abort21. This bound comes
from the complete finite-return result, not a heuristic trajectory horizon.
Failure here means a necessary persistent P53 condition fails, not necessarily
that the full integer is a palindrome.

## Remaining actual Lean proof obligations

All of the following must eventually be discharged against the unchanged original
definitions, beginning with `P196/Foundations/LychrelDigitSums.lean`,
`P196/FoldedCarryTransducer/Definitions.lean`, and the actual Input/Reachable/
Graph/Numeric/Path/Tables/Output modules. Do not replace the original operation.

1. **Original physical adapter.** Relate actual complete folded steps to the
   low/high port equations, true even/odd terminal, G pending digit, and
   actual normalized suffix state. Prove first-strict-defect nonretreat,
   exact F erasure count, and true decimal D debt identity. Verify the finite
   P53 phase prefix, Opp9 loop insertion, odd raw safety witness, and
   alternating-sum charge1 using original tables (currently JavaScript and
   exact arithmetic paper).
2. **Direct local potential certificate.** Encode the compact table as a finite
   array, prove checked local inequalities imply the original physical
   adapter's hypotheses. The table may be checked in small kernel-reducible
   chunks by phase/strict defect to avoid one giant reduction. No
   native_decide, sorry/admit, or added axiom. This gives the all-width
   bounded-cap theorem directly using `size_bound_of_edge_potential`; the
   older macro graph is not needed for this bound.
3. **Eventual normalized recurrence.** Under hypothetical persistent exterior,
   bounded cap width and finite phase/center give a finite deterministic
   normalized state space; prove an eventual periodic normalized orbit. This
   is independent of the unbounded outer stock length. Use original physical
   stock loops, not an auxiliary arithmetic definition.
4. **Tight control completeness.** For the previously published macro graph,
   prove finite enumeration covers every no-erase path and two-column erase
   reset, and that each periodic orbit must use tight maximum-weight edges
   (abstract lemma already checked). Then prove the exact tight SCC8 /
   third-compatible SCC13 / all 30 edge relation and 18 branch tags. The
   independent JavaScript enumeration is complete, but the graph coverage
   and SCC claims are not yet kernel certified.
5. **Uniform prefix gate.** Prove that physical 24-clock hub trajectories on all
   recurrent tags imply one of the finite prefix cut paths. Tag union at a
   shared complete temporal cut is sound because each retained tag has its
   own witness and future transitions depend only on that cut and tag.
   Validate the exact final empty prefix set (currently JS, no cap).
6. **Finite return roots.** From periodic minimum cap and the uniform large hub
   gate, derive an actual return in the stated finite set. Prove ordinary
   mod11 maturation and the phase prefix's alternating charge1, yielding
   odd cap alternating sum10 modulo11. Verify exact candidate enumeration,
   local centered map, and direct abort21 certificate in original arithmetic.
   Then compose the actual return theorem with the bounded-abort result
   (or the abstract strict-rank return contradiction).

Only the abstract lemmas have current Lean kernel checks. All numerical
certificate outputs are exact and independently replayable; the final
persistent P53 exclusion remains a scope-limited arithmetic/graph result,
not a certified original Lean theorem and not a general Lychrel proof.
