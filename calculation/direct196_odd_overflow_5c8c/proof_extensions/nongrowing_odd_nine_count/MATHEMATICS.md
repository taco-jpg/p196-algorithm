# Odd no-overflow inverse count by number of nines

Status: **SOURCE_ONLY_UNCOMPILED**. P196 remains undecided.

## New statements

Let k be the number of exterior output coefficients equal to 9, counted with multiplicity. The proposed upper bound for the complete odd no-overflow inverse fiber is F_(k+2), independently of the half-word length. Canonical positive-head filtering preserves the upper bound.

The existing exact odd model retains a bounded even source-center coefficient and prescribed normalized center digit v. The output center coefficient is 2v. Its accepting path count is a+b when v is even and c+d when v is odd. Either is bounded by a+b+c+d=U+V. The selected even source e358 already proposes the envelope U+V <= F_(k+2). The first new theorem is this direct consequence, not another transition-table proof.

## Sharp family and symbolic recurrence

Set pairedNines(k)=[9,2]^k, s_k=[11]++pairedNines(k), and v_k=k mod 2. The exact old transition formula yields

advance 2 (advance 9 (a,b,c,d)) = (c,c+d,a+b,b).

The source proves by induction, without enumeration, that the run on s_k is

- (F_k,F_(k+1),0,0) for even k;
- (0,0,F_(k+1),F_k) for odd k.

All mass therefore lies in the accepting adjacent pair selected by v_k. The count is exactly F_(k+2). The prior leading-eleven positivity theorem ensures canonical filtering removes no member. The family has exactly k occurrences of 9. This establishes proposed sharpness of the occurrence-only bound, with actual odd-center semantics.

## Uniqueness and whole-word completeness

At k=0 the upper bound is F_2=1. The old exact preimage enumeration and OddPath/OddActualFiber equivalence imply equality of both exterior half and source center for any two actual odd fiber witnesses.

The existing canonicalOdd_has_encoding theorem covers every symmetric canonical odd coefficient word satisfying the literal center parity and no-overflow map. It upgrades this to equality of arbitrary whole words. The final endpoint specializes to exterior coefficients in {0,11} with normalized center 0.

These endpoints assert at most one predecessor, conditional on existence. They do not assert that a predecessor exists for every target.

## P196 application boundary

The result constrains one nongrowing backward layer of the remaining binary 0/11 target class. It does not imply uniqueness of decimal digit splits, uniqueness of growth alternatives, or uniqueness of an entire inverse history. A first predecessor can contain many output nines, at which point the zero-nine hypothesis is no longer available.

In particular, the root's eleven-prefix exclusion concerns a particular pump family. Existing ordinary-seed examples have a different older prefix. No theorem here identifies all admissible ancestors with that pump, nor attaches these words to the orbit of 196.

## Prior work and verification debt

The odd-center relation, exact duplicate-free enumerator, complete canonical whole-word encoding, exact count recurrence, and old width-sensitive/all-nine bounds are prior work. The present source imports them unchanged. Exact source identities and immutable paths are in dependencies.json; the direct used theorem headers are in foreign_interfaces.json.

The selected even envelope provider e358 and this odd module both still require actual Lean compilation and full endpoint audits. The supplied full6 audit spells out all six public theorem types and three definition signatures. The author checks are source checks only. No new Lean run, scalar enumeration, graph query, or native acceptance is claimed.
