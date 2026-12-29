# Actual18,17 incoming branch

Status: SOURCE_ONLY_UNCOMPILED. No native or kernel acceptance is asserted.

The current coefficient prefix `[18,17,3+9*b,3+9*c]`, for bits b,c,
forces a nongrowing predecessor with exact prefix
`[9,8,11+5*b,11-10*b+4*c]`.
The theorem retains the complete original SameNongrowingFourStep predicate,
including the same canonical predecessor, equal width, actual nextWidth,
all pointwise column joins, terminal carry, both prefixes and NoOverflow.
It derives current width at least6, excludes width7, and at width6 forces
b=c=0. It does not assert that any surviving branch occurs in the196 orbit.

The source consumes only the existing accepted structure supplier.
It is logically independent of the pending917116 selection and the pending
all-time18,8 exclusions, although those motivate this continuation.
The finite inverse formula is checked in all four bit cases using decide.
Reflection and the original admissibility center parity give the width facts.

Open continuation: the `[9,8,11,11]` case permits both nongrowing
`[4,14,5,5]` and growing `[18,9,1,9]` predecessors. Neither alternative
is discarded or assumed absent by this source. M193's [1,8,9,1] family is
separate from [18,9,1,9]; the earlier compressed notation suggested an
incorrect convergence, now corrected in issue505.

The full audit invokes both exact public types with all14 callers and prints
the original SameNongrowingFourStep definition. The intended verification is
strict Lean4.19 compilation, independent replay of the same generated object,
and the complete imported-type and allowed-axiom audit.
