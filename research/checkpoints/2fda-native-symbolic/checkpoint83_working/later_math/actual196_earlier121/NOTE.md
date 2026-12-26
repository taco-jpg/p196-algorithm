# Actual196: a factor of 121 one step before an overflowing palindrome

Status: source-only mathematical continuation. The new Lean source and its direct
whole-word prerequisite are strict pending. The audit is an author audit, not an
independent review. No compiler, replay, native evaluator, query, hydrator, workflow,
or accepted-object rebuild was invoked.

## Exact new statement

Let d be a genuine canonical decimal representation of orbit(196,k), with width L.
Suppose the actual next coefficient word overflows at its following addition and
orbit(196,k+2) is a palindrome. If L is even, the source proves

    121 divides orbit(196,k+1), and
    121 divides orbit(196,k+2).

The second divisibility is already in the foundation's
AstraModular.even_width_palindromic_overflow_dvd121. The new restriction is the
first divisibility, at the genuine image immediately before the palindrome.
The original canonical witness, the computed overflow, and all three same-orbit
indices remain in the theorem. No arbitrary seed or cap realization is substituted.

## The positional identity

Put q=columnSum(d,L), w=nextColumns(q,L), and c_i=carry(q,i).
The pending whole-word theorem gives:
- the preceding addition has no overflow;
- q_0=5, hence c_0=c_1=c_L=0;
- w has outer coefficient11 and every coefficient is0 or11;
- c_(i+1)=c_(L-i) at every genuine position.

Define two numerical quantities from these same physical words:

    S = value(i -> w_i/11, L)
    E = value(i -> c_(i+2), L-2).

The new all-width endpoint is

    2*value(q,L) = 11*S + 99*E.

This is not an existential decomposition with freely chosen S or E.
Both are explicit functions of the same q and L.

The complete mirrored-column equation and the carry equality give

    w_i + 20*c_(i+1) = 2*q_i + c_i + c_(L-1-i).

The three carry values in the summed equation are exactly100E,10E,E:
the first two follow by decimal shifts with c_0=c_1=c_L=0; the reflected
one follows from the complete actual carry symmetry, with both top terms
explicitly zero. Thus the finite whole-word equation is

    11*S + 200*E = 2*value(q,L) + 101*E.

No endpoint, centre, or high-order term is silently discarded.

If L is even, the0/1 mask has even width L and is symmetric. The inner carry
word has even width L-2 and is symmetric by the same actual-row equality.
The existing even-symmetric-value theorem therefore gives11|S and11|E.
Consequently2*value(q,L) is divisible by121. Since121 is odd, the source
provides an explicit natural-number witness for121|value(q,L).

## Relation to existing first-hit work

The exact source Direct196Nongrowth.FirstHitReduction was read at immutable
main9efee64bcc5b7ff22183df860cf2d1847d2c70f4. Its actual first-hit frontier
retains the nongrowth branch and the nonfullA/remainingB overflow branches,
including true canonical predecessors at the same actual indices and their
width restrictions. This source does not restate those equivalences or claim
to exclude any of their families.

The foundation's known121 theorem concerns the palindrome successor.
This continuation uses the stronger complete carry relation of a genuine
preceding image to move a121 requirement one actual step earlier. The
comparison is limited to the exact bodies and bounded searches recorded
in the preceding whole-word work; no exhaustive repository novelty claim
is made.

## Remaining actual196 bottleneck

There is still no theorem saying that the actual196 orbit avoids these
consecutive multiples of121 at the relevant even widths. The odd-width
branch is not excluded; only the positional identity is parity-free.
The source supplies no returning eight-bulk cap and no temporal regeneration.
Its spatial carry symmetry must not be identified with a cap clock or an
ordinary-time periodic return.

A future actual196 exclusion must combine this exact image restriction with
a property of its own earlier history, or obtain a genuine complete
regenerative witness. A residue condition satisfied only by unrelated
examples would not supply that bridge. No new finite examples or finite
orbit check were used as a substitute.

## Files and scope

- P196.Actual196OverflowEarlier121: 9 theorem declarations, including
  6 private helpers and3 public printed endpoints;2 computed definitions.
- Direct pending import: P196.Actual196OverflowImage, exact3f866e8e source.
- Transitive project foundation: P196.Foundations.LychrelDigitSums,
  exact8a865176 source. It imports onlyStd.
- The existing full92 proof authority and original exporter04 object
  restoration remain separate from the new sources' pending status.
- Author audit:29 static/API/mathematical checks and7 retained scalar rows.
  It performs no Lean execution and no new binary-object rehash.
