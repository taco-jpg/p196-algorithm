# Buffered B0 family with necessary modular and clock compatibility

## Claim and status

This source constructs an unbounded family of finite admissible physical histories. Each member has the same seven maps c → b → a → u → v → w → q → r, the complete accepted EarlierFive conclusion, q(3)=9, the B0 bit carry v(LV−2)=0, and the narrower bit carry v(LV−4)=0. The construction is source-only. Neither elaboration nor a native proof/audit has been run.

The family has no specified connection to orbit 196. In particular, the existence of a formal clock satisfying necessary inequalities does not identify that clock with an actual occurrence. No earlier edge into c is supplied.

## The exact finite words

For each natural n, each displayed left prefix is followed by the displayed number of coefficients equal to 18 and then its reversed left prefix. The coefficient block is not claimed maximal.

| Word | Left prefix | Central block length | Total width |
|---|---|---|---|
| c | `[3,14,0,4,18,4]` | n + 13 | n + 25 |
| b | `[7,8,1,9,16,10,17]` | n + 11 | n + 25 |
| a | `[14,16,3,9,13,2,16,18]` | n + 9 | n + 25 |
| u | `[5,12,10,13,3,6,9,16,18]` | n + 8 | n + 26 |
| v | `[11,5,2,7,7,13,9,13,18,18]` | n + 6 | n + 26 |
| w | `[2,7,7,9,14,11,4,4,13,18,18]` | n + 5 | n + 27 |
| q | `[4,14,15,9,9,3,9,9,7,18,18,18]` | n + 3 | n + 27 |
| r | `[9,9,11,9,9,7,18,18,15,17,18,18,18]` | n + 1 | n + 27 |

The selected generic padding adapter is reused byte for byte. Its induction proves carry formulas for arbitrary block length. The new family invokes its admissibility theorem eight times and its physical transition theorem seven times. Finite `Fin k` proofs verify only the fixed prefix equations; no value of n is sampled and no existing prefix lookup is rerun.

The modes are nongrowth, nongrowth, growth, nongrowth, growth, nongrowth, nongrowth. The full widths are n+25, n+25, n+25, n+26, n+26, n+27, n+27, n+27.

## Complete carry interfaces at the fixed boundaries

The low array starts at carry index zero. The reflected array starts immediately after the central block, whose outgoing carry is one. Its j-th entry is the carry at k+(n+block)+j.

| Source | Low array | Reflected array | Final carry |
|---|---|---|---|
| c | `[0,0,1,0,0,1,0]` | `[1,0,1,0,0,1,0]` | 0 |
| b | `[0,0,0,0,0,1,1,1]` | `[1,1,1,1,1,0,0,0]` | 0 |
| a | `[0,1,1,0,0,1,0,1,1]` | `[1,1,1,0,1,1,0,1,1]` | 1 |
| u | `[0,0,1,1,1,0,0,0,1,1]` | `[1,1,1,1,0,0,1,1,1,0]` | 0 |
| v | `[0,1,0,0,0,0,1,1,1,1,1]` | `[1,1,1,1,1,1,0,0,0,0,1]` | 1 |
| w | `[0,0,0,0,0,1,1,0,0,1,1,1]` | `[1,1,1,1,0,0,1,1,1,0,0,0]` | 0 |
| q | `[0,0,1,1,1,1,0,0,0,0,1,1,1]` | `[1,1,1,1,0,0,0,0,0,0,1,1,0]` | 0 |

For v, k=10. The reflected indices 8 and 6 give carry v(LV−2)=0 and carry v(LV−4)=0. For a, reflected index 7 gives carry a(LA−1)=1. For c, final reflected index 6 gives no growth.

The fifth coefficients of (c,b,a,u,v,w,q,r) are exactly (18,16,13,3,7,14,9,9). These are part of the public caller record. The earlier central18 family has v.high4=1; this buffered family explicitly retains v.high4=0.

The public `BufferedBZeroCaller` retains the entire EarlierFive data first, then all eight admissibility records, all seven PhysicalStep records, the terminal and B0 guards, the selected low/reflected mode distinctions, and these exact fifth coefficients. The original accepted physical EarlierFive endpoint is invoked on the same u,v,w,q,r words and widths.

## Positional values and modulo nine

The oldest left prefix has sum 43, so its complete coefficient sum is 86+18(n+13). Decimal positional values are congruent to coefficient sums modulo nine. The Lean source proves this through the positional value recurrence and induction over the central block, followed by the six reflected suffix cells. It derives

`value(c n)(n+25) % 9 = 5`

and therefore its residue modulo three is two.

A private composition of the existing accepted valid-word realization, representation-next, and step-value APIs proves that any fitted admissible PhysicalStep gives

`value(target,N) = step(value(source,L))`.

This helper does not assume an orbit seed. It is applied only to the retained same-word physical maps. The accepted step-modulo-nine theorem then gives the complete residue sequence

`(c,b,a,u,v,w,q,r) mod 9 = (5,1,2,4,8,7,5,1)`.

Every entry is nonzero modulo three. Thus the actual196 nondivisibility-by-three condition that excludes the earlier 42+18(n+13) family does not exclude this family.

## Divisibility by eleven

Take n=2j+1. The oldest width is 2j+26, which is even. The existing accepted even-symmetric-value theorem therefore gives 11 dividing the value of c.

The accepted numeric step-preserves-divisibility-by-eleven theorem, combined with the same physical value helper above, propagates this to all seven subsequent words. This establishes all eight divisibilities in one connected history, including the odd-width u and v words. No new alternating-sum theorem or actual-orbit modular induction is proved.

## Clock compatibility and its exact limitation

For n=2j+1, choose the formal oldest clock

`tC = 6j+78 = 3(2j+26)`.

It satisfies tC modulo six equal to zero and (tC+1) modulo six equal to one. This meets the externally identified necessary phase restriction for the oldest folded value with residue five modulo nine.

At positions s=0,…,7, the widths are 2j+26 for s≤2, 2j+27 for 3≤s≤4, and 2j+28 for 5≤s≤7. The source proves, uniformly in j and s,

`tC+s+11 ≤ 4*width(s)`

and

`2*width(s) ≤ tC+s+7`.

These are the same numerical forms as the accepted actual196 width bounds. The statement here is only simultaneous arithmetic feasibility. It does not claim Canonical(orbit196(tC+s)), an actual folded-word equality, or an extra predecessor into c.

The congruence restricts permissible clocks, but it removes no even oldest width in this family. Every even width at least 26 occurs at some j and has the formal compatible clock above. A stronger actual restriction must use information beyond these particular modular and width necessities.

## Public interfaces

Five public endpoints each have one explicit natural-number input:

1. `buffered_bzero_caller_realized n`: the whole physical caller and all selected field distinctions.
2. `buffered_value_residues n`: all eight modulo-nine residues and the oldest modulo-three value.
3. `buffered_all_values_dvd_eleven j`: all eight divisibilities for n=2j+1.
4. `buffered_formal_clock_compatible j`: the two phase congruences and all eight width inequalities.
5. `unbounded_buffered_modular_callers B`: one j with oldest width at least B and all preceding physical/arithmetic records simultaneously.

The final endpoint chooses j=B. This is an unbounded family theorem, not an inference from a list of examples.

## Reuse and conservation

The source has two direct imports: the unchanged SaturatedSymmetricPadding adapter and the accepted NineNineElevenEarlierFiveFourth module. The project closure has 21 sources and 33 import edges: 19 accepted source records retained literally, the existing padding adapter, and this new family. Std is the sole external import.

The complete physical construction was first saved as an immutable work-in-progress source. The selected source only appends arithmetic declarations before its namespace terminator; the complete inverse restores that physical source. The full public physical theorem body is unchanged. All five audit examples copy their complete theorem headers and ordered applications, followed by qualified check and axiom queries.

The older family source and audit, its standalone residue source, the fixed-width9 physical witness, and all current native selections remain unchanged. No original endpoint, opaque artifact, ref update, old query, original orbit computation, native job, or resource increase is part of this packet.
