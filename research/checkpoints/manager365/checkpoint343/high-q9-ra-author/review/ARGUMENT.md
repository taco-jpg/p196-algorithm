# SAME high-Q9 R/A compatibility

Status: SOURCE_ONLY_UNCOMPILED. This is a necessary-condition theorem on the supplied words. Neither high-U profile is excluded, no full-word realization is asserted, 和 no native verification is claimed.

## Contract

The public theorem has the original 17 top-level inputs: the four widths, twelve named words, 和 the complete EightSeventeenOlderData hypothesis. That complete hypothesis is the first conclusion. Inside the existing exit conditions, the theorem consumes the supplied HighDirectFlatExitData at the original j=3+k, retains the full high-Q9 refinement first, 和 refines each already supplied positive count. It does not construct another occurrence, count, walk, row, or exit.

The existing high-Q9 theorem gives j=s+1 with s=i+2*count. The original before record gives j<=W/2 by the true center obstruction. Since W=L+1 和 count>0, this yields 2<=s 和 s+1<L before any R or A cell is evaluated.

## Shared R cells

Write alpha_t=carry r t 和 beta_t=carry r(W-t). A nongrowing cell is

    y + 10*(alpha_(t+1)+beta_t)
      = 2*x + alpha_t + beta_(t+1),

with both actual quotient equations 和 all five digit/bit bounds.

For the U triple (17,1,10), set rho=alpha_s 和 C=alpha_(s+1). The three adjacent cells share cuts; parity 和 the quotient equations give

    R_(s-1)=8+10*rho,  R_s=10*C,
    R_(s+1)+C+10*rho=15,
    alpha_(s-1)+C=1,
    beta_(s-1)=rho, beta_s=C,
    beta_(s+1)+rho=1, alpha_(s+2)+rho=1,
    beta_(s+2)=C.

The first two source digits cannot equal 9 under their emitted values. The existing off-nine quotient identity therefore applies with its complete premises. The last cell has equal ordinary/reflected input bits, giving its equal quotients directly.

For the U triple (16,11,9), the shared equations instead give

    R_(s-1)+C=8+10*rho,  R_s=5+10*C,
    alpha_(s-1)=C, beta_(s-1)=rho, beta_s=C,
    beta_(s+1)+rho=1.

Its following cell retains two alternatives. Off the coefficient 9 alias:

    R_(s+1)+10*rho=14,
    alpha_(s+2)+rho=1, beta_(s+2)+C=1.

At the genuine coefficient 9 alias:

    R_(s+1)=9, C=rho,
    alpha_(s+2)=rho, beta_(s+2)+rho=1.

All these cuts are applications of carry to the SAME r. The theorem does not replace them with independent bits. The full TrueUVAt R/U/V records at all three indices remain in the result.

## Why the growing predecessor contributes new information

Set x=A_(s-1), y=A_s, z=A_(s+1), d=carry a(s-1), l=carry a s. The retained actual A window supplies the two growing emissions 和 six quotient equations, including the shifted outer cut L-(s-1).

There is a further constraint from the actual growing cell at s-1. Its preceding reflected quotient leaves an ordinary decimal remainder between 0 和 9. Eliminating that remainder gives

    x+d <= R_(s-1)+10*l <= x+d+9.

The proof derives this bound from nextColumns a L (s-1)=r(s-1) 和 the true reflected quotient at s-2. It does not assume a value for A_(s-2), or substitute an initial prefix at that index.

This is a strict extra restriction beyond the R cells: the R-to-U equations contain no A variables. In the first profile with C=0 和 rho=1, R_(s-1)=18. The zero current growing emission alone permits zero previous/current A digits. The preceding bound rejects that possibility 和 forces x=9, d=l=0 when combined with the actual quotient equations. The theorem records the derived result, rather than asserting compatibility of any free scalar assignment.

## Conditional A refinement

The new A classification is guarded by BOTH u s=1 和 r s=0. The first R profile then forces C=0. A zero growing output is a sum of two nonnegative decimal remainders, so each remainder is zero:

    y+l = 10*out,
    x+back = 10*outer.

The copied zero_output_remainders lemma provides these exact equalities. Combining them with the following growing cell 和 the preceding bound yields:

- rho=0: (x,y,z)=(10,9,5), with l=outer=out=1 和 back=inner=nextOut=0.
- rho=1: (x,y,z)=(9,10,4+9*inner), with d=l=0, outer=out=back=1 和 nextOut=inner.

The first profile's actual d remains unfixed. The extreme reflected A cut at L-(s+2) remains actual 和 unfixed in both alternatives. The second alternative retains its actual inner bit; no unsupported choice between z=4 和 z=13 is made.

The C=1 first profile remains in HighNineRProfiles, where R_s=10. The entire second U profile also remains. No A refinement from the zero implication is applied to either.

## Exact next consumer 和 unresolved history obligation

EightSeventeenOlderData already contains EightAcceptedIncoming L a b at old.1.1.2.2.1. Its defining owner is ea92e468931fd9d7908256835b60e8335e41ea65. The record supplies Admissible L b, carry b L=0, 和 the whole map

    forall t < L, nextColumns b L t = a t.

That SAME map can consume the A triples at s-1,s,s+1; room is already derived. What is not supplied as a fixed later inlet is the corresponding shared B carry state. The fixed initial prefix b0..3 does not determine these cuts at arbitrary s. Any future exclusion must connect the actual B cuts 和 retained earlier history at these precise indices. This packet stops at that boundary; it does not start another inverse catalogue.

The raw theorem has no FirstGReturn or PostReturn parameter. Any ambient Original9 record remains a separate caller-owned record. The theorem preserves the supplied low-exit history 和 does not select a later return.

## Source construction 和 audit

Eight private declarations are literal copies from their exact owners: the Cell definition, three growing-cell utilities, the zero-remainder lemma, the off-nine quotient lemma, the actual A window constructor, 和 the center-bound helper. The old two_r_cells classifier is deliberately unused because its outputs 2/0 do not match either high-U profile.

The final public audit covers all five public declarations, 50 arguments, 和 three full predicate bodies. The full audit retains all 374 high-Q9 assertions byte-for-byte, adds 24 missing A-window-owner assertions after checking 303 shared contracts, then adds the five current assertions. Its counts are 403 assertions, 3808 arguments, 和 230 complete body assertions. The terminal exact-rfl subset is 224; the six recursive/constructor assertions remain distinct.

## Review-suggested exact preceding digit

The pre-strengthening source b720a400 和 its four public declarations remain preserved. The selected source appends one 13-input theorem consuming the complete HighNineRAData. It retains that whole datum as the first conclusion. No source predicate, original17 endpoint, earlier proof, or previous public contract is changed.

Let t=A_(s-2), d=carry a(s-1), o=carry a(L-(s-2)), 和 let x,l,outer have the meanings above. The SAME prior growing emission is

    R_(s-1)+10*l+10*o = x+t+d+outer.

The actual quotient equations are

    d=(t+carry a(s-2))/10,
    o=(t+outer)/10.

All digit 和 bit bounds come from the retained A admissibility. Both relevant indices are in range before these formulas are used.

In the conditional rho=0 profile, substituting R_(s-1)=8, l=1, x=10, outer=1 gives t+d=7+10*o. The quotient for d 和 its bit bounds force o=d, hence t=7+9*d.

In the conditional rho=1 profile, substituting R_(s-1)=18, l=0, x=9, d=0, outer=1 gives t=8+10*o. The zero quotient d forces t<=9; therefore o=0 和 t=8.

These are analytic consequences of the SAME shared physical cells. The first profile with C=1 和 the entire second U profile remain unchanged. The theorem does not exclude an occurrence or assert that a surviving scalar configuration realizes a whole actual word.

The complete next-consumer map is recorded separately in 36bef05dfe9599b62d7642aa6986467acdf0fc09. It identifies the already retained B->A, C->B, E->C 和 growing F->E contracts. In particular strict F room requires the original center bound, not merely s+1<L. No further local inverse is authored in this packet.
