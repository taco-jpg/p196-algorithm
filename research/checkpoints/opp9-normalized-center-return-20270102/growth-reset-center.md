# Growth-reset inverse at a separated opposite-nine center

2027-01-02. Companion to the normalized center provider 4ed259ea181842f81f095ee680821872829a30a3, actual switched return 0c100cb0a71f8938ccaa3e7c0577aa309767b6e9, and universal growth reset/inverse grammar with independent replay 1448e2594473eb169297b7f82c590d963f93ccce. This is a physical central-block adapter, not a closed integer trajectory. Existing global folded mod11 and p34/p9 moving-center checks do not give this normalized odd-center trim invariant or the inverse GF quotient criterion; we reuse, rather than replace, the usual reversal mod11 law.

## Exact local quotient of a real GF

Use the provider's real separated opposite-port9 gap. Its normalized central decimal block X has padded width k, Q=10^k; orient it so low incoming carry is0 and high outgoing carry is1, complementing physical digits when the physical low bit is1. Its outer digit pair sum is strictly above9 (at one digit use twice its digit). Let q_i be its symmetric raw sums low-first, e_0=0,e_k=1 its literal central carries, c_i=e_(i+1), and

    D=sum (q_i-9 e_(k-i))10^i
    Z=X+R_k(X)-Q.

These are the *actual* local slice of the universal reduced quotient D_full at a G, complemented if the original orientation is1. Indeed the orientation complement sends q->18-q and e->1-e, hence d->9-d. The actual integer quotient is unchanged outside this interpretation. Every coefficient of D is a legal digit by the universal growth reset, and the outer raw sum>9 implies the extreme digits of D are equal and positive (e_1=e_k=1).

Let E(z)=sum e_(i+1) z^i and q(z)=sum q_i z^i. The padded digit polynomial of Z is q(z)+(z-10)E(z)-z^k. Reflection over k positions and evaluation at10 gives

    R_k(Z)=q(10)-(99/10)E*(10)-1/10,
    Z=q(10)-Q,
    11D=Z+10 R_k(Z)+Q+1.

The negative exponent in reflection is only a formal Laurent expression; the outgoing high carry cancels it exactly. The central G map is X_G=10Q-1-Z with actual padded width k+1. Its padded reverse is 10Q-1-10R_k(Z). Thus the central F following that actual G has pretrim normalized raw block

    S=X_G+R_(k+1)(X_G)-10Q
     =10Q-2-Z-10 R_k(Z)=11(Q-D)-1.

Apply the provider's maximal outer pair-sum9 trim to S, and complement if its surviving outer sum is <9. This is the exact actual GF-center map as long as the separated opposite gap persists and the right front exists. The old central orientation flips on G; the F complement flag then determines its next orientation. A deleted pair increases the absolute right-front index by one; the new center width is k+1-2r. The formula does not prescribe either real clock.

## Literal inverse criterion (center only)

Given a target normalized strict center Y of physical padded width m, desire a GF source of width k. Necessarily m=k+1-2r for an integer r>=0. Choose the F orientation flag and pad the corresponding inner word Y or its nine complement by r outer pairs of digits summing9, forming a word S of padded width k+1. These must be the maximal trim (the inner pair sum is strict), and the complement flag must agree with the surviving pair sign. Require S≡-1 mod11 and put D=(11Q-1-S)/11. Require 0<=D<Q and nonzero low reduced digit, padded length k. 

Then the *center-only* source exists iff D has an accepting cut path in the universal inverse grammar with start01 and the true end of its width. That grammar is not an assumed full global predecessor. Necessity follows directly from the actual carry derivation above. Sufficiency: reconstruct q from the accepting cuts, with actual even center meeting or actual odd central even raw digit. Nonzero low reduced digit means q0>=10, since the starting outgoing high bit is1. Thus a legal normalized physical X is obtained by splitting each q into valid mirrored digits (central digit q/2 for odd width). Its exact carries yield D and its strict outer pair. The GF algebra recovers the prescribed S; maximal trim and orientation produce Y. This construction neither changes the original operation nor makes an independent choice of G/F for the full integer. It remains necessary to attach the demanded clocks, orientation, left-tip and nondepleting-stock budgets to an actual exterior from one finite source. There is no known such repeated joint attachment here.

## Exact variable-calendar residue constraint

For all steps in any persistent separated normalized center epoch, once there has been a genuine G from an even center, every successive *odd-width* center satisfies X≡-1 mod11, and every G from such an odd center produces an even center X_G≡1 mod11. The same assertion starts after an odd-to-even G followed by any later even-to-odd G; no arbitrary initial odd core is asserted.

Proof: R_k(X)≡(-1)^(k-1) X mod11, including padded zeros. If k is even, G gives 11Q-1-X-R_k(X)≡-1. If k odd and X≡-1, F pretrim Z≡2X+1≡-1 because Q≡-1. Strip one outer pair of an odd word with pair sum9. If T is its padded inner word, the two endpoints have equal even-power sign, so Z≡9-T. Whenever Z≡-1, T≡-1. Iterate any number of actual trims preserving odd parity; complement of an odd m-digit core sends residue -1 to itself since 10^m-1≡-2. Finally G from such odd center gives -1-2X≡1. This induction does not constrain the head and needs no fixed calendar. It holds only before contact/depletion of the separating guard. A genuine even normalized root is not constrained to residue1 after F with trim; the statement must not be extended to that case.

For the already published finite actual rows t0..16, the local reduced triples are:

| t | X | D | S before trim | r | target |
|---|---|---|---|---|---|
| 0,6,12 | 8438 | 7777 | 24452 | 0 | 75547 |
| 4,10 | 978 | 858 | 1561 | 0 | 8438 |
| 14 | 75547 | 50105 | 548844 | 1 | 5115 |

All listed F steps complement after trim. The independent literal checker replays only the published sixteen-clock history for the two original size choices, checks 12 actual G residues, 20 odd-width center residues and 12 complete GF block adapters from the actual full reduced tape, and does not extend the orbit. The residue constrains admissible variable center paths, but by itself cannot synchronize autonomous head clocks or maintain both fronts. It creates no finite-root recurrence, no all-time nonpalindrome claim.

GrowthResetCenter.lean isolates the arithmetic and iterated trim induction; the original physical adapters are paper arguments citing the already checked universal grammar. Strict compilation/official kernel replay is pending for this new local source (not a claim of checked physical embedding).
