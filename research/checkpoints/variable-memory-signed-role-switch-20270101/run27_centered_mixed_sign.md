# Run27 exact centered mixed-sign defect transport

2027-01-02. Independent analytic continuation of the explicit Run27 pump (variable-memory-signed-role-switch-20270101/run27.md and run27_witness.py). This derives true literal quotient words and the next old-factor losses, not a cap trace or interpolation. No repeated forward rank return or Lychrel existence certificate.

Use the existing fixed labels P,U,V of Run27, let k≥0, h=20+4k, s=2h+4, u=s+1, and set

    z=10^(4k), S=10^s=10^44 z², U10=10S.

The raw symmetric word p=a|(4,14,4)|reverse(a), units-first, has length 4h+5, where a consists of a_P,a_U^k,a_V,7,b_V reversed,b_U reversed^k,b_P reversed. Denote its actual positive value by Pval (to distinguish it from label word P). The existing signed source has common next Y=(U10+1)Pval. The explicit literal Y is well-defined for every k irrespective of the source adapter. Run27's three named actual N/N2→Y instances are the previous source linkage; the product-graph pump and split proof are not reproved here. We now prove unrestricted actual Y→Z→Wnext for every k from the normalized word itself.

## 1. Exact normalized variable-memory quotient words

The following table gives the normalized digits of Pval and Pprime=A(Pval), in increasing LSD order. A row marked k is repeated exactly k times, including zero copies. The bare 4,14,4 raw triple and true extra leading digit are normalized in the actual width. Multiplication/addition uses ordinary actual carries.

| segment | raw p | normalized Pval | normalized Pprime |
|---|---|---|---|
| aP | 10,0,4,3,3,3,4 | 0143334 | 1147667 |
| aU (k) | 4,4,4,4 | 4444 | 8888 |
| aV | 4,4,3,10,9,11,10,10,9,10,10,10,10 | 4430021101111 | 8874123211222 |
| center | 7 | 8 | 8 |
| bV reversed | 3,4,3,4,4,4,3,3,4,4,1,10,9 | 3434443344100 | 0877887678521 |
| bU reversed (k) | 10,0,10,9 | 1100 | 1111 |
| bP reversed | 10,10,11,1,10,4,4 | 1122054 | 1233258 |
| triple | 4,14,4 | 445 | 899 |
| reflected bP | 4,4,10,1,11,10,10 | 4402111 | 8852332 |
| reflected bU (k) | 9,10,0,10 | 0110 | 1111 |
| reflected bV | 9,10,1,4,4,3,3,4,4,4,3,4,3 | 0124433444343 | 1125876788777 |
| reflected center | 7 | 7 | 0 |
| reflected aV | 10,10,10,10,9,10,10,11,9,10,3,4,4 | 0111011201444 | 9222112321478 |
| reflected aU (k) | 4,4,4,4 | 4444 | 8888 |
| reflected aP | 4,3,3,3,4,0,10 | 4333400 | 8766741 |
| true extra | — | 1 | 1 |

Here every displayed digit string is units-first, not numeric high-first orientation. The raw normalization of p has carry-in/out 0 for aU/reflected aU, and 1 for bU reversed/reflected bU (each repetition has exactly the same carry). These fixed ports handle k=0 as well as arbitrary k; in particular no changing carry is hidden at a pump boundary. The fixed raw segments give the displayed neighboring digits by elementary column normalization. The final outgoing carry1 adds the extra 1, so Pval has true width d=4h+6=2s−2. It ends in0.

For Pprime, actual raw column for position i of Pval is the sum of its digit and digit at d−1−i. Because d is one more than the symmetric raw length, this is the normalized opposite segment read backward with a one-position shift. At the first digit of a segment use the first digit of the next *opposite* segment; at all later positions use the corresponding already normalized reflected digits. For repeated four-column blocks the terminal neighbor equals the ordinary repeated neighbor. If k=0 an omitted pump has the same first neighbor digit as the following fixed segment at the only affected contacts. Thus the shifted sum gives the table for every k. In this addition all columns are below ten except first bV-reversed raw10 and reflected center raw10; next columns respectively 7 and8 absorb the carries. There is no overflow, and the two carries occur at actual indices h+1 and 3h+4 (zero-based units-first). Consequently Pprime has the same true width d, leading1 and units1. Its literal reverse difference follows without a polynomial search:

    Pprime−rev(Pprime)
      =99[10^(d−2−(h+1))+10^(d−2−(3h+4))]
      =99·10^h(1+S/10).

This is exact signed skew with a **smaller plus factor S/10+1**, not a claim that the factor divides Pprime itself.

## 2. Exact centered mixed-sign quotient identity

Using the first two normalized columns of the table, a repeated four-digit word contributes its low-first integer v times (z−1)/9999 at the current positional weight; its length shift is z. Fixed segments contribute their ordinary integer values and fixed powers of10. Thus the following coefficient calculation is direct word evaluation, **not interpolation from finite k**. For Pprime,

    9999 Pprime =
      -12213557411
      +1476420109920441290110246741·10^9 z
      +12213557399524468779·10^35 z²
      -1476420109821451190110246741·10^53 z³
      +11475531221·10^79 z⁴.

Put H(z)=(B0+B1 z+B2 z²)/9999, with

    B0=12213557411,
    B1=−1476420109821451190110246741·10^9,
    B2=11475531221·10^35.

Exact expansion of (10^44 z²−1)(B0+B1z+B2z²)+9999·99·10^20 z yields the five displayed coefficients: constant −B0, linear 9999·99·10^20−B1, squared 10^44 B0−B2, cubic 10^44 B1, fourth 10^44 B2. Also B0+B1+B2=0 mod9999 and z=10000^k≡1 mod9999, so H is an actual integer for every k. Its positive leading coefficient dominates the negative linear term for z≥1, so H>0. Therefore

    Pprime = (S−1) H +99·10^h.

The literal skew identity then gives two more exact closed factor/debt relations

    rev(Pprime) = (S−1)(H−99·10^(h−1)) −99·10^(h−1),
    A(Pprime)   = (S−1)(2H−99·10^(h−1)) +891·10^(h−1).

This is a true centered defect shift under literal reversal: the positive 99 pulse becomes negative 99 shifted one digit inward, with a corresponding coefficient adjustment. There is no arbitrary sign choice, and no reconstruction of a missing carry.

## 3. Actual plus-factor phases and exact next overlap carries

Let ell=s−3=2h+1, so d=2ell+4 and u=ell+4. For either Pval or Pprime, adding its U10-shifted copy has overlap of length ell. The low segments aP,aU,aV,center,bV reversed,bU reversed,bP reversed align with high segments reflected bP, reflected bU, reflected bV, reflected center, reflected aV, reflected aU, reflected aP, shifted by one digit into those high segments. The terminal pump neighbor equals the ordinary repeated neighbor (and the k=0 omissions agree too). For Pval the exact overlap raw chunks are

    [4,1,6,4,4,4,4],
    [5,5,4,4]^k,
    [5,6,7,4,3,5,5,5,4,4,5,4,8],
    [8],
    [4,5,4,4,5,5,5,3,5,8,5,4,4],
    [5,5,4,4]^k,
    [4,4,5,6,0,5,5].

All sums are ≤8, so the physical product Y=(U10+1)Pval is carry-free in the overlap. Its full true width is d+u=3s−1, leading1, units0. Reflection at this actual width gives exactly

    Z=A(Y)=(U10+1)Pprime=(10S+1)(S−1)H +99·10^h(10S+1).

Thus the Run27 positive factor retention is independently verified for every k. Z has the same width 3s−1, leading1, units1 (unpaired exterior digits of Pprime). This is the actual mixed-sign role with a localized center charge, not a relabeled factor.

Now the overlap of Pprime with its shifted copy in Z is not carry-free. Its exact raw and real outgoing binary carry chunks are

| segment | overlap raw | outgoing carry bits |
|---|---|---|
| aP | 9,6,6,10,9,8,8 | 0001100 |
| aU (k) | 9,9,9,9 | 0000 (k copies, low0 persists) |
| aV | 9,10,12,12,8,8,10,10,9,8,9,9,2 | 0111001110000 |
| center | 17 | 1 |
| bV reversed | 2,10,9,8,9,10,10,8,8,12,12,10,9 | 0110011001111 |
| bU reversed (k) | 9,9,9,9 | 1111 (k copies, high1 persists) |
| bP reversed | 8,8,9,10,6,6,9 | 0001000 |

The true incoming overlap bit is0, the central 17 forces outgoing1, both repeated stock ports are fixed, and final outgoing bit0 (so no carry into the upper unpaired tail). In particular the overlap binary tape is nonzero at EVERY k, including k=0. Let C be the integer obtained by reading these carry bits in order as MS-first digits (leading zeros allowed). Thus
    0<C<10^ell,
and C has only digits0/1. Its reflected carry debt in the full width 3s−1 is exactly S C: an outgoing bit at overlap index u+i has reflected decimal weight (3s−1)−2−(u+i)=2s−4−i= s+(ell−1−i). Reversal of the actual plus product therefore yields the **literal** identity

    rev(Z)=(10S+1)rev(Pprime)−99 S C,
    Wnext=A(Z)=(10S+1)A(Pprime)−99 S C
          =(10S+1)(S−1)(2H−99·10^(h−1))
             +99[(10S+1)9·10^(h−1)−S C].

The latter is a real mixed-sign phase debt evolution. It keeps the two center-pulse contributions with their correct sign and the actual overlap charge. The next state is not obtained by scaling or by choosing a formal carry tape.

## 4. Exact old-factor loss at both signs; redesign gate

From the preceding identity, 10S+1 divides Wnext only if it divides 99 C (S is a unit modulo 10S+1). This is impossible since 0<99 C<10S+1. In particular Z is nonpalindromic: otherwise A(Z)=2Z would retain that factor.

Reduce the same identity modulo S−1. The actual next residue is

    Wnext ≡ 99(99·10^(h−1)−C) mod(S−1).

Thus old minus-factor regain would force (S−1)/99 to divide C−99·10^(h−1) (s is even). Both nonnegative C<10^(s−3) and the centered pulse 99·10^(h−1) are strictly smaller than (S−1)/99 for h≥20, s=2h+4. Their difference is therefore zero if divisible. But equality C=99·10^(h−1) is impossible for a binary decimal carry tape, because the latter has two 9 digits. Hence both original sign factors are lost by Wnext for every k. No same-factor recursive cycle through this exact centered phase becomes possible merely by repeating the stock.

A useful conditional redesign gate is stronger than the particular amplitude99: if another physical realization were to preserve the same two-site skew Pprime−rev(Pprime)=99·10^h(1+S/10) while changing its centered old-minus residue to c·10^h for an integer c bounded independently of h, then old-minus regain in its next plus phase would require
    (S−1)/11 | (20c−1089)10^(h−1)−9 C.
Here as before C is the binary overlap tape with length ell=s−3. For all sufficiently large h, the absolute difference is strictly below the divisor (the 9C term is already <(S−1)/11 and the bounded c term is of order10^h), so equality would hold. It forces 9|c, say c=9r, and C=(20r−121)10^(h−1). A negative coefficient is impossible, and a nonnegative coefficient ends in digit9 modulo10, not binary. Thus changing only the bounded centered residue amplitude cannot regenerate this old factor while preserving the same exact skew carry-site pattern and physical chart. A different skew/carry role is genuinely needed. This conditional statement does not exclude other Run27 product-state words with different true center, overlap width, or literal factor signs.

The three actual states Y,Z,Wnext all have width 3s−1 and are nonpalindromic: Y endpoints1/0, Z cannot palindrome by the proved plus loss, Wnext endpoints2/2 but has exact unequal paired digits 8 and9 at outer index2. Indeed Z has first four raw sums [2,2,8,14] from its unchanged Pprime exterior blocks; the strict inward high carry into q2=8 is1 from q3=14, whereas low incoming from q1=2 is0, and both outgoing carries at q2 are0. Both clocks Y→Z→Wnext are true flats. No later forward clock is asserted.

## Verification and remaining obligation

Run27CenteredMixedSign.lean checks the repeated port words, two isolated carry sites, exact overlap carry strings, integer centered polynomial coefficients/expansions and integrality, reflected two-site skew shift, old-minus residue algebra and bounded-amplitude coefficient gate. The physical full-word adapter, proof of the displayed polynomial coefficients by direct word assembly, true-width reversal, and rank obstruction are paper arguments, not imported original semantic Lean statements. Exact source blob b2e6b1512847b9b40cc04c6899bf1a0801840b34 passed strict Lean 4.19.0 (`-t0`, warnings as errors) and official `lean4checker`, exit0, all twelve printed endpoints standard axioms only.

run27_centered_mixed_sign_check.js uses the actual Run27 label word, computes the stable normalized segment blocks, builds exact polynomials from geometric repeated blocks (never interpolation), checks printed coefficients and overlap carries, then verifies the original literal Y→Z→Wnext for the three existing named k=0,1,2. The actual widths are131,155,179; in all three Y head10043334, Z head11476678, Wnext head22953357, endpoints10→11→22 and no palindrome. Both old-factor residues are nonzero. These diagnostics are not extrapolation of a guessed polynomial, nor a forward horizon beyond the one necessary mixed-sign phase.

No positive recursive role found: the two exact factors acquired/retained by Run27 become a coupled signed state with a centered defect, but the very next physical phase loses both. A genuine return needs a different carry-site pattern or a new factor/mixed grammar, not another fixed stock or a formal free debt. No Lychrel existence claim.
