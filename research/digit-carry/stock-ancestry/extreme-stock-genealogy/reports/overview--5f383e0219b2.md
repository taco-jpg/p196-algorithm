# Extreme-stock genealogy and birth budget (2027-01-01)

Unresolved; paper proof and independent arithmetic, not Lean-checked. Intake main ae285bbee256336d2124272d0b42b389349b5145 and terminal-scalar-front checkpoint at 2988f90fd609a1841e5451016ae96a8bb506e15d reviewed. The unchanged definitions in lean/P196/Foundations/LychrelDigitSums.lean were read.

## Exact global ancestry

Use folded raw coefficients q_i, low/high emitted digits L_i,H_i, actual center digit or absence. In flat clocks q'_i=L_i+H_i; growth q'_0=1+L_0, q'_i=L_i+H_(i-1), with the actual emitted center supplying L_m if an odd old width grows. For a maximal output extreme run s in {0,18} of length k>=3 on [a,b], overlap [a,b-g] has both emissions equal u=s/2. In G a>=1 since head is 1..10.

The two incoming and outgoing bits coincide whenever both emissions equal u, by q+c=u+10c'. The only (q,in,out) triples are (0,0,0),(9,1,1),(10,0,1) for u=0 and (9,0,0),(18,1,1),(8,1,0) for u=9. Adjacent double-emitting cells exchange in/out because the high carry runs oppositely. A transient triple cannot be adjacent to any triple in its own list. Thus the overlap (at least two cells) identifies a unique maximal parent run of q=s or q=9 with equal ports. Each parent has at most one long child because the bulk emission is contiguous and every long child overlaps it. No long extreme merges across different parents.

For a parent extreme run [l,r] of length n, F cannot extend a long child beyond the parent. G emits s on [l+1,r]. At the left boundary equality would require both L_l and H_(l-1) equal u. With rbit=s/18 the adjacent nonstock coefficient would have to be 10 for s=0 or 8 for s=18, but its outgoing carry into the stock is 1-rbit, contradicting L_l=u. The same argument with low/high exchanged excludes extension into the next old pair. The head cannot be extreme on G. At the center one new pair is possible on odd-width growth. Hence a long inherited extreme child in G has length n-1, possibly n for a terminal stock on odd-width growth. A nine parent with equal ports produces its whole run under F, or length at most n+1 under G.

Let E_t=sum(max(k-2,0)) over maximal extreme runs, C_t=count of runs of length >=3, T_t=indicator of such a terminal run, B_t=sum(k-2) over long children of nine parents, g_t=overflow bit, o_t=old width parity. Unique ancestry and extinctions prove

    E_(t+1) <= E_t - g_t (C_t - o_t T_t) + B_t.

This handles arbitrary internal positions, stock number, contacts and actual growth calendar. If births cease, long extremes eventually vanish: even-width growths occur infinitely often on any positive ordinary orbit (strict increase implies unbounded width). Each extreme lineage of initial length n is finite, lasting at most 2n further growths. In particular no permanently nondepleting extreme stock or recurrent separated scalar-stock template retaining an extreme species can give an existence certificate. This is not an impossibility theorem for general decimal Lychrel numbers; non-extreme species and repeated genuine births remain open.

## Constructive birth from nonconstant stock

For every k>=1, actual folded transitions (semicolon separates the true center) are

    ((1,10)(4,4,14,14)^k(0);4)
      -> ((3,0)9^(4k)(1);8)
      -> ((6,0)18^(4k)(3);6).

Both flat: the first repeated block has opposite entering carries at each 4 or 14, yielding nine. In the next state the bulk nine has equal zero ports and yields eighteen. Head, tail and true centers are as displayed by direct carry arithmetic.

Source nonpalindromic by odd first pair sum. A flat palindromic result forces all carry bits zero: symmetry forces c_i=c_(L-1-i), c_(i+1)=c_(L-i), then period two and both zero endpoints. Hence both clocks are safe (raw coefficient 10, then raw center 16). On a growth palindrome first raw coefficient must be 11 since first emitted digit=1 and final carry=1. Inductively q_(i-1)=11c_i and c_(L-i+1)=c_i imply by palindrome symmetry q_i=c_(L-i)+10c_(i+1), so high outgoing c_(L-i)=c_(i+1), giving q_i=11c_(i+1). Thus raw 18 always protects the next clock. The new stock can shrink by at most two per clock, giving at least 2k additional safe clocks after birth. This is only an arbitrarily long finite horizon with increasing seed size. Need a second macro regenerating (4,4,14,14) or another equal-port-nine-producing species, with cumulative birth mass covering forced loss.

## Reproduction status

Independent Python run: 60,022 ordinary integer/full-carry/true-center comparisons and mass inequalities, 62,697 long descendants, 5,279 births (2,805 zero and 2,474 eighteen), 22,942 forced loss units, 11 birth-family controls and 18 adjacent local cases, all passed. Inputs include structured runs. Lean and Lake --version exit 127. Serotine authenticated but registration returned AGENT_LIMIT; no agent was changed. No infinite-safety certificate.
