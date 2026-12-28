# SAME five-edge fourth-nine / fifth-nine refinement

Status: SOURCE_ONLY_NOT_RUN. The exact files are cached; remote creation and
readback are deferred during the shared GitHub API rate limit.

## Public contract and scope

The new public full13 endpoint takes the six existing words c,e,f,g,h,i,
their six widths, and the complete SixteenTenZeroFiveOlderData record.
It returns that entire record followed by the conditional implication
c[3]=9 -> FourthNineFifthData. No fourth assumption is added to the caller.
The fourth-eighteen sibling and every other parent field remain available.

The new result uses exactly the existing e->c, f->e, g->f, h->g, i->h maps.
There is no predecessor before i, extra canonical choice, actual clock,
lookup, finite census, or claim that this physical profile occurs in orbit196.

## Fourth-column correlations

Write low_j=carry p j and high_j=carry p (L-j) for the SAME input p.
The retained first-three record gives four nongrowing maps followed by the
oldest growing map. With c[3]=9, their fitted column3 equations force:

| input | coefficient3 | low4 | high4 |
| --- | ---: | ---: | ---: |
| e | 4 | 0 | 1 |
| f | 1 | 0 | 1 |
| g | 0 | 0 | 1 |
| h | 9 | 1 | 1 |

The growing i->h law is 9+10*K=X+2+H, with
K=X/10, H=(X+D)/10, X<=18 and D<=1.
Its two correlated rows are (X,K,H)=(7,0,0) and (16,1,1).
The next reflected bit D is retained with its ordinary bound.

## Fit before column4

The parent gives LI>=4. If LI=4, symmetry identifies i[0] and i[3],
contradicting i[0]=10 and i[3] in {7,16}. Therefore LI>=5.
The SAME width equalities then give LH=LG=LF=LE=LC=LI+1>=6.
Named source and target fits precede every column4 transition or map call.
No fifth-column equation is used to establish its own fit.

## Fifth-column bound and saturation

Growing emission gives
h[4]=(i[4]+low4)%10+(i[3]+high4)%10.
The first remainder is at most9. For i[3]=7 the second is at most8;
for i[3]=16 it is at most7. Hence h[4]<=17.

For each nongrowing input X with next reflected bit H, the exact quotient
and emission laws are retained. In the h input the low/high4 ports are1/1;
in g,f,e they are0/1. These equations give the following successive bounds:

    h[4]<=17 -> g[4]<=16 -> f[4]<=13 -> e[4]<=9.

The reflected quotient at e is1=(e[4]+high5)/10. Together with e[4]<=9
and high5<=1 it forces e[4]=9, high5=1 and low5=0. Its emitted c[4] is9.
The same output-nine equation at f, with f[4]<=13, removes its alternative14
and forces f[4]=9, low5=0, high5=1.

The remaining two exact rows are:

| g[4] | g.low5 | g.high5 | h[4] | h.low5 | h.high5 |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 9 | 0 | 1 | 14 | 1 | 0 |
| 14 | 1 | 1 | 16 | 1 | 1 |

The full result also retains i[4]<=18, both high4/high5 bit bounds, its
low5 quotient, reflected high4 quotient, and the exact growing fifth
emission. No additional choice of either reflected bit is asserted.

## Implementation and verification boundary

Only a new module and matching full13 audit are added. All four imported
source records remain byte-identical; the closure has5 nodes and5 internal
import edges, with Std external. Seventeen private helpers isolate the
scalar and width arithmetic. No resource option is changed.

The source was read as a whole and checked against the complete existing
Foundation APIs and the parent data layout. Structural checks verify
identities, imports, exact public type/application/query, whole-parent
retention, and construction inverses. These checks do not execute Lean.
The mathematical assessments are listed separately from those checks.
The parent f8c6 source has genuine VR independent57; its native status
and all new-source native/elaboration/performance status remain pending.
