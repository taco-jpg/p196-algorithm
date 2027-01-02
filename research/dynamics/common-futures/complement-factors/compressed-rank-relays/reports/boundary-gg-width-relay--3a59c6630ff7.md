# Boundary-contact derivative GG width relay

Let x=10, a>=2, Q=x^a, P=Q/10, A=8( Q-1)/9, C=Q-1, B=A+4. Let S be a nonzero binary palindromic mask of length M-1 with occupied first and last positions, all 1-runs and internal zero gaps at least a+3. Set

    N=A x^M-B+9 C S
    N1=(17Q-P-11)x^(M-1)+9(2Q+9)S+7-11P
    N2=(87Q-P-121)x^(M-1)+99(2Q-1)S-132-11P.

The literal original reverse-add steps are N->N1->N2, both growing, true widths W=M+a, W+1, W+2. An independent, larger source is

    V=2(x^(a-2)-1)/9
    A'=7(10Q-1)/9
    C'=2Q+100V+9
    B'=A'+132+11P
    N'=A' x^M-B'+9 C' S.

Then f(N')=N2, with actual true width W+1 (not just a change of padded rank). All four states are nonpalindromes, giving N and N' in the same original safe component with a real one-digit width gain and unequal ages 2 versus 1. This does not give an all-time component: no verified second link N'(a+1)->N(a+1) or replenishment of finite run lengths is claimed.

## Exact generic contact arithmetic

Write S9=9S. For any coefficient C with 1<=C<=10^c, ordinary disjoint run product C*S9 uses a c-digit low complement 10^c-C, an ordinary nine stock of length h-c, and a c-digit high cap C-1 for each run length h; gaps lose c occupied columns. Its width including both terminal caps is span+c, span=M-1, and its padded reverse is Phi*S9 with Phi=10^c-R_c(C-1), because the run/gap mask is palindromic.

Take one further high zero pad and merge the first low complement with one adjacent nine digit. The base word has width span+c+1. Replace its first low block 10^(c+1)-C by 10^(c+1)-D, and its last high block C-1 by T. All remaining blocks are unchanged. Require 1<=D<=10^(c+1), 10^c<=T<10^(c+1), and all runs/gaps >=c+1. This is a genuine true-width word W. Direct block comparison gives the additive balances

    W + D + x^span(C-1) = C*S9 + C + x^span T
    rev(W) + R_(c+1)(C-1) + x^span R_(c+1)(D-1)
      = 10 Phi*S9 + R_(c+1)(T) + x^span R_(c+1)(C-1).

The second identity uses ordinary reversal since T supplies the true leading digit. The low complement adjustment follows from R_k(10^k-D)=10^k-1-R_k(D-1). This also covers the one-run case, where both special caps belong to one run.

For N, c=a, D=C+B, T=10A+C-1. For N1, c=a+1, C1=2Q+9, D1=2Q+11P+2, T1=19Q-P-3. For N', c=a+1, D'=C'+B', T'=10A'+C'-1. Apply the balances with X=x^(a-2), Z=8U_(a-2), and V=2U_(a-2) (so 9Z+8=8X,9V+2=2X). The cap values and their padded reversals are

| role | C-1 | D-1 | T | R_(c+1)(C-1) | R_(c+1)(D-1) | R_(c+1)(T) |
|---|---:|---:|---:|---:|---:|---:|
| N |100X-2|100X+100Z+90|900X+100Z+78|900X-10|90X+10Z+1|870X+10Z+9|
| N1 |200X+8|310X+1|1890X-3|8000X+20|1000X+130|8000X-119|
| N' |200X+100V+8|1110X+117|8000X-22|8000X+100V+20|7110X+111|8800X-3|

Each column is an exact literal block reversal. For N' the contact simplifications use A'+100V+23=800X, hence D'-1=1110X+117 and T'=8000X-22. The three small X=1,10,100 cases of reversing 1110X+117 are direct; for X>=1000 use high fixed cap1110 and low padded cap117.

For N2 the same normalized form has c=a+2,C2=2200X-11,D2=2310X+121,T2=10890X-133, so it too has true width W+2. The added one-cell minimum run/gap guard permits this final representation. Its low units9 and leading1 differ. N1 and N' respectively have units8/2 and leading1/7. N itself has units9 and leading9 but its last two digits09 differ from the reflection of its leading two, which is79 at a=2 and89 for a>2. Thus every physical state is nonpalindromic. No modified reverse or assumed center.

Exact arithmetic gives N->N1->N2 and N'->N2 by the generic balances. The independent literal regression checks the entire finite safe diagram on one to five runs and a variety of stock lengths; Both the generic boundary contact arithmetic and the specialized four-word width-gain diagram are now independently strict compiled under Lean 4.19.0 and official lean4checker. Exact generic blob 0ad242ae4f8cd0bb354a13505f6cc064317626f5 (`BoundaryContactArithmetic.lean`) proves the true-width arithmetic/reversal balances [propext, Quot.sound]; exact specialized blob fa30db8ac92e072c2648db71cf18c742fca03c40 (`BoundaryGGRelay.lean`) proves `boundary_width_relay`, `actual_widths`, and `companion` with only [propext, Classical.choice, Quot.sound]. In particular the exact canonical source, both actual steps, wider companion, and all four safety/true-width guards are machine verified. No sorry, admit, or native_decide. Scope limited to the above actual boundary contact, not an indefinitely repeatable rank gain.
