# Original A-third seventh-coordinate histories

Status: COMPLETE_SOURCE_PENDING_INDEPENDENT_REVIEW_UNCOMPILED_UNREPLAYED.

## Original scope

Let \(Q_s=\mathrm{rows}[b+s]\), \(a_{s,i}=Q_s.\mathrm{getD}(i,0)\), \(H_s(k)=\mathrm{highCarry}(b+s,Q_s,k)\). Coefficient indices are zero-based. The independent offset is \(b=0,80,160\).

The public hypotheses are original caps together with
\(Q_{31}.take\,5=[8,10,10,9,13]\),
\(Q_{27}.take\,5=[14,13,6,4,6]\),
\(Q_{25}.take\,5=[8,12,10,5,11]\).
The existing A-forward theorem derives width>=7.

The exact A4 theorem selects
\(Q_{26}.take\,5=[17,5,1,12,3]\), \(H_{25}(5)=1\).
A-forward's exceptional sixth26=9 candidate requires fifth26=12; the actual fifth is3. The remaining sixth26 domain is0,2,4,11,13.

The exact A3-earlier theorem gives
\(Q_{23}.take\,6=[16,11,8,10,11,13]\),
\(Q_{24}.take\,6=[14,3,18,1,4,7]\),
\(H_{23}(6)=0\).

## Original22 lower bound

Accepted Terminal20To22Profile fixes second22=11. Actual22 depth5 gives
\(Q_{22}.take\,5=[18,11,q,r,s]\), with
\(q\in\{6,15\}\), \(r\in\{4,13\}\), \(s\in\{7,16\}\).
All products remain available.

At depth6, write \(f=a_{22,5}\), \(c_6=H_{22}(6)\). The actual equation
\[
(f+(s+(r+(q+1)/10)/10)/10)\bmod10+
(s+(f+c_6)/10)\bmod10=13
\]
gives f=6 or15 after splitting the actual quotient \((f+c_6)/10\).

At depth7, write \(x=a_{22,6}\), \(c_7=H_{22}(7)\). The next output is
\[
(x+\ell)\bmod10+(f+(x+c_7)/10)\bmod10=v.
\]
The second summand is6/7 when f=6,5/6 when f=15. Thus v>=5 without fixing the actual left carry \(\ell\). Depth6 and depth7 inward carries remain distinct.

## Original25 sixth inverse

Write \(u=a_{25,5}\), \(k=H_{25}(6)\), \(z=a_{26,5}\).
The actual stationary edge gives
\[
(u+1)\bmod10+(u+k)\bmod10=z,\qquad (u+k)/10=H_{25}(5)=1.
\]
For z=0,2,4,11,13, the exact triples are
(9,1,0),(10,1,2),(11,1,4),(15,0,11),(16,0,13).
The ninth-coefficient crossing (9,1,0) remains.

## Actual23/24 linkage

Put \(v=a_{23,6}\), \(c=H_{23}(7)\), \(w=a_{24,6}\),
\(j=H_{24}(7)\), \(h=H_{24}(6)\).
The actual recurrences and depth7 edges give
\[
(v+c)/10=H_{23}(6)=0,
\quad (v+1)\bmod10+(v+c)\bmod10=w,
\]
\[
w\bmod10+(7+(w+j)/10)\bmod10=u,
\qquad h=(w+j)/10.
\]
The moving24 source depth7 targets original25 depth6. No same-row carry depth is replaced by a free bit.

Combining v>=5, coefficient bounds<=18, actual carry bounds<=1, both equations, the five (u,k,z) profiles yields exactly:

| v | c | w | h | u | k | z |
|---:|---:|---:|---:|---:|---:|---:|
| 5 | 0 | 11 | 1 | 9 | 1 | 0 |
| 5 | 1 | 12 | 1 | 10 | 1 | 2 |
| 6 | 0 | 13 | 1 | 11 | 1 | 4 |
| 8 | 0 | 17 | 1 | 15 | 0 | 11 |
| 8 | 1 | 18 | 1 | 16 | 0 | 13 |
| 9 | 0 | 9 | 0 | 16 | 0 | 13 |

When v=9,c=0, the stationary output is w=9. Then j=0 gives u=16, whereas j=1 gives17, outside the five profiles. Thus w=9 implies H24(7)=0. H24(7) is unspecified otherwise; H26(6) is unspecified throughout.

## Provenance

Nine complete copied declarations are byte-exact: eight from source7f699, one from01ba. Four scalar lemmas, one private original-row adapter, one public adapter are new. HELPER_IDENTITY.json binds all complete bodies. Five accepted foundations and three independently source-reviewed pending modules are the eight direct imports.

No extra public width/carry premise is introduced. This necessary six-case history does not exclude the whole A3 arm or decide P196. Compilation, official replay and endpoint audit remain pending. No solver, census, archive, cache, ledger or ref operation was performed for this source.
