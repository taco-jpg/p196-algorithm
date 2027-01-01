# Oriented ties and variable-delay exact return of the 206 packet grammar

**Scope:** Arbitrary-length exact finite transfer. Local-rule certificate, not extrapolation of finite orbits to an infinite orbit. Common palindromic quotient return at clock 10, optional earlier return at clock 8. No inductive closure or Lean certification.

## Oriented correction and eight packet species

For ordinary-width palindromic d, e_i is actual forward multiplier carry at pair (i-1,i), f_i=e_(L-i) its reflected carry, h_i=[d_i>=5], r_i=2d_i-10h_i. Even when e is asymmetric, exact next quotient:
```
q_i=r_i+h_(i-1)+f_(i+1)-f_i,
```
with possible final h_(L-1). At a sum-9 pair, f_i=f_(i+1) by backward carry recurrence, so the d=4,5 threshold cannot be crossed; bounds at d=0,9 unchanged. The signed discrepancy relative to using e is the derivative of f-e, supported at boundaries of maximal sum9 runs bracketed by opposite non-tie carry types. Retain those defects.

Previous c has simple packet grammar
```
c=206 P(y0,y1,y2) ... P(y_(m-2),y_(m-1),y_m) 602,
000->66  001->43  010->44  011->66
100->34  101->11  110->66  111->88.
```
Low-to-high, y pal binary, m>=4, y0=y1=y_(m-1)=y_m=1. Derive from c_i=v_i+v_(M-i)-9w_i by pairing two edges of each vertex: 1-vertex with 0,1,2 changes gives 88,66,44; 0-vertex gives 66, 34/43 (e-correction -1 on crossing edge, 0 on same edge), or 11 (isolated zero gives s=10,w=1 on both sides). Guards proved in README. The only sum9 ties in c occur at 66/34 or 43/66 interfaces between nonisolated 1/0 vertices. They are isolated, bracketed by opposite non-tie carry types.

## Paired signed update

A_i actual quotient digits, B_i reversed digits, length L. Extend rules symbolically to all binary y with guard bits, not necessarily pal, initially A=B=c(y). For actual pal y, B=rev(A). During ordinary product width, multiplier carries e_i forward on A and f_i backwards on B give raw quotient and reflected digits:
```
R_i=A_i+B_i+f_(i+1)-f_i,
S_i=A_i+B_i+e_i-e_(i+1).
```
Normalize R forward and S backward. For growth append high 1 to A and prepend low 1 to B, true axis shift. This follows exactly from the signed quotient identity in README. Verified calendar FFGF, quotient lengths L,L,L,L+1,L+1, product width ordinary throughout. At final row A=B, cap 79...97.

## All-length local certificate

Companion script uses fixed LOCAL candidate carries, verifies recurrence and every digit range, not arbitrary-length ripple scans. For multiplier x_i=A_(i-1)+A_i, candidate
```
e_i=[x_i>=10 or (x_i=9 and x_(i-1)>=10)]
```
and check e_i=floor((x_i+e_(i-1))/10), zero incoming. Mirrored rule for f. For signed normalization in scan direction with raw X_i:
```
clock0,1: k_i=[X_i>=10]
clock2:   k_i=[X_i>=9]
clock3:   k_i=[X_i>=10 or (X_i=9 and X_(i-1)>=10)].
```
Verify digit X_i+k_(i-1)-10k_i in 0..9. This proves actual carry by uniqueness from incoming zero, including arbitrarily long raw9 runs at clock2. Check terminal carry 0,0,1,0, multiplier terminal zero, actual leading ends, and final A=B. For nonpal at each row compare first four original product digits from either end: low A_i+A_(i-1)+e_(i-1)-10e_i, high B_i+B_(i-1)+f_(i+1)-10f_i. When B=rev(A) these are actual n digits, including top column.

**Local-to-global coverage proof:** All candidates fixed stencils of initial c, zero padding and boundary masks. Dependency interval [a,b] denotes base columns i+a..i+b:
```
stage   A            B
0       [0,0]        [0,0]
1       [-2,2]       [-2,2]
2       [-4,4]       [-4,4]
3       [-6,6]       [-7,5]
4       [-10,7]      [-8,9]
```
Indeed e_i uses A_(i-2)..A_i, f_i uses B_(i-1)..B_(i+1); R uses f_i,f_(i+1), S uses e_i,e_(i+1). First three clocks emitted digit uses raw i and i-1 or i+1; fourth additionally raw i-2 or i+2. B shifted one position after third clock. Masks included: unchanged length or +1, extra digit directly after last original cell (A) or at first position (B). These interval unions cover all dependencies.

At final multiplier recurrence, e_i and e_(i-1) depend on [-13,7], reflected check [-9,11], each 21 cells. Output equality uses [-10,9], 20 cells. Earlier recurrences, digit-range, endpoint carry, leading/cap assertions no larger single local dependence. The only disjunction is inequality of four product digits at the low end of the aligned arrays: union contained in [-13,14] at column0, negative cells fixed padding, at most 15 nonnegative cells with masks. Independent terminal assertions at each end checked separately. Every assertion thus local to at most 21 consecutive base cells (or the short boundary window described).

Every 21-cell c window intersects at most 11 two-digit packets, depending on at most 13 consecutive y bits (including two neighbor bits). Interior window reproduced by retaining those bits and adjoining two 1 guards at each end, taking corresponding column (packet parity preserved). Window touching cap/padding: retain that end and bit context; extend other end with guards outside window. If both ends seen, retain full original short word (free length <=14). Just-cap/padding windows reproduced by sufficiently long short word. All in-window cells, phase and boundary masks agree. Therefore all local checks for arbitrary finite length covered by all words of free-bit lengths 1..14, even nonpal words. Pal y required only for true initial B=rev(A), not local coverage. This is finite verification of local identities for all lengths, not bounded seed evidence.

Script passed all 32766 local-neighborhood representatives. Induction on actual multiplication and signed normalization carries proves four true clocks for every admissible pal y. Together with README: ten clocks GFFFGFFFGF, original width+3, quotient width+4, all ELEVEN actual integer states nonpal. The post-t6 first pal-quotient return varies: y=110011 returns at t8,t10; y=1101011 skips t8 and returns t10. These literal examples demonstrate variable delay, not needed for the common return theorem.

## Blocker

New cap 79...97 does not match original 979 grammar; no recursively closed packet language proved. Next derive local species at 79 output and test regenerative maps across alternative return clocks without symmetric carry assumption. No Lean compiler available; not Lean certification. No schedules or task slots changed.
