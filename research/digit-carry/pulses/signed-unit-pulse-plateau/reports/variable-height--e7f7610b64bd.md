# Variable-height 11-quotient classification and signed 99 contact (2027-01-01)

Status: exact all-width paper classification, actual safe flat/growing signed local branches, actual growing two-clock centered coalescence. **Not an all-time orbit or bounded-root renewal.** Lean companion is unchecked because the toolchain remains inaccessible. This extends the unit-pulse plateau theorem rather than repeating the native fixed antecedent.

## 1. Complete numeric classification, heights 1 through 9

For positive canonical C,N of common true width L>=2, let r=Q_C-Q_N be the symmetric raw difference, units first. Suppose
  f(C)-f(N)=11*k*10^p, 1<=k<=9, 0<=p<=L-2,
where q=L-2-p and m=|p-q|. All tapes below are padded on both ends with min(p,q) zeros. The table gives the only possible symmetric raw tape; a tape is physical iff its coefficients are in [-18,18] and any true singleton center coefficient is even.

- p=q: [k,k], all heights.
- p<q:
  - k=1: [1,(-9)^m,1], allowed iff L even.
  - k=2: [2,(-18)^m,2], allowed at either parity.
  - k=9: [-1,10,0^(m-2),10,-1] for m>=2, allowed at either parity. For m=1 the unique candidate [-1,20,-1] is impossible.
  - k=3..8: k times the height-one tape, impossible.
- p>q:
  - k=1: [0,10,9^(m-2),10,0] for m>=2, allowed iff L even. For m=1 the tape is [0,11,0], impossible by center parity.
  - k=8: [10,-11,(-9)^(m-2),-11,10] for m>=2, allowed iff L even. For m=1 the tape [10,-13,10] is impossible.
  - k=9: [10,-1,0^(m-2),-1,10] for m>=2; for m=1 use [10,-2,10]. Both parities allowed.
  - k=2..7: scale the height-one tape, except m=1,k=7 use [10,-24,10]. All impossible.

Proof: the bounded symmetric zero-tape uniqueness argument in README extends to |z_i|<=90 inclusive: the lower-term bound is at most 10*(10^j-1), strictly less than the leading term of magnitude >=10*10^j. Each candidate above has coefficients bounded by 72, so comparing with an actual [-18,18] tape stays within 90. Direct evaluations of the exceptional tapes, before padding, are:
  low 9: -1 + 10*10 + 10*10^m - 10^(m+1) = 99.
  high 9: 10 - 10 - 10^m + 10*10^(m+1) = 99*10^m.
  high 8: 10 - 110 - (10^m-100) - 11*10^m + 10*10^(m+1) = 88*10^m.
The m=1 exceptions evaluate directly. The scaled height-one cases follow from README. Thus the unique tape is forced even if output widths differ or there are digitwise borrows. The listed bounds and center parity give impossibility. Conversely any listed valid tape is numerically realizable: choose Q_C=max(r,0), Q_N=max(-r,0), add one to both outer coefficients (their absolute difference is <18), and split every reflected pair into two legal digits; the true center is already even. This establishes positive canonical sources, not safety for every such split.

This is a variable-height singularity: height nine replaces the unbounded height-one signed plateau by four short markers with an arbitrary zero gap. For separated p,q, its markers are r_p=-1, r_(p+1)=10, r_q=10, r_(q+1)=-1, irrespective of which side p is on.

## 2. No unsigned literal off-center height change

If the outputs have common width and their ordinary digitwise difference is exactly k at p,p+1, zero elsewhere, then any off-center literal reset under common input width must have k=1. This is an all-width exclusion independent of the earlier time calendar.

Write e_i=c_C,i-c_N,i in {-1,0,1}, e_0=0. Output digit difference d_i=r_i+e_i-10e_(i+1).

- k=2 low: r=-18 occurs, so d<=-7 there, contradiction to nonnegative d.
- k=8 high: r_q=10 forces e_(q+1)=1. r_(q+1)=-11 with d=0 forces e_(q+2)=-1. Each intervening -9 keeps e=-1. At p the required d=8 with r_p=-11 would force e_(p+1)=-2. The adjacent odd case was already excluded.
- k=9 separated: e_p=0 (before p either no markers or the reflected (10,-1) pair has returned e to 0). Literal d_p=9 forces e_(p+1)=-1. At p+1, r=10 necessarily forces outgoing C carry1 and N carry0: Q_N<=8,Q_C>=10. Hence d_(p+1)=10-1-10=-1, not 9. The adjacent high odd tape [10,-2,10] likewise forces e=1 then -1 then 1, giving the final -1 rather than 9. Low adjacent is impossible.

The numerical height-nine case remains available via signed digitwise normalization, not via an unsigned literal two-digit pulse.

## 3. Two actual local height-nine branches, arbitrary separation

Take p,q>=4 and |p-q|>=3. Use common raw baseline B=2 except outer reflected pairs at indices 0,1,2 equal (3,10,8) for flat or (18,8,9) for genuine growth. At r=10 markers choose Q_N=8,Q_C=18. At r=-1 markers choose Q_N=9,Q_C=8 (neutral branch) or Q_N=10,Q_C=9 (positive branch). Else Q_C=Q_N=B. Each true center is legal (if odd it is 2). The outer raw odd coefficient ensures both inputs are nonpalindromic; actual outputs have first4/last3 in flat or first1/last8 in growth.

At q,q+1 the carry difference 1 then 0 gives zero output difference. The guard and intervening common raw2 reset the common carries before p. At p,p+1,p+2 the neutral branch has e outgoing 0,1,0; the positive branch has -1,1,0. Thus in true output width M=L+g the **actual digit difference**, not only the integer difference, is:
  neutral: (-1,0,1) at p,p+1,p+2;
  positive: (9,-1,1) at p,p+1,p+2.
Both represent numerical difference 99*10^p. All other differences are zero. Hence the NEXT original integer difference is exactly
  neutral: 99*(10^p - 10^(M-3-p)),
  positive: 99*(10^p + 9*10^(M-3-p)).
No hidden signed borrow convention is imposed: these follow by reversing the two actual decimal digit tapes and subtracting their integer evaluations. The mixed amplitude 9 is a genuine physical option. It is not yet a return of the full paired state.

## 4. Centered growing coalescence (actual finite paired ancestry)

There is an exact contact branch at even source width L=2p+2, p>=4. Use common raw B=2 except outer pairs (18,8,9), and set the central pair Q_N=1, Q_C=10. All reflected sums are legal. Both source numerals are safe (raw pair 9 is odd). The common carry into the center is 0. The C center generates and preserves carry1 at both cells; N carry remains0; the following common raw2 resets it. Thus their actual output difference is (-1,0,1) at p,p+1,p+2. Both first clocks are genuine G, output width L+1=2p+3, first1/last8. This triple is antisymmetric about the **true odd center**, so the two output raw tapes are exactly identical. Therefore f^2(C)=f^2(N) literally. The common second clock is also G: next outer sum9, next inner pair17 forces terminal inlet1, so common output first1/last9 is safe.

Example p=4:
  C=9892910009 -> 18893102998 -> 108813242879
  N=9892100009 -> 18892112998 -> 108813242879
This is a two-clock collision with a two-digit width gain for arbitrary p, not an unequal-clock selector or a cyclic return. It demonstrates a new variable-height signed contact mechanism; it is deliberately not presented as a generic novelty claim about two-step erasers (other repo carry-gauge erasers already exist).

## 5. Remaining constructive obstruction

The height-one inverse requires nonlocal signed charge; height nine evades that charge in the numeric tape but necessarily exits unsigned off-center literal pulses. The signed local branch and true-centered collision identify a more flexible state class for future renewal, but a proof that one actual finite seed repeatedly returns to that class with the required physical cap clocks and safety remains absent. A single exact six-clock same-width-pair pulse-return constraint (width12, growth calendar GFFGFF, p0=p6=2) was UNSAT; this is only a finite diagnostic and not an all-width or all-calendar exclusion. No broader cap/horizon scan was performed. No Lychrel existence claim.

Independent replay: height9.py verified 7,341 actual numerical realizations, 4,800 safe signed local flat/growth branches, and 96 safe centered two-G coalescences. Algebraic proofs above establish their arbitrary-width scope. Lean source is unverified; no custom axioms or forbidden proof shortcuts are included.
