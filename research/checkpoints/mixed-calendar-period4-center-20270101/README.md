# Mixed P11/P53 calendar: period-four true-center stock and variable-reset obstruction

Status: exact paper construction of an interior stock and true-center return, with reproducible integer controls. NOT a complete exterior-to-center renewal, NOT Lean-kernel-verified, NOT a decimal Lychrel existence proof. No changes to the original definitions. No solver, cap-width census, or long-horizon orbit scan.

Sources: original FoldedCarryTransducer/Definitions.lean blob 7742b0b922e0e2de96fa9fba46253f11d211bac2; P11 recharge commit 744faad8434b028a044863c1613321167a324441; P53 thick return 31f43aec2834d10c804d3f51a7fed6729f747304; verified P53 variable-time recharge c197a51e2f92858803fab0950dbb5f7a3758c595; ordered homogeneous ancestry dd3fb543c01695cb2d69b21d0eeebe581bfa3be7. The requested two periodic-compiler SHAs returned 422 and issue 965 returned 404. Serotine registration returned AGENT_LIMIT. No other agent was stopped.

## 1. Exact mixed-clock periodic bulk

Write F for actual overflow 0 and G for actual overflow 1. On a periodic coefficient tile U of period M containing a non-nine letter, the cyclic low and high carry states are uniquely determined: a single non-nine resets the bit, and the carry transfer around the complete period is constant. Let u_i and v_i be the corresponding emitted low and high digits at ordinary folded cell i, using the same exterior-to-center orientation. The next periodic tile is

    F(U)_i = u_i + v_i
    G(U)_i = u_i + v_(i-1 mod M).

This is precisely the original full-port interior rule, including the G delay. Rotation commutes with both maps. Complementing every coefficient by 18-q complements both carry bits and emitted digits; hence a nonconstant antiperiodic tile with U_(i+2)=18-U_i retains this relation as long as it has not collapsed to all nine.

Explicit useful algebra for M=4, U=(a,b,18-a,18-b), a,b != 9. Define A=a-9*[a>9], B=b-9*[b>9]. F sends the two leading coordinates to (f(a),f(b)), where f(x)=2x+1-20*[x>9]. G sends them to (9+A-B,A+B). For U=(9,b,9,18-b), b!=9, F sends the leading coordinates to (9,2b+2-22*[b>9]); G sends them to (8-b+20*[b>9],b+10-20*[b>9]). The other one-nine mode follows by rotating. These are direct digit-and-carry equations, not mod-9 approximations.

Use the actual P11 clock word A=00001110001 and the P53 thick 24-clock word B=(1000)^6 (0=F,1=G). The latter was independently replayed on the published P53 four-stock seed with all four stocks length 20. The mixed calendar C=A B 11 has 37 clocks, 12 growths. Start at U=(2,16,16,2). Exact endpoint tiles:

    initial: (2,16,16,2)
    after A: (16,2,2,16)
    after B: (3,3,15,15)
    after G: (9,6,9,12)
    after G: (2,16,16,2).

All 37 intermediate tiles are nonconstant and primitive period four; at each clock at least one of the four pairs (u_i,v_(i-g)) is literally unequal. The companion checker produces all phase rows, cyclic cut carries, true G delays and unequal-digit witnesses. This is a genuinely mixed-calendar stock return, not a physically attached head cycle.

## 2. Exact true-center closure, including odd centers

Let the full raw symmetric coefficient row be P C reverse(P), with exterior prefix P of length H, and C a periodic central segment of length R. Initially C=U^k, R=4k. Denote cyclic emitted forward digits on C by u_i. Because C_i=C_(R-1-i), uniqueness of the cyclic carry implies v_i=u_(R-1-i) with periodic indexing. For g in {0,1}, the output periodic tile is

    V_i = u_i + v_(i-g) = u_i + u_(R+g-1-i).

Thus its central segment of length R+g is symmetric, and for an odd central segment the true middle coefficient is twice the actual single digit. No center pair is duplicated or invented. If the exterior prefix supplies the exact cyclic low carry at cut H and the true cyclic high outgoing carry and, for G, the preceding emitted high digit (delay), the actual full normalization on C agrees with the cyclic normalization. The central segment of the next raw row is exactly the R+g letters of V, including the true center. This is a sufficient local physical gluing condition, not an assumption that the required head already exists.

With a matched exterior throughout C's 37 clocks, R increases by 12, and the original tile returns. At least one full folded tile (R>=8, and every ordinary clock uses the true center) supplies an unequal emitted digit pair at each clock. Therefore a single genuine finite head return with the required ports would yield a finite positive seed by induction, increasing full central tile count by three each round. Folded tail phase changes by two cells after one round and returns after two rounds; using the full central symmetric segment handles both phases exactly.

An exact scalar head schedule exists for this clock calendar. At the exterior q0>0, with true incoming high bit r in {0,1}, the overflow is floor((q0+r)/10); F gives q0'=2q0+r, G gives q0'=q0 mod 10 + 1. The following scalar sequence obeys those equations:

    1,2,4,9,18,9,10,1,2,4,9,10,
    1,2,5,10,1,2,5,10,1,2,5,10,1,2,5,10,1,2,5,10,1,2,4,9,10,1.

It is NOT sufficient to assume the r bits independently realizable. In particular the known P11 head returns with q0=1, whereas this mixed calendar requires q0=10 at the P11/P53 switch. Its ordinary scalar trace is not the actual P11 head. The q1-projected relation permits starting q1=2 or3 to return into 0..8 when subsequent incoming high bits are left free; that is not a multi-column or complete-path result. The one-cell fixed head cannot attach to the displayed initial tile: the two possible starting tile cuts with low carry zero are before its first 2 or first 16. At the first cut the cyclic low carry becomes 1 after two F clocks while the scalar head is q0=4 and emits low carry 0. At the second cut the first scalar F produces q0'=3, incompatible with the required four-F block (and the displayed scalar path). The corresponding complementary/rotated cases require separate analysis. No larger cap enumeration was performed.

## 3. Conditional nonperiodic counter-reset law

The central construction also permits changing exterior widths. At round j, with exact current full central segment and matched head path, let the exterior absorb delta_j >=0 folded cells from each end of the returned central segment at the round boundary. This merely chooses a new cut; it does not change the integer. Its periodic word rotates by delta_j modulo four, and both physical center parity and symmetry are retained by the literal symmetric crop. Cyclic normalization commutes with rotation. The central full length satisfies exactly

    R_(j+1) = R_j + 12 - 2 delta_j.

Hence a sufficient stock reserve condition is sum_(i<j) delta_i <= 6j+(R_0-8)/2 at every boundary. Every actual clock remains nonpalindromic if the corresponding prefix really supplies the exact port trace and R_j>=8.

For example take R_0=4k_0, k_0>=3, and let each pair of consecutive rounds absorb either (4,8) or (8,4), in any order selected by an arbitrary nonperiodic binary sequence. The tile phase never changes at the cuts, and the integer stock counter has exact updates k->k+1 or k->k-1 respectively, returning to k_0 every two rounds and never dropping below 2. Exterior widths grow by 12 every two rounds while the true center remains exact. This is an inductive nonperiodic **resource reset law conditional on physically realizable exterior transitions**. It is not a constructed exterior, and does not establish existence. It replaces a fixed-head assumption with a precise zero-average-debt obligation for the new mixed calendar.

## 4. Obstruction to bounded bridges between the published double-contact recharge species

This is a different consequence for the already published P11 and P53 families, allowing arbitrary rank changes, periodic-stock species and calendars inside a bridge. It rules out alternating the two existing double-contact macros with bounded-duration reset bridges, even if their integer parameters change.

Write s=11 or53, r_s=4 or6 respectively. The source has four designated homogeneous stocks 9^m,18^a,9^n,0^b and fixed collars of total folded length C_s. For P11 a=4k+1,b=2k+1; for P53 a=6k+13,b=3k+7. Both have a-2b=-1. After the known variable-time contact, the actual odd-center output has two designated stocks 18^X,0^Y with fixed collars of total folded length K_s, where

    X=m+r_s k+alpha_s, Y=n+r_s k+beta_s,
    (alpha_11,beta_11)=(22,23),
    (alpha_53,beta_53)=(33,35).

These follow literally from the two cited endpoint formulas (m=9+u,n=9+v or m=15+u,n=15+v). For P11 C_11=116,K_11=83; for P53 C_53=206 and K_53 is the fixed sum of the three endpoint collar lengths, not a variable.

Suppose an arbitrary genuine bridge of T clocks, G overflows, leads from this odd endpoint to the next even source of either species. Define D=2T-G and Delta=(G+1)/2, the actual folded width increase. Each extreme stock x=0 or18 retains a homogeneous inherited core of length max(0,length-D). For one clock, input interval [a,b] maps to a same-color core [a+1,b-1+g] because both normalizer carries have reset on that extreme letter. Induction yields the claim even across arbitrary ranks; the true folded width never decreases and the core's right endpoint does not advance. The two cores are disjoint.

The number of terminal folded cells outside both inherited cores is
    U=K_s+Delta+min(X,D)+min(Y,D)<=K_s+Delta+2D.
Thus the next designated neutral stocks obey m'+n'<=U. The next 18 stock lies outside the inherited zero core, so a'<=X+K_s+Delta+D. The inherited zero core can only occupy the next zero stock and fixed collars, so b'>=Y-D-C_(s'). These bounds do not require that the cores survive, or that the target runs are maximal. Substituting the exact next simultaneous-contact ratio a'-2b'=-1 gives

    r_s k <= m-2n + K_s+Delta+3D+2 C_(s')+1+alpha_s-2 beta_s.

For a sequence of contact-and-bridge stages indexed j, the previous bridge also yields m_j+n_j<=K_(s_(j-1))+Delta_(j-1)+2D_(j-1). Therefore, for j>=1:

    r_(s_j) k_j <= K_(s_(j-1))+K_(s_j)+2C_(s_(j+1))
      +1+alpha_(s_j)-2beta_(s_j)
      +Delta_(j-1)+2D_(j-1)+Delta_j+3D_j.

For genuine exterior q0, floor(log2 q0) increases at least 1 on F and decreases at most 3 on G, with values 0..4. Consequently T<=4G+4. The two variable terms above are bounded by (29G_prev+33)/2 and (43G_curr+49)/2. In particular for consecutive P11 stages:

    4 k_j <= 416 + (29/2) G_(j-1) + (43/2) G_j.

If all reset bridges have uniformly bounded duration, all k_j after the first are bounded by this inequality, and all m_j,n_j by the preceding core-exterior count. The source widths are then bounded. Original ordinary reverse-and-add strictly increases every positive integer and digit length cannot decrease, so an infinite sequence with bounded source widths is impossible. This excludes any infinite alternating or nonperiodic choice of these two double-contact species with bounded bridges; no assumption of bounded intermediate rank, homogeneous bridge, fixed head, or fixed calendar. If k_j is unbounded, at least one adjacent reset bridge must use linearly many genuine overflows. It does NOT exclude macroscopic-time resetting, different contact endpoints, or a mixed periodic reservoir that survives the contact.

## 5. Reproduction and remaining goal

Run the companion check.py with Python 3.10+. Executed exact 37 cyclic transitions and 148 separately realized one-clock full symmetric raw integer controls, four widths each. For each control normalize with incoming carry zero, assert the actual overflow, compare the actual integer with ordinary decimal reverse-and-add, and compare the central core with the cyclic output including actual odd-center parity. Each local row has a literal nonpalindromicity witness. These independent one-clock controls do not concatenate into one finite-seed orbit. The exact cycle and stock induction are the paper argument above. No local Lean/lake runtime, so no strict Lean command, kernel replay or axiom audit was performed. No forbidden proof shortcuts or new axioms.

Next construction obligation: find a genuine exterior return supplying the 37-phase cut trace (or a uniform variable-width head transition satisfying the explicit crop budget) by analytic arithmetic, not by redoing the native fixed-cap census. The P11/P53 bounded bridge route is rigorously obstructed; the period-four stock has a true centered return and supplies safety independently of the head once attached. The head remains the missing physical constraint.
