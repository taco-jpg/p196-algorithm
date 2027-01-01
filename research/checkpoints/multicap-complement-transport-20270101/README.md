# Variable-length multi-cap complement transport

2027-01-01. Paper proof with independent exact whole-integer controls. NOT a Lychrel existence certificate. Companion Lean source is an uncompiled candidate (Lean 4.19 unavailable in this runtime). No active proof registry change. The scope is gauges made from disjoint actual digit-complement pairs, allowing arbitrary disjoint cap positions and arbitrary changes of pairing; arbitrary signed numerical blocks without such a digit decomposition are NOT covered.

## 1. Exact simultaneous selector

Fix canonical width L, units-first digits d and complete physical folded row q_i=d_i+d_(L-1-i). Model each independent payload occurrence and its nine-complement by an edge joining their positions. All remaining positions are free caps. The complement matching M can be arbitrarily nonlocal and need not have a common block length. Physical reflection gives a second matching R, except at a true odd center. The union is an alternating path/cycle decomposition (parallel edges allowed). A chosen digit at the leading position must lie in [1,9], other digits in [0,9].

For one alternating component, orient physical pairs as (x_j,y_j), j=0,...,k-1, with q_j their actual prescribed sums in this component order (not necessarily physical order), and complement links y_j+x_(j+1)=9. Set s_0=0, s_(j+1)=s_j+9-q_j. Then
    x_j=a+s_j, y_j=q_j-a-s_j.
If each x_j has interval [l_xj,u_xj] and each y_j [l_yj,u_yj], the complete feasible starts are the integers in
    [max_j(l_xj-s_j, q_j-u_yj-s_j),
     min_j(u_xj-s_j, q_j-l_yj-s_j)].
For a cycle require additionally s_k=0. For odd L, fix the true center digit q_center/2 (integer, 0..9). Remove it and its complement link if any, fixing the linked endpoint to 9-q_center/2. This leaves the same path/cycle calculation. Enforce the leading lower bound in the appropriate interval.

Proof: physical pair sums give y_j=q_j-x_j, then a complement edge gives x_(j+1)=x_j+9-q_j. Induct. Conversely the displayed digits satisfy every equation and bound; cycle closure is exactly s_k=0. Different components have independent starts. The source is nonpalindromic iff some component admits a start for which 2(a+s_j)!=q_j at one physical pair; this is an exact integer-interval check. The true center is fixed, not a free fake reflection pair. Equal complete folded rows at the same canonical width give exactly the same original reverse-add value, by evaluating the raw sums at 10.

Thus the selector gives actual same-next aliases for arbitrary complementary payload placement and independent caps, without enumerating cap integers or replacing the physical clock. It does not assert that every requested gauge is feasible or that any particular alias is an actual predecessor of another state.

## 2. Exact cut-transport budget (any choice of matching)

Take any subset S of k distinct physical pairs, excluding a true center. Let A=sum_(i in S)(q_i-9). In the 2k digit positions selected by S, let J be the number of complement edges wholly inside; K counts the complement edges with one endpoint inside plus the unpaired cap digits inside. Write their inside endpoint/cap digits as b_1,...,b_K. Then
    2k=2J+K, sum q_i=9J+sum b_j,
    2A=sum_j(2b_j-9), hence |2A|<=9K.
This is an exact cut identity and universal lower bound for arbitrary gauge roles. It remains valid if some endpoints have additional bounds or if the matching contains links to the true center outside S.

If complementary links have physical pair-depth displacement at most r, where depth(j)=min(j,L-1-j), and S is a contiguous depth interval, at most 4r inside endpoints can cross its two boundaries. Therefore K<=4r+C_S, where C_S counts unpaired cap digits inside S. This applies to any matching at that width, including nonliteral reembeddings with unequal caps.

## 3. True physical carry evolution

Let c_i in {0,1} be the actual incoming carry at position i, c_0=0, and r_i=q_i+c_i-10c_(i+1). Let g=c_L; if g=1 append true leading 1. Use fixed depth interval [a,b), 1<=a<b<=floor(L/2), k=b-a. This excludes both physical ends and the true center at every subsequent clock, because the width never decreases. Let A=sum_(i=a)^(b-1)(q_i-9), B the same interval of the true successor's folded row.

Flat g=0: q'_i=2q_i+c_i+c_(L-1-i)-10(c_(i+1)+c_(L-i)). Define T=sum_(i=a)^(b-1)(c_(i+1)+c_(L-i)), e(i)=c_i-c_(L-i).

Growth g=1: the physical reflection is shifted by exactly one, so q'_i=q_i+q_(i-1)+c_i+c_(L-i)-10(c_(i+1)+c_(L-i+1)). Define T=sum_(i=a)^(b-1)(c_(i+1)+c_(L-i+1)), e(i)=q_(i-1)+c_i-c_(L-i+1).

In either case the pointwise identity is
    q'_i-9=2(q_i-9)+9-9*T_i+e(i)-e(i+1).
Summing telescopes:
    B=2A+9(k-T)+E, E=e(a)-e(b).
For flat |E|<=2, for growth |E|<=20. These bounds use only the actual digit and binary carry ranges. All indices are the physical ones, including the G shift. In particular this is not a padded-width or reset-carry approximation.

If the input and successor have any same-fold gauge matchings, with cut capacities K,K', the cut identity yields
    18|k-T| <=18K+9K'+2delta,
where delta is 2 or 20. In a uniformly zero or double-carry corridor, 18k<=18K+9K'+2delta. If both gauge roles have local displacement r,r' and cap stocks C,C', this implies
    2C+C'+8r+4r' >= 2k-2delta/9.
Changing all roles cannot evade the inequality.

## 4. Arbitrary-duration macros; no intermediate gauge needed

Follow m>=1 genuine clocks from any positive canonical source. Keep the same depth interval of length k, with T_t,E_t computed from each actual width. Let
    D_m=sum_(t=0)^(m-1) 2^(m-1-t)(k-T_t),
    U_m=sum_(t=0)^(m-1) 2^(m-1-t)E_t,
    V_m=sum_(t=0)^(m-1) 2^(m-1-t)delta_t.
Repeated exact substitution gives A_m=2^m A_0+9D_m+U_m. Hence whenever the endpoint gauges have capacities K_0,K_m,
    18|D_m| <= 9(2^m K_0+K_m)+2V_m.
No hypothesis about intermediate gauges, rank increments, macro times, or the choice of endpoint roles is required.

A stronger signed consequence uses 0<=T_t<=2k. If T_0=0 then
    D_m=k+sum_(t=1)^(m-1) 2^(m-1-t)(2k-T_t)>=k.
If T_0=2k then
    -D_m=k+sum_(t=1)^(m-1) 2^(m-1-t)T_t>=k.
Thus either initial extreme forces
    18k <= 9(2^m K_0+K_m)+2V_m
        <= 9(2^m K_0+K_m)+40(2^m-1).
For uniformly bounded K_0,K_m this forces m to increase at least logarithmically in k. For endpoint capacities o(k), bounded-duration macros are excluded even with arbitrary later carries and different gauge roles. More generally the nonnegative weighted sums quantify the opposite carry regime required to repay initial debt. If all clocks have the same extreme sign then |D_m|=k(2^m-1); even arbitrary duration cannot permit o(k) endpoint cut capacities as k grows. These exclusions are uniform analytic bounds, not a finite cap census.

## 5. Controls and limits

Independent Python integer controls passed 1,280 exact path/cycle selector-vs-direct comparisons (component sizes 1..4), 5,816 actual flat cut identities, 6,984 actual growth cut identities, and 400 actual variable-duration macro identities. Tests compare actual normalized digits to whole-number n+int(reverse(str(n))) and use independent complementary matchings at each tested endpoint. See check.py. The companion GaugeTransport.lean.txt formalizes the scalar selector, cut mass and macro inequalities as a draft; neither compilation nor official kernel replay was available. The graph decomposition and connection to canonical digits are justified by the paper argument, not claimed formally checked.

Remaining blocker: no all-time family satisfying these transport budgets and every original-clock palindrome guard has been constructed. The obstruction only concerns complementary-digit matchings, not arbitrary signed arithmetic block gauges. The macro debt permits cancellation when the actual carry history allows it. No claim is made about arbitrary orbits, a decimal Lychrel seed, or the specific 196 orbit.
