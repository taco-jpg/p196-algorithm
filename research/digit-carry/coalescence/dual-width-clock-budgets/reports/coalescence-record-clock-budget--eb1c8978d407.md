# Dual-width coalescence: clock and growth budgets

Researcher #1029; 2027-01-01. Scope: exact mathematical obstruction to a specific variable-clock coalescence descent route. No existence proof. Lean source in ClockBudget.lean.txt is UNCOMPILED. Local Python exhaustive arithmetic check (check.py) is not kernel evidence. Main inspected at 0b44bc6cf034253ff7882a8e8ef06697e42a420b. The cited descent-draft object 9ac0dd215d937023ca3596d0d46d20e3c52a70a0 could not be fetched (GitHub 422). We use its user-supplied mathematical description, not its unseen text.

## 1. True numeric dual-width collision

F(x)=x+reverse10(x), original definitions. A dual-width collision output y is an integer y=F(x)=F(z) for positive x,z with different canonical decimal widths. A step retains width or gains one digit (carry 0 or 1). Thus the widths must be m and m+1; the short input grows, the long input does not. Let q_i and r_i denote the full symmetric raw digit-pair sums of the short and long input, respectively, indexed from units. Let c_i and d_i denote their actual incoming carries. Equality of the actual result digits follows from canonical uniqueness (DecimalDigits.value_injective); the shared leading output digit is 1.

For the long input: its outer sum r_0>0, and 1=r_0+d_m, so r_0=1,d_m=0. Thus the units output is also 1, with d_1=0. For the short input, q_0=1+10c_1, and the final carry 1 requires q_0+c_(m-1)>=10. Hence q_0=11. In particular m>=2 since a one-digit input has even raw center. The shared second-leading digit is A=q_0+c_(m-1)-10=1+c_(m-1) in {1,2}. In the long input the outer carries into its second digit pair are d_1=d_m=0. Equality of its symmetric second raw pair gives B+10d_2+d_(m-1)=A, where B is the shared second-low digit. Hence d_2=0 and B=A or A-1. This remains valid when m+1=3, where the two second digit positions coincide; allowing them to differ is only an overapproximation.

Consequently the head (leading, units, second-leading, second-units) of every such output lies in
A=(1,1,1,0), B=(1,1,1,1), C=(1,1,2,1), D=(1,1,2,2).
In usual printed order the first/last two digits are 11...01, 11...11, 12...11, 12...21, respectively. We make no converse claim. In particular many dual-width outputs are palindromes; none of the arguments assumes a safe root merely because it has this head.

## 2. Exact actual two-pair projection

For a physical state of width L>=3 and head (a,b,c,d), set q=a+b, p=c+d. Let h be the actual incoming carry into position L-2; h in {0,1}. Write
u=(p+h)//10, v=q+u, ell=q mod 10, ell1=(p+q//10) mod 10.
If v<10 the new head is (v,ell,(p+h) mod 10,ell1) and growth=0.
If v>=10 the new head is (1,ell,v mod 10,ell1) and growth=1.
The formula follows by ordinary column addition, using q at positions 0,L-1 and p at positions 1,L-2. It includes the true shifted high alignment on growth. Actual width never decreases, so starting L>=3 suffices at all clocks. At odd width 3, h is constrained by the actual center, which is allowed; our finite projection permits BOTH possible h values and therefore cannot falsely exclude a genuine path. We do not assert arbitrary projected paths are physical.

Enumerating the two choices h=0,1 for each of 12 steps from each of the four heads, retaining total growth g and time t, gives the following necessary implications for positive returns to the four-head set:

* For 1<=t<=7, only t=5, D->A/B/C, is allowed. It has g=2. No physical attainability is claimed.
* For 1<=t<=10, 8+P(source)<=t+P(target), where P(D)=0 and P(A/B/C)=3.
* For 1<=t<=12, 3+Q(source)<=g+Q(target), where Q(D)=0 and Q(A/B/C)=1.

These finite predicates are exhaustively checked by check.py, not by arbitrary full-word sampling. The exact source-only Lean draft attempts decidable table proofs and an induction on projected paths. At t>=11 the time inequality is automatic from 0<=P<=3. At t>=13, for actual paths with outer pair sum 2 at both endpoints, the pre-existing DecimalWidthGrowth.lower_potential_step telescopes with canceling endpoint potentials to t<=4g. Thus g>=4 and the growth inequality is automatic. This supplies universal, all-time *bounds* on collision intervals, not an all-time safety invariant.

For r>=1 ordered true dual-width collisions at times t_0<...<t_(r-1), with true widths W_i, summation cancels the potentials:
t_(r-1)-t_0 >= 8(r-1)-3,
W_(r-1)-W_0 >= 3(r-1)-1.
In particular consecutive collisions cost >=5 clocks and >=2 digit growths, and no two successive gaps <=7 exist. The average budget is asymptotically eight clocks and three true digit growths per collision. All widths, centers, and chronological multipliers are unrestricted.

## 3. Record-time transfer theorem (new global obstruction)

Assume an infinite chain of positive real roots x_i and exact macro equalities
F^{a_i}(x_i)=F^{b_i}(x_(i+1)),
a_i>b_i>=1,
with DIFFERENT canonical widths of F^{a_i-1}(x_i) and F^{b_i-1}(x_(i+1)).
This last condition says the final merge in each chosen macro is a genuine dual-width collision, rather than a same-width alias or an equality reached earlier. There is no assumption of fixed width shifts, common suffix, common period, or bounded family count.

Put s_0=0, s_(i+1)=s_i+a_i-b_i, T_i=s_i+a_i=s_(i+1)+b_i, and M_i=max({0} union {T_j:j<i}).
Inductively, for every global t>=M_i with t>=s_i,
F^{t-s_i}(x_i)=F^t(x_0).
Indeed after equality at T_i, both futures agree for all t>=T_i; since M_(i+1)=max(M_i,T_i) and T_i>s_(i+1), the assertion follows for the next root. If T_i>M_i, then t=T_i-1>=M_i and t>=s_i (because a_i>=1). The predecessor from x_i therefore equals the original trunk predecessor. Hence the common output at every strict record T_i is a dual-width collision on the original trunk. Since s_i>=i, T_i tends to infinity, so there are infinitely many records.

For consecutive edge indices,
T_i-T_(i-1)=a_i-b_(i-1) (integer difference).
At a new record, T_(i-1)<=M_i, giving T_i-M_i<=a_i-b_(i-1)<=a_i-1.
Thus if all a_i<=8, every consecutive record gap is <=7. The exact universal return restriction forces all such gaps to be 5, and forces D->non-D. Two such gaps in succession are impossible. CONTRADICTION.

More quantitatively, for any finite such chain with all a_i<=8, there are at most two record times; T_0=a_0<=8, and every T_i<=T_0+5<=13. Since s_(i+1)=T_i-b_i<=12, the total chronological gain is <=12. This is independent of how roots are chosen inside the class. An unbounded sequence of variable macro lengths is not excluded. The same record argument shows that in any infinite such chain at least one of each pair of successive record overshoots is >=8, so infinitely many corresponding forward macros a_i are >=9. The telescoped time and width budgets above apply to all records without uniform bound.

## 4. Implication for the requested construction

The minimum finite hit-time descent mechanism itself is sound when every class element has an exact safe macro, safe comparison prefix and strict positive lag. This finding excludes only the subclass where all comparisons have a last-step dual-width merge, b>=1, and a<=8. It does NOT exclude same-width merge mechanisms, direct class closure (b=0), longer macros, or general coalescent classes. It provides neither an actual nonempty safe closed class nor a direct Lychrel seed. The necessary next construction must exploit longer, nonstationary macros or avoid the last-step dual-width constraint entirely.

No native Lean compilation was available here. The paper argument is separated from the unverified Lean draft; do not register it as kernel accepted until exact Lean 4.19 replay and axiom output are obtained.
