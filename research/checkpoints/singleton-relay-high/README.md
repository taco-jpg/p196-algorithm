# Selectable singleton relay and reflected-center matching

Status: exact finite all-parameter carry construction; **no all-time renewal or
decimal Lychrel existence proof**. The two candidate Lean 4.19 sources in
this directory were checked arithmetically against their full rows and
repeat cuts, but not compiled here (no Lean executable). Use the
multiwall-variable-recharge checkpoint's dependency extraction and
LEAN_PATH, then strict Lean 4.19 and official lean4checker. No new axioms,
sorry, admit or native_decide are used in the supplied source.

## 1. A true-center rank selector with four independent resources

Use P1, W1 and the A/B/C caps of SingletonRelay, exact blob
094db366945652bf40a87d6d6115d0d86435de61. These are phase 1/13 of the
periodic P53 exterior. Define D = [4,4,14,14]. For all natural u,v,w,k,
and a selector a=10 or a=15, use the even folded word

    P1 9^(u+5) W1 18^(v+5) rev(W1) [a] 9^(w+5) D^k [4].

Then two exact F steps give

    A1 9^(u+6) B1 18^(v+5) C1' [2a-19] 9^(w+6+4k)
    A2 9^(u+6) B2 18^(v+5) C2'(a) [s(a)] e(a)^(w+6+4k)

where C1' is C1 with its last 13 replaced by 14; C2'(10) is
C2 with its last 7 replaced by 8, and C2'(15) replaces it by 9.
For a=10: s=3, e=18. For a=15: s=4, e=0.
The complete cuts are at 54,111,169 in the minimum rows of length
174. For each a, the first two clocks are genuine F, and each row has
a high witness different from 11, giving safety of its successor by
the original digit-sum criterion. The starting word has q0=1 and
can be realized as a positive nonpalindromic decimal integer by using
left digits min(q,9), right digits q-min(q,9) in reverse order.

The proof is local, not an extrapolation from a finite grid. Write
the carry pair at cut i as (c_i,d_i), c forward and d backward.
For F the emitted pair sum is
(q_i+c_i) mod 10 + (q_i+d_(i+1)) mod 10.
The selector consumes state 11 and returns state 10 in step 0.
The final 4 consumes 10 and returns 00 (the actual even center).
The bulk D path is
10 --4/9--> 00 --4/9--> 01 --14/9--> 11 --14/9--> 10.
Thus any number k of copies is an exact loop, and all its emissions
are 9. This primitive conversion occurs already in NeutralSwitchOriginal31;
the new use here is the independent true-center rank selector.
In step 1 the preceding selector output is 1 or 11, which forces
the incoming carry to the terminal nine stock to be 0 or 1.
Since the center is truly even, both carries across the terminal
nine stock are equal. Its output is respectively 18 or 0.
The old high stock has port 11 both clocks; the exterior nine
has ports 01 both clocks. The four independent parameters are
therefore justified by actual repeated Walk certificates.

In fact a=10..13 selects high and a=15..18 selects low; a=14 adds
one further terminal nine before selecting low. The two Lean sources
give the explicit a=10 and same-width a=10/15 variants.

## 2. Why pure reflected-cap exchange cannot close the timer

For a fixed physical head Q_t(i) with zero extension on the left,
let c_t(i), d_t(i) be its forward/backward carries, g_t its growth.
At the physical exterior cut c_t(0)=0, d_t(0)=g_t. In flat steps,
reflection swaps carries and reverses the emitted pair word. In growth
steps the local emission is H_(i-1)+L_i; reflection swaps H and L
and shifts the reflected wall by one column. Hence for a reflected
head wall R_t(i)=Q_t(J_t-i), J increases by g_t.

If the true folded center cut is m_t, write k=J_t-m_t+1 for the
corresponding cut in the original head. At the reflected cut,
(c_R,d_R)=(d_t(k),c_t(k)). A true even center demands equality;
a true odd center digit z demands floor((2z+d_t(k))/10)=c_t(k).
On even-to-odd G, k increases by one and the new digit is
(Q_t(k)+c_t(k)) mod 10. On odd-to-even G, k stays fixed, and the
extra emitted pair can match the infinite reflected wall only if
(2z+d_t(k)) mod 10 = (Q_t(k-1)+d_t(k)) mod 10.
The F case leaves k unchanged.

Consequently an unmodified reflected cap starting in an exterior
zero run cannot cross k=0. To cross requires even-to-odd G at k=0,
where its true even center would require g_t=0, a contradiction.
Complement-reflection in an exterior 18 run has port
(1-g_t,1), with the identical contradiction. Merely reflecting or
complementing a known wall therefore cannot realize a second birth
after it reaches the center; a real defect must change its cap.

For the exact P53 calendar GFFF repeated, we tested the cut
equations using all twelve head phases and both starting parities.
All 24 pure reflected paths fail at k=0 at an even growth contact,
as proved above. The exact first cap correction changes the next
odd center from 0 to 1 while keeping the reflected paired prefix
unchanged. In the following three F steps its true center digits
are 2,5,0; at the last F the terminal carry begins changing the
paired cap itself. Thus a permanent reflection identity is invalid.

The corrected normalized cap (two nine padding columns, true center
and exact required left carry pair) was checked from each of the
three possible even G contact phases. Phase 0 stops after 122
clocks, phase 4 after 118, phase 8 after 114. In each case the
periodic exterior requires high port 0 but the physical cap returns
1, at common head phase 2. The independent nine stock gains
respectively 28,28,27 before mismatch. No original singleton 4
or selector 10/15 with the additional D repeats is reached at
phase 1 with even center. This is a restricted exact cut-match
negative result, not a general no-renewal theorem.

Reproducer: reflect_cap_match.py (basic singleton and unextended
selector test); an independent arithmetic check also tested the
extended gate by stripping the leading selector, then a positive
run of nines, then matching a whole number of D copies before
the final 4. Source data: MultiwallTimerData blob
00298c7ccb28fc8f200d6d7bc48d21e7c1891b78.

## 3. Necessary time for the second centered birth

If a true terminal stock of r folded pairs is all 0 (odd center 0
if present), or all 18 (odd center digit 9 if present), the next
physical row retains at least r-1 such terminal pairs, with one
extra retained pair on an odd-to-even growth step, whenever r>=1.
For the low stock, all high digits in it are 0 and all low digits
except possibly its first are 0. For the high stock the corresponding
digits are 9. This follows from forced carry 0 or 1 and the F/G
emission formulas, including the actual center. Thus a second
different terminal birth cannot be achieved by a fixed-clock
selector acting independently of arbitrarily long old terminal
stock. Before the stock disappears, the elapsed clocks minus the
number of odd-to-even growth steps must reach r (apply the bound
up to its first disappearance). A variable-time cap replacement
must account for this lower bound and preserve a spare shield
throughout.

## 4. Remaining closure requirement

The selector provides an exact branching choice of *input cap*, not
a choice that can be made during a deterministic orbit. The variable
multiwall recharge does not yet supply either input cap at its exit.
A successful composable renewal needs an actual path from one
selector endpoint, depleting the terminal stock while retaining
another shield, to the other selector entry or another growing
inductive family. No such path or all-time invariant is established.
