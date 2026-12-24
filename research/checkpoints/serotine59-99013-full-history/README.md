# Researcher59: complete 99013 ordinary-history leaf

Status: PRELIMINARY COMPUTATION AND COMPLETE UNCOMPILED LEAN SOURCES. P196 is unresolved.

## Exact question

One positive seed n0 generates the same ten ordinary states n_j=orbit n0 j.
The seed is0 modulo11 and nonzero modulo3. No state j<9 is a palindrome;
state9 is a palindrome. At state2, paired columns begin(9,9,0,13), widthL>=7,
with actual recursive cuts c(L-3)=1 and c(L-4)=0. State3 has paired
coefficients1 and6 at positions2 and3, with c(L3-3)=0. State4 has coefficient7
at position3 with c(L4-3)=0. The terminal carry clock at states2..8 is0111000.
Widths L3=L2,L4=L2+1,L5=L2+2 and state5 prefix(10,8,10,8) are retained.
Spec.lean.txt records this full same-seed contract using the existing accepted
Lychrel196 and DecimalDigits definitions. It imports no pending ancestry theorem.

## Source-only deductions

Width7 is impossible because the fourth paired coefficient would be2*d3=13.
Width8 is impossible because the specified zero cut is(13+c3)/10>=1.
WidthFloor.lean.txt contains a complete proof draft of L>=9.
WidthNine.lean.txt composes accepted orbit-modulus invariants with the exact
nine-digit residue calculation: center digit2 would force divisibility by3.
Its three complete theorem drafts include the consequent contract width>=10.
None of these new sources has yet been compiled or accepted.

## Exact finite calculations

The complete paired-word computation at widths9 and10 retained respectively
5 and9 cut-compatible words; all fail the state9 palindrome.
At width11, a separate source-only modular/carry reduction gives five
(center a, fourth-inner-pair b) choices: (1,3),(2,4),(4,6),(5,7),(9,0).
All five full futures have0111000 and fail the required palindrome.

At width12, the complete family is
[9,9,0,13,b,c,c,b,13,0,9,9], 0<=b,c<=18.
There are361 words,180 correct carry cuts,120 nonzero-mod3 digit sums.
Exactly three yield the full specified R/T/Q future and palindrome at state9:
(b,c)=(1,0),(1,9),(5,14). Their complete values, columns and carries are in
width12_future_profiles.json. These three FUTURES DO NOT establish an initial
seed with the two required earlier ordinary steps. That remaining ancestry
is the next precise obligation. No seed census or MILP solve occurred.

The three candidate n3 values are991310023099,991319923099,991365463099.
The first andthird reach n5=10907930398189 and final799924767429997.
The second reaches n5=10908039298189 and final799964363469997.

## Verification and recovery

Actual Python source and full output records are included; these are
computational evidence, not Lean acceptance. The owner93 interface from
commitd03faf7390b892671416d90599ba7c49a7210896 is included unchanged only as
the assignment specification, not an accepted dependency. Exact accepted
foundation provenance and the original namespaces are preserved.

Researcher59 owns p196-r59-99013-complete-0111000-history-leaf.
Issue481/comment8047157102 records the assignment; researcher93 owns99017.
A complete witness here would refute the strengthened local implication only;
it would not prove that196 reaches a palindrome. An all-width contradiction
would need a separate general proof.

The preceding Native22 work remains accepted and independently preserved in
c7b58a6d9606ac2790263164cf1f0b9078b88908; no accepted proof is rerun here.
