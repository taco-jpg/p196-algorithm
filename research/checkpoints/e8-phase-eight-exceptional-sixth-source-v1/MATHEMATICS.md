# Conditional actual sixth-cell restriction in the exceptional 6/15 branch

Status: source only, uncompiled. The three public Lean endpoints concern one fixed positive k, one R, and the same ReturningRightCaps (304*k) R. No case is asserted to occur, and no executable merged input is assumed.

## Statement and coordinate convention

Let w=(R 0).length, N=8+w, and j=N-5. Assume w>=6 and that the actual Phase8 cap suffix is [q,z,a,b,c,10], with a in {6,15}, z in {1,10}, and b,c independently in {5,14}. The last10 is supplied by the separately accepted Phase8 theorem. The assumptions do not identify a with b and do not assume the full Phase9 suffix.

| Symbol | Exact actual coordinate |
|---|---|
| q, delta | Phase8 coefficient and low inlet at N-6 = j-1 |
| z, d | Phase8 coefficient and low inlet at N-5 = j |
| a,b,c | Phase8 coefficients at N-4,N-3,N-2 |
| y,g | Phase9 coefficient and low inlet at N-5 |
| X,theta | Phase11 coefficient and low inlet at N-4 |

Thus d=(q+delta)/10 is a true consecutive forward-scan equality. At w=6 the sixth coefficient is complete-row index8, the first cap cell. There is no width5 claim about a bulk coefficient.

## Result

The exact profile is a disjunction of:

* q=18, d=1, y=10, g=1, X=8, theta=1;
* z=1, q=9, delta=0, d=0, y=10, g=1, X=8, theta=1;
* z=1, q=9, delta=1, d=1, y=11, g=0, X=9, theta=0.

The profile deliberately leaves delta unrestricted in the q18 branch. The second public endpoint projects q in {9,18}. The third projects z=10 implies q=18, y=10, g=1. These are necessary restrictions, not scalar realizations of a physical return.

## Actual Phase8 and Phase9 suppliers

The pending FifthCell theorem gives the complete FifthProfile under the same R/k/return, with the actual low carries retained. Its FourthProfile component and a in {6,15} give Phase9 third-last11 with inlet0. Its actual predecessor equation, z in {1,10}, and b in {5,14} give Phase9 fourth-last7. The LateFiber component then forces the actual inlet before that7 to be1. The consecutive low scan therefore gives (y+g)/10=1.

Starting from actual Phase8 last10 and reverse inlet0, the high recurrence gives reverse carry1 before that last cell and finally H8,j=z/10. The actual even edge8 gives

y=(z+d)%10+(q+z/10)%10.

The same equation and z in {1,10}, d<=1 give y<=11. The already-defined reference-pair lemma is applied to b,c with their exact low/high recurrence equations. It gives Phase9 last pair[10,6], so the whole selected actual row9 tail is [y,7,11,10,6].

## The two actual edges9 and10

Odd edge9 and its actual high inlet0 give row10 tail [U,16,3,1,13], where

U=(y+g)%10+y%10.

Let h be the actual inlet before U, and J=(U+h)/10. Even edge10 uses high inlet1. Its reverse recurrence through [13,1,3,16] gives the exact reverse carry1 at the second selected column. Hence row11 tail is [X,10,4,5], with

X=(16+J)%10+(U+1)%10.

The range y<=11 and actual bits g,h, together with (y+g)/10=1, imply X in {6,7,8,9,10}. Neither h nor any later inlet is set arbitrarily.

## Actual edges11 through18

Write l for the actual inlet immediately after X. Odd edge11 uses high inlet0. The resulting row12 suffix is [U12,l,9,10], where

l=(X+theta)/10,
U12=(X+theta)%10+(X+1)%10.

Let r be the actual inlet before U12. Even edge12 uses high inlet1 and yields a row13 suffix [C,10+l,0], where

C=l+(U12+r)/10+U12%10.

Let s be the actual inlet before C and E=(C+s)/10. Odd edge13 uses high inlet0 and yields the actual row14 last pair [2*l+E,1]. Even edge14 uses high inlet0; the low inlet of the last cell is0 because its preceding sum is at most4. The actual row15 last cell is therefore

T=1+2*l+E.

The source calls the pending FifthCell cropped_last_profile lemma with the exact actual row15-18 values. Its premises are supplied separately: crop15 is1; source last N-1 maps to row16 penultimate N-2, while raw terminal N maps to row16 last N-1. The raw last is10+exit15. Actual terminal16 is 2=exit16+(last16+1)%10. Actual odd17 forces exit17=0, and terminal18 is 1=exit18+last18%10. This yields T in {2,4,6}. No frame19 or frame20 equation is needed; row19 occurs only as the target of terminal edge18.

The small scalar lemma checks five values of X and the actual binary theta. Together with the exact l,U12,C,E,T equations it forces (X,theta)=(8,1) or(9,0). In fact the scalar projection also entails l=0,T=2, but that stronger pair is not an additional public conclusion of this version.

## Backward projection to the sixth coefficient

The exact edges9/10 equations now give (y,g,X,theta)=(10,1,8,1) or(11,0,9,0). Substituting these into the exact even8 equation, with q<=18 and delta<=1 and d=(q+delta)/10, leaves precisely the three profile alternatives stated above. The complete bounded scalar corroboration file records all satisfying algebraic tuples for these projections and never labels them as physical returns.

## Dependencies, proof status, and remaining gap

The source imports pending FifthCell. That source imports pending ThirdFamily and SuffixBridge. The accepted Phase8 original source/object is reused as a separately accepted provider; it is not replayed. The full102 original622 records are copied without projection, plus the separate accepted Phase8 record and three pending provider records:106 logical external projects,103 logically accepted, no combined executable map/receipt. The future source order is ThirdFamily, SuffixBridge, FifthCell, ExceptionalSixth.

The present result does not treat z in {2,3,11,12}, does not eliminate the full a6/15 branch, and does not address a in {7,9,16,18}. It supplies no occurrence, equal-pair premise, or full Phase9 suffix. The already accepted width<=6 exclusion is not reproved. No compiler, checker, workflow, original archive/log/object body, or ref action occurred.
