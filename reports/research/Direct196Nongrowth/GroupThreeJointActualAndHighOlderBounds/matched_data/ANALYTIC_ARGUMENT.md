# Matched high exits: adjacent-column argument

Status: PRELIMINARY MATHEMATICAL ARGUMENT. The companion Lean file currently contains the exact full27 statement; its proof is unfinished. Neither this stronger statement nor the computational table is a Lean-verified theorem. The weaker full14 source d61638c7 is independently source-reviewed103+11 and awaits native compilation.

## Exact context

Use the SAME rows M -> K -> J -> C -> B -> F, with M growing and the next four maps nongrowing. M has width N; the following rows have width N+1; require 9<N. The fixed incoming low bits at column8 are K/J/C/B=(0,1,0,1); the reflected bits at8 are K=1,J=0. The retained matched high exit gives
M7=3+9*backM7 and F7=14+2*backC8+backB8.
All maps at8 and9 refer to these same rows. All coefficients are at most18, and all carries are binary. No independently selected predecessor row is used.

Write e=backM7. The carry recurrence gives lowM8=e. The growing column8 equation reduces to
K8+e=outputM8+3+backM8,
hence K8+e<=13. Since backK8=1, K8>=9. The next nongrowing map with lowK8=0 gives J8=9 or J8<=7. Since lowJ8=1 and backJ8=0, its output gives 1<=C8<=16.

The old full14 result is directly reusable for F7=16 -> F8>=1.

## Two local lower-bound facts

If K8=10, the growing relation and the two M carry recurrences force M8=7 or16. Substituting either value into the next growing relation gives K9>=6.

If K8=11, the same equations force M8=8 or17, and then K9>=7.

These are exact interval arguments. They need the M->K map at9, which the earlier one-column abstraction did not retain.

## F7=14

The exit relation forces backC8=backB8=0. Suppose F8<=7. The coarse bounds give C8=1, B8=2 or3, J8=0, K8=10, backJ9=backK9=0. Thus lowK9=1 and lowJ9=lowC9=0.

The preceding local fact gives K9>=6. Because backK9=backJ9=0, the K->J relation forces K9=J9=9, with backK10=backJ10=0. Therefore C9=18, backC9=1, B8=3, and B9>=16. Consequently backB9=1 and F8=8, contradicting F8<=7. Hence F8>=8.

The already preserved forward theorem excludes the pair(14,8). Once the unchanged actual caller supplies both results, the actual necessary bound strengthens to F8>=9.

## F7=15

Here backC8=0 and backB8=1. It suffices to consider F8<=5 with F8 distinct from0 and4. The local equations force K8=11, J8=2, and C8=5 or6. The preceding local fact gives K9>=7; backK9=0.

If C8=5, then backJ9=0. The K/J equations force K9=J9=9, then C9=18, backC9=1, B8=11, B9>=16, backB9=1 and F8=4.

If C8=6, the small F8 bound forces B8=12, backC9=backB9=0, F8=5, and backJ9=1. Either J9>=15, forcing C9>=10 and contradicting backC9=0, or J9=9. In the latter case backJ10=1 gives C9=9; backC9=0 then gives backC10=0 and B9=18, contradicting backB9=0.

Thus F8=0 or F8=4 or F8>=6.

## F7=17

Here backC8=backB8=1. If F8=0, retain that branch. Otherwise the local equations and C8<=16 force C8=15 or16, J8=7, K8=13 and backK9=1.

K8+backM7<=13 forces backM7=0 and M7=3. The M column8 equation then forces M8=9, backM8=backM9=1 and lowM9=0. Its column9 equation becomes K9+10*lowM10=M9, hence K9<=9. Since backK9=1, K9=9. This also forces M9=9, backK10=1 and lowK9=lowK10=1.

Therefore J9=0 and backJ9=0, giving C8=15. At9, lowJ9=0 implies C9<=1 and backC9=0, so B8=10. Then lowC9=1 gives B9<=4 and backB9=0. Finally F8=1.

The positive branch therefore retains the exact ports
M7/8/9=3/9/9, K8/9=13/9, J8/9=7/0, C8=15,C9<=1,B8=10,B9<=4.

## Saved computation and remaining proof work

The new adjacent calculation covers23104 assignments and retains7968 complete local records. Its F8 ranges are:
F7=14:8..18.
F7=15:0,4,6..18.
F7=16:1..18.
F7=17:0,1.

The complete table is saved, not just representatives. All prior forward producers/censuses remain unexecuted. The records are necessary local states, not finite symmetric words or actual196 occurrences.

The exact Lean full27 statement is saved separately. Finish its analytic proof from the listed balances and carry recurrences, independently review the complete type and all27 audit arguments, then attach it to the SAME original24 witnesses. Do not promote the table or this argument to a compiled result.
