# Q1127161717ZeroZeroObstruction — source argument

Status: mathematical argument under independent review; no Lean acceptance yet.
Scope announced in issue481/8045185534 and genuine Serotine7962. Fresh exact
code/issue searches and current481/505 windows found no exact competing scope.

Let q be the SAME admissible paired row of width L >= 8 with prefix
[11,2,7,16,17,17,0,0]. Assume its actual terminal carry is one. Put
M=L+1, s=nextColumns(q,L), t=nextColumns(s,M), w=nextColumns(t,M), and
assume the actual terminal carries of s and t are zero. Then w(0)=9 and
w(6)=15. For a supplied canonical numeric row with column sums q, this
excludes a palindrome at its fourth successor.

Write low_x(i)=carry(x,i) and back_x(i)=carry(x,width(x)-i).
All these carries are binary by the existing admissibility theorem. The
following are exact equations of the SAME rows, without replacement witnesses.

For q the low carries at indices0..8 are
[0,1,0,0,1,1,1,0,0]. The backwards recurrence
back_q(i)=(q(i)+back_q(i+1))/10 yields back_q(7)=back_q(6)=0,
back_q(5)=back_q(4)=back_q(3)=1 and back_q(2)=back_q(1)=0.
The actual overflow identities then give
s[0..7]=[2,4,9,14,15,16,8,0].

For s, low_s[0..8]=[0,0,0,0,1,1,1,0,0]. Its backwards recurrence gives
back_s(7)=back_s(6)=0, back_s(5)=back_s(4)=back_s(3)=back_s(2)=1,
and back_s(1)=0. Exact nongrowth emission gives
t[0..6]=[4,9,9,9,12,13,17], and t(7)=back_s(8)<=1.

Thus low_t[0..7]=[0,0,0,0,0,1,1,1]. Since t(7)<=1 and back_t(8)<=1,
back_t(7)=0. Also back_t(6)=1. Since t(4)=12, back_t(4)=1, and the
three earlier nines propagate this to back_t(3)=back_t(2)=back_t(1)=1.
The exact final nongrowth equations now read
w(0)=2*4+0+1=9 and
w(6)+10*(1+1)=2*17+1+0=35, hence w(6)=15.

Use the accepted iterPairs_representation theorem for the SAME supplied
canonical integer. The accepted step_palindrome_iff criterion has two
alternatives. The all-small alternative fails at index6 because15>9. The
exceptional alternative requires outer coefficient11, contradicted by w(0)=9.
No terminal carry of w, first-hit premise, actual196 age, or independent row
is added.

## Attachment under separate ownership

Support129 owns the actual-current bridge. Under the existing exact current
prefix[1,7,15,11,6,14], clock000100 and palindrome(t+7) premises, the reviewed
FutureEighth source for Q5=17 gives R6=R7=9 and back_R(7)=back_R(8)=1.
Accepted SixthCoupling supplies low_R(6)=1; consequently low_R(7)=1.
The SAME nongrowth emission then gives Q6=Q7=0. Combining that bridge with
the generic obstruction should eliminate Q5=17. This attachment is not yet
established: its full Lean source and original parent acceptances are required.

No new inverse census, orbit evaluation, or native process was used to obtain
this argument. Existing accepted results are reused without rerunning them.
