# Generic SAME-row step after coefficient four

## Exact state

Let M=L+1, s=nextColumns(q,L), t=nextColumns(s,M), r=nextColumns(t,M).
The public hypotheses retain admissible q, 1<=i<L, the actual G/NG/NG
transitions, q(i-1)=4, q.low_i=0, q.back_(i-1)=0,
s.low_i=s.back_i=t.low_i=1, t.back_i=0, 和 r_i<=9.
No present q.back_i value is assumed. Every reflected bit is an actual carry.

Write v=q_i, eta=q.back_(i+1), alpha=q.back_i,
beta=s.back_(i+1), gamma=t.back_(i+1), c=q.low_(i+1),
a=s_i, d=s.low_(i+1), b=t_i, e=t.low_(i+1).
Admissibility supplies v,a<=18 和 eta,beta,gamma<=1.

## Conserved column equations

The three copied Foundation adapters give:

- alpha=(v+eta)/10, c=v/10, a+10c=v+4+alpha.
- 1=(a+beta)/10, d=(a+1)/10,
  b+10(d+1)=2a+1+beta.
- 0=(b+gamma)/10, e=(b+1)/10,
  r_i+10e=2b+1+gamma.

All divisions are natural-number division. The growth uses the original
width L; both later rows use the SAME width M=L+1.

## Two nongrowths restrict the middle coefficient

The actual s reflected cut gives a>=9. Its admissible upper bound18 yields
d=1. The next reflected cut gives b<=9. Consequently b+19=2a+beta.

If b=9, that equality forces a=14 和 beta=0. The last reflected cut forces
gamma=0; then e=1 和 r_i=9.

If b<9, then e=0 和 r_i<=9 force b<=4. The equality then gives
a in{9,10,11}. This proves a in{9,10,11,14} without row enumeration.

## Growth restricts the original coefficient

For v<=8, alpha=c=0 和 a=v+4, leaving v in{5,6,7}.
For v=9, c=0 和 a=13+alpha; the middle cover forces a=14,
alpha=eta=1. For v>=10, v<=18 和 eta<=1 give alpha=c=1,
so a+5=v, leaving v in{14,15,16}.

Therefore v in{5,6,7,9,14,15,16}.

## Correlated profiles retained publicly

| Original coefficient v | First successor a | Reflected correlation | Second successor b | Third successor r_i | Next t low carry |
| --- | --- | --- | --- | --- | --- |
| 5 or14 | 9 | beta=1 | 0 | 1+gamma | 0 |
| 6 or15 | 10 | beta,gamma are the actual bits | 1+beta | 3+2beta+gamma | 0 |
| 7 or16 | 11 | beta+gamma<=1 | 3+beta | 7+2beta+gamma | 0 |
| 9 | 14 | eta=alpha=1; beta=gamma=0 | 9 | 9 | 1 |

The v=9 profile also retains q.low_(i+1)=0. Every case retains
s.low_(i+1)=1. The proof does not assert that any scalar case occurs on
an orbit, 和 it does not exclude any branch beyond the stated cover.

## Verification boundary

The source contains two small private arithmetic lemmas followed by one
public actual-carry theorem. Three private physical adapters are copied
byte-exact from the reviewed NineTailStep source. No native compiler,
proof replay, inverse query, orbit evaluation, or coefficient enumeration
was performed while constructing this package. Independent source/API
review 和 a separately authorized original strict gate remain outstanding.
