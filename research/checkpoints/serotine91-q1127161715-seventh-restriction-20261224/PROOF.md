# Q15 seventh-coefficient restriction

Status: complete Lean source; independent static source review passed. Original native compilation is pending. This is a conditional restriction, not a resolution of P196.

## Exact row

Let `q` be the supplied admissible width-`L` folded decimal row with prefix `[11,2,7,16,17,15]`, `L >= 7`. Define its actual successors `s = nextColumns q L`, `t = nextColumns s (L+1)`, `r = nextColumns t (L+1)`. The actual growth clock is G/NG/NG. No carry is substituted by a free bit.

The established prefix equations yield low carries of `q` through index 6 equal to `[0,1,0,0,1,1,1]`; its reflected carries at indices 1,2 are zero, while those at 3,4,5 are one. The next row begins `[2,4,9,14,15,14]`. Its low carries through 6 are `[0,0,0,0,1,1,1]`; its reflected carries at 1..5 are `[0,1,1,1,1]`.

The third row begins `[4,9,9,9,12]`, with `t 5 = 9 + back_s(6)`. Consequently `low_t(6)=1`. Its reflected carry at index 4 is one; the preceding nines propagate that carry to index 1. Hence `r 0 = 9`.

## Scalar restriction at index 6

Use actual coefficients `v=q 6`, `a=s 6`, `b=t 6`, `r6=r 6`. Write `eta=back_q(7)`, `delta=back_q(6)`, `c=low_q(7)`, `beta=back_s(7)`, `kappa=back_s(6)`, `d=low_s(7)`, `gamma=back_t(7)`, `rho=back_t(6)`, `e=low_t(7)`. Carry bounds give `eta,beta,gamma <= 1`; admissibility gives `v,a,b <= 18`.

The exact carry/column equations are:

```text
delta = (v+eta)/10       c = (v+1)/10
a + 10*c = v+6+delta
kappa = (a+beta)/10      d = (a+1)/10
b + 10*(d+kappa) = 2*a+1+beta
rho = (b+gamma)/10       e = (b+1)/10
r6 + 10*(e+rho) = 2*b+1+gamma
```

Assume the actual third successor is all-small, hence `r6 <= 9`. For `b <= 8`, both its outgoing carries vanish, so `b <= 4`. The case `b=9` remains. For `b>=10`, both outgoing carries equal one, forcing `b<=14`. Thus `b<=4` or `b=9` or `10<=b<=14`.

The first growth equation yields `5<=a<=15`. For `v<=8`, both q carries vanish, giving `a=v+6`. For `v=9`, `c=1` gives `a=5+delta`. For `v>=10`, both q carries equal one, giving `a+3=v`.

If `a<=8`, both s outgoing carries vanish, so `b=2*a+1+beta`; the b restriction leaves `a=5` or `a=6`. The case `a=9` remains. If `a>=10`, both s outgoing carries equal one, so `b+20=2*a+1+beta`; the b restriction leaves `a` in `{10,11,14,15}`. Together:

```text
s 6 in {5,6,9,10,11,14,15}
q 6 in {0,3,4,5,8,9,12,13,14,17,18}.
```

These deductions use scalar inequalities on actual carries. No orbit, inverse, or independent carry enumeration is used.

## Physical width restriction

At widths 7,8,9,10, reflection forces `q 5` to equal respectively `q 1,q 2,q 3,q 4`; this contradicts 15 versus 2,7,16,17. At width 11, `q 5` is central, so admissibility forces it to be even. At width 12, reflection gives `q 6=q 5=15`, which is excluded by the derived seventh-coefficient set. Therefore `L>=13`.

## Canonical fourth-palindrome endpoint

The exact three-step `iterPairs_representation` identifies `r` with the canonical folded row for the third iterate of the supplied number. The accepted palindrome criterion has an ordinary all-small case or an exceptional outer coefficient 11 case. Since `r 0=9`, the exceptional case is impossible. A fourth-iterate palindrome therefore supplies the all-small premise, with no extra growth, age, first-hit, or carry premise.

The imported audit checks both full public theorem types. Revision r1 retains both types byte-for-byte; it replaces a rewrite through the local alias `r` with a typed equality `hr0 : r 0 = 9`.
