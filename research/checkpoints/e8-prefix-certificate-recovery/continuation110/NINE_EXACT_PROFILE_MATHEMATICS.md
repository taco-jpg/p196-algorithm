# Exact phase-six classification in the supplied nine predecessor branch

Status: SOURCE_ONLY_UNCOMPILED. New module P196.NeutralNineCap.EightBulkNineIntervalExactProfile. The frozen bb5 → d1 → 5f42 cohort remains unchanged.

## Physical statement

Use the same k, R, hk, h, where hk : 0 < k and h : EightBulkMass.ReturningRightCaps (304*k) R. Put J=8+r. Retain n>=3, r+n<(R 0).length, the actual phase-eight run A8(J+i)=18 for i<n, and the explicitly observed branch A7(J+1)=9.

The pending Interval theorem 5f42 supplies the entire phase-seven run A7(J+1+i)=9, i<n, with its actual outside scans L7(J+1)=0 and H7(J+n+1)=0. It also supplies the actual phase-six balances from the pending NineScan provider:
A6(J+i)+9*H6(J+i+2)=A6(J+i+2)+9*L6(J+i+1), for i+1<n.

The new result gives one d<=9 such that for every i<=n:

- H6(J+i)=L6(J+i+1).
- A6(J+i)=(if i%2=0 then d else 9-d)+9*L6(J+i+1).
- If A6(J+i)=9, then L6(J+i)=L6(J+i+1) and H6(J+i+1)=L6(J+i+1).

Every carry in these conclusions is a scan of the same complete phase-six row. No carry is existentially chosen. The existential d is the normalized first coefficient, A6(J)-9*L6(J+1).

A second physical endpoint proves A6(J+i) != A6(J+i+1) for every i<n. This is a conditional restriction on the surviving branch, not its exclusion.

## Local proof

For three consecutive source coefficients a,b,c, set
p=(a+l)/10, r=(b+p)/10, s=(c+h)/10, q=(b+s)/10.
The actual even edge gives
(b+p)%10+(a+q)%10=9,
(c+r)%10+(b+s)%10=9.
Retain a,b,c<=18, l,h<=1, and the already supplied balance a+9*s=c+9*p.

The new scalar lemma proves q=r, (a+q)/10=p, and (c+r)/10=s.
Its Lean proof separates b=9 from b!=9 and splits only binary p,s,q. This is a finite symbolic proof structure, not a generated numerical census.

An independent bounded algebraic second view supplied by Spatial checks the same implication. If A=(a+q)/10 and C=(c+r)/10, quotient expansion gives
a+b+p+q=9+10*r+10*A,
b+c+r+s=9+10*q+10*C.
Combining these with the balance gives
10*(p-s)=11*(r-q)+10*(A-C)
as an integer identity. Since q,r are bits, reduction modulo10 forces q=r. Hence A-p=C-s. The only nonzero possible differences are +1 and -1. The +1 case forces a=c=9, p=s=0, q=r=1 and then b=19, contradicting b<=18. The -1 case forces a=c=9, p=s=1, q=r=0 and then b+10=9. Thus both differences vanish.

Each actual adjacent pair of target nines therefore synchronizes the exiting scans at all three predecessor coefficients. Overlap covers the entire source interval, including both endpoints. For n=2 a single triple suffices; the public phase-eight caller retains the established n>=3 condition.

Let C_i=L6(J+i+1)=H6(J+i) and F_i=A6(J+i)-9*C_i. The source quotient and binary inlet imply 9*C_i<=A6(J+i) and F_i<=9. Expanding each actual target-nine equation now gives F_i+F_(i+1)=9. Ordinary induction yields F_i=d for even i and 9-d for odd i.

For A6(J+i)=9, its forward quotient is the incoming forward bit and its reverse quotient is the incoming reverse bit. Synchrony therefore gives the stated transparency constraints.

If neighboring coefficients were equal, their sum equation would force both to equal9 and the two common carry bits to sum to1. Transparency and the next-cell synchrony force those same bits equal, a contradiction. This establishes the no-equal-neighbors corollary.

## Remaining local freedom

For 1<=d<=8, choose binary u,v,l,h and set a=d+9*u, b=9-d+9*v. The source coefficients lie in1..8 or10..17, so both scans reset independently of their incoming bits:
(a+l)/10=u, (b+h)/10=v, (b+u)/10=v, (a+v)/10=u.
Their even target coefficient is exactly9. The public complementary_lift_pair theorem formalizes all these identities.

Consequently the two-edge equations do not force constant source coefficients, spatial period two of the unnormalized coefficients, a fixed carry, or a uniform low/high level. Arbitrary bit lifts remain locally compatible when the normalized parameter is interior. The boundary normalized values0 and9 retain the extra transparent-nine correlations; they are not treated as arbitrary bit lifts.

## Concrete local counterexample

Let Q=[0,4,5,13,14,0], forward inlet0, reverse inlet1. Let Z=[1,4,9,9,9,5], with both target inlets0.

| complete source index | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Q coefficient | 0 | 4 | 5 | 13 | 14 | 0 | outside |
| actual lowAt Q 0 | 0 | 0 | 0 | 0 | 1 | 1 | 0 |
| actual highAt Q 1 | 0 | 0 | 0 | 1 | 1 | 0 | 1 |

All five interior even recurrence equations hold. Z has nines at indices2,3,4 and actual outside scans lowAt Z 0 2=0 and highAt Z 0 5=0. The source interval at indices1..4 is [4,5,13,14], whose normalized coefficients are [4,5,4,5]. Both unnormalized stride-two equalities fail.

The Lean example uses only closed finite-list computations and decide. It does not assert that Q has the fixed eight-cell bulk, that any E8 frame Accept holds, or that Q occurs in a returning history. It refutes strengthening the displayed local scan system alone to coefficient periodicity.

## Actual API attachment and limits

The new actual adapter uses the accepted LocalColumns definitions and interior recurrence, together with the same accepted PrefixReturn edge/width and Rotation word-port APIs already exposed by bb5 macros. The phase-six crop is exactly0. The source cells are J..J+n; all are in range because r+n<(R0).length. Target cells are J+1..J+n. The actual low exit at a source cell is L(j+1), while the actual reverse exit including that cell is H(j); these are not identified by naming convention.

The current dependency closure is100 exact original622 accepted project records plus three separately pending providers bb5,d1,5f42. This is103 dependencies and104 logical modules including the new target, not an admitted executable context. Compatible input, object and native-result fields remain null.

The new source has four public endpoints and five private helpers. Imports and numeric options follow the existing original622 lane: maxHeartbeats4000000, maxRecDepth1000, Elab.async false, autoImplicit false. No compiler, proof replay, numerical census, original acquisition, ref update or native acceptance occurred.

## Next physical obligation

The exact classification eliminates adjacent equality in the phase-six interval but does not eliminate the nine branch. A further obstruction must use a condition absent from the two-edge system: another actual temporal edge, a genuine fixed-bulk/cap boundary reached by the same interval, or a same-history supplier restricting the common carry lifts or d. A local bit assignment is not a returning realization. The occurrence of the original phase-eight eighteen interval remains an explicit open supplier question.
