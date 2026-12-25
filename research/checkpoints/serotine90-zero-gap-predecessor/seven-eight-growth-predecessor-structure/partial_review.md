# Independent algebra and substantive-partial review: preceding-growth inner suffix

Status: PASS for the proposed necessary classification and the scalar/support portion of c5e46832f9c19c924324a35898409a2cabaf1639. Physical Lean assembly remains pending. This is source-level review, not native acceptance.

Scope: one admissible odd-width predecessor p, L=2*k+1, k>=4, s=k-4, actual terminal carry1, and actual successor window [7+9*t,5,9,13,2+9*c]. The generic endpoint uses bounded selector bits t,c; its planned supplied-q adapter will identify them with actual target carries. No new census or standalone proof is performed.

## Exact shared local system

Write x_i=p(s+i), a_i=carry p(s+i) for i=0,...,9, and z=extended p L(s+9). Symmetry gives p(s+i)=p(s+8-i), because L=2*s+9. Every a_i<=1 (including a9 when s=0), every x_i<=18, z<=9, and x4 is even. For i=0,...,4:

  a_(i+1)=floor((x_i+a_i)/10),
  a_(9-i)=floor((x_i+a_(8-i))/10).

For i=4 these are the same actual centre recurrence, not two independent ports. The emission equations are:

  (x0+a0)%10+z=7+9*t;
  (x1+a1)%10+(x0+a8)%10=5;
  (x2+a2)%10+(x1+a7)%10=9;
  (x3+a3)%10+(x2+a6)%10=13;
  (x4+a4)%10+(x3+a5)%10=2+9*c.

The first equation deliberately retains extended at s+9; for s=0, s+9=L and z=carry p L=1. For s>0, the same expression is an actual output digit at L-s.

## Case c=0

Centre parity and the last emission give (x3+a5)%10+a4 in {0,2}. The preceding13 emission and the actual low quotient force x3=9,a3=0,a4=0,a5=1 and (x2+a6)%10=4. The high quotient forces a6=1. The9 equation then forces x2=3,a7=0 and the5 equation forces x1=15,a1=0,a2=1,a8=1. The remaining actual quotients force x0=9,a0=0,a9=1. The first emission is9+z=7+9*t; z>=0 and t<=1 force t=1,z=7. The actual centre equation gives x4=12.

Thus x0..x4=[9,15,3,9,12], a0..a9=[0,0,1,0,0,1,1,0,1,1], z=7. These are exactly the proposed t1/c0 data.

## Case c=1: centre parameter

The two quotients of x3 can differ only if x3=9. The13 and11 emission bounds exclude the two differing-port cases, so a6=a4. Set r=x4-9*a5, equivalently r=x4%10+a5 using the actual centre quotient and evenness. The actual centre quotient and even x4 give 2<=r<=9, r%2=a5, and x4=r+9*a5. The centre emission becomes x3+r=11+9*a4.

## Ordinary branch 2<=r<=7

Write b=a1,d=a2,e=a3,f=a4,g=a5. Successively using the13,9,5 equations and the corresponding actual low/high quotients forces:

  a6=f, a7=e, a8=d, a9=b;
  x3=11-r+9*f;
  x2=r+2+9*e;
  x1=7-r+9*d;
  x0=r-2+9*b;
  x4=r+9*g, r%2=g.

The13 equation is x2+e=r+2+10*a7. The mismatch e=0,a7=1 contradicts the low quotient. The mismatch e=1,a7=0 gives the unique exceptional possibility r8,x2=9,d1,e1,f0,a7=0; otherwise r<=7 and e=a7. The same bounded quotient argument applied to x1+d=7-r+10*a8 and x0+b=r-2+10*a9 gives a8=d and a9=b.

The first emission gives r+a0+z=9+9*t+b. Its left side<=17 excludes t=1, hence t=0 and r+a0+z=9+b. This is precisely the proposed ordinary family. Actual quotient equations can further restrict endpoint bit choices when a coefficient is9; the necessary predicate does not claim every independently chosen bit tuple occurs.

## Exceptional r=8

Here centre parity gives a5=0,x4=8. The exceptional middle branch gives a4=0,x3=3,a3=1,x2=9,a2=1,a7=0. The9 equation forces x1=9,a1=1,a8=0. The5 equation and its low quotient force x0=15,a9=1. The first emission is5+a0+z=7+9*t, whose left side<=15 forces t=0 and a0+z=2.

Thus x0..x4=[15,9,9,3,8], a1..a9=[1,1,1,0,0,0,0,0,1], exactly the proposed exceptional family.

## Boundary and positive-model checks

At k=4,s=0, a0=0,z=1,a9=1. The t1/c0 family requires z=7; the ordinary family gives b=a9=1 and hence r+1=10, contrary to r<=7; the exceptional family requires a0+z=2. All are impossible. No s>0 assumption or improper evaluation of p outside the width is needed.

The supplied positive source ae322ac6facf0d4157caf788e949417123605d7c has k14,s10 and r6. A direct computation of this supplied row only gives coefficient window[4,1,8,5,6], cuts a0..a9 all0, and z=3. It satisfies the ordinary family, r%2=a5=0, and outer tie6+0+3=9. No search or graph expansion was used.

## Review of exact partial c5e468

All four public support definitions match the proposed actual-carry families, with natural subtraction protected by2<=r<=7. The scalar helpers were read completely. The rigid16 chain correctly separates C3 from C12 and excludes the latter using the13 emission. The eleven chain normalizes the centre as Z%10+g, derives equal middle ports, and passes the genuine low/high quotients into middle_or_exception and the two coefficient normalizers. The balances for13,9,5 preserve the ten-times carry terms with correct signs. The exceptional helper statements preserve a0 rather than guessing its value. All binary case splits use ordinary omega in narrow scalar contexts; no table/native_decide/sorry/custom axiom is introduced.

Exact Foundation blob8a865176625283648a8a20dd2411ed77670eb0a2 supplies Admissible, carry_bounded, extended, folded_carry_transition, folded_emission_overflow, and the middle-even conjunct. L-(s+i)=s+(9-i), while predecessor symmetry uses L-1-(s+i)=s+(8-i); the one-column difference is essential. The accepted00 exclusion may be reused for that branch without re-proving it.

No mathematical correction to the proposed necessary families or the substantive scalar partial was found. Full physical assembly and the actual supplied-q adapter still require source/API review. No sufficiency, global precursor existence, actual196 reachability, native acceptance, or census-completeness claim is made.

Activities: immutable source reads; one supplied-model carry calculation; no new enumeration, proof execution, ref mutation, or payload acquisition.
