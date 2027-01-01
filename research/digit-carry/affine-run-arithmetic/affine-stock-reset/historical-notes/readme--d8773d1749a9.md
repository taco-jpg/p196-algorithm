# Exact affine stock reset audit — 2026-12-31

**Status: P196 OPEN. No decimal Lychrel witness or new Lean kernel acceptance is claimed.**

This checkpoint targets a physical return, not an automaton lower bound. Source
identities reviewed: MultiwallRecharge blob
46e7fa07eba49cd88a456e5e7a2d902f28186f17, MultiwallRechargeEndpoints blob
75932ab0c391ae32e8d3db6969a8e54d49e7dc61, and the monotone-run-cover checkpoint
fafdab2b1c76c9d512ce8b4149c752854c6807f8. The original mathematical definitions
are in lean/P196/Foundations/LychrelDigitSums.lean. In particular a proof of
a conditional macro certificate is not a proof of existence.

## Exact arithmetic

For a symmetric full coefficient word q of length L, scan from the units end
with c_0=0, d_i=(q_i+c_i)%10, c_(i+1)=(q_i+c_i)//10. Append c_L if it is
one. The next word is d_i+d_(L+g-1-i), where g=c_L. This uses the true center
and actual output width. The run-compressed computation uses the first digit
of each run, followed by a single fixed carry for the rest: q<9 forces carry
zero, q>9 forces carry one, and q=9 preserves incoming carry. Align the
actual output digit runs with their reversal by exact run-length intersections.

Use affine run lengths a+b*u+c*v (and, more generally, any number of
independent nonnegative integer parameters). All run lengths are strictly
positive on the full orthant. Split/merge decisions require the difference of
the compared lengths to have positive constant and nonnegative slopes, or
its negative to have that property, or the difference to be identically zero.
This conservative rule proves the selected branch uniformly; an ambiguous
comparison is NOT a mathematical obstruction. A nonpalindrome is certified
by a mirrored run-value mismatch or a uniformly nonzero mirrored run-length
difference. The output always has genuine physical width.

Independent local arithmetic reproduced the literal entry-to-exit identity
in 139 clocks for all u,v>=0 (including the boundary u=v=0), with exact
nonpalindromicity of every produced digit word:
  P0 9^(u+9) W0 18 Wr 9^(v+9) Wc 0, even
  -> A139 18^(u+30) M139 0^(v+32) S139, center 2.
Here Wr=reverse W0 and Wc=18-W0, with the exact literal arrays in the
identified endpoint blob. Full widths are 452+2u+2v and 487+2u+2v.
This reproduces an existing construction; it is not a novel Lean acceptance.

## Paper proof: positional erosion of extreme stocks

Let [a,b) be a coefficient interval constantly v in {0,18}, with b<=L.
Symmetry supplies [L-b,L-a) with the same value. For each a<i<b, both
q_(i-1)=v and q_i=v. The actual incoming carry at i is therefore 0
when v=0 and 1 when v=18, so d_i=v/2. The same holds in the
interior of the mirror interval. Let g in {0,1} be the actual final carry.
For a+1<=i<b-1+g both i and L+g-1-i are interior positions of these
two intervals. Therefore q'_i=v. This proof does not use a projected center,
a guessed carry calendar, or a virtual boundary.

Inducting on actual clocks yields the surviving positional core
[a+T,b-T+G), where G is the number of actual width gains. Empty cores
assert nothing. In particular a fixed bounded T cannot remove an independently
unbounded extreme stock.

## Exact reset restrictions

At the 139-clock exit the two left-half stock intervals are
I18=[58,88+u) and I0=[171+u,203+u+v). Consider a physical return in T
clocks, G growth clocks, to the generalized f4 target

  P0 9^m W0 18^a Wr 9^n Wc 0^b, even,

with all four exponents positive. Here a,b are exponents, not the endpoints
in the preceding generic theorem. The fixed collars have only isolated
18 and 0 coefficients; the only non-singleton extreme runs in the target
left half can be the designated stocks. The surviving cores of I18/I0
lie strictly in the target left half (their upper endpoints are strictly below
the new halfwidth). When both surviving lengths are at least two, they must
fit into [104+m,104+m+a) and [206+m+n+a,206+m+n+a+b),
respectively. Exact width balance gives

  G odd,
  m+n+a+b = u+v+(75+G)/2.

Core containment gives

  m <= T-46,
  m+a >= u-T+G-16,
  m+n+a <= u+T-35,
  n <= 2T-G-19,
  a >= u+30-2T+G,
  b >= v+(145+G)/2-T.

For the specific thick input relation a=2b-1 these imply

  179+G+m+n-3T <= u-2v
  u-2v <= 6T-2G-2(m+n)-16.

Thus bounded-time role-swapping into this thick family, while both cores
survive, is possible only within a bounded corridor about u=2v. This does
not rule out variable-time returns, nor prove any such return. In particular,
a fixed-time return to the thin a=b=1 family cannot hold for all independent
u,v, since the extreme core lengths then exceed the target run lengths.

## Exploration results and limits

- Concrete run-cover exploration: PRNG seed 230167; 50,000 structured trials,
  7,184,731 visited word states, no same-signature nonnegative growing cover
  found. This is not an exhaustive result.
- Affine asymptotic exploration: PRNG seed 1962026; 30,000 trials,
  1,282,715 visited symbolic word states, no repeated symbol/slope signature.
  Asymptotic comparisons are discovery-only, not proof of a finite seed.
- Independent exact arithmetic controls: 10,000 ordinary integer steps
  checked against n+reverse10(n), and 5,000 randomized one-clock erosion
  controls. These tests are not substitutes for the paper proof.
- From the literal 139-clock exit, exact independent affine continuations
  accepted 57, 90, 181, and 505 further clocks with respective equal base
  reserves 1, 16, 64, and 256. Each stopped at a nonuniform singleton
  boundary, not a palindrome or impossibility theorem. Reserve 1024 reached
  870 exact clocks and then the chosen 2500-run rank cap. No repeatable
  macro was found.
- The Lean toolchain was unavailable in this execution environment. No new
  theorem is claimed to have compiled or passed kernel replay. Serotine
  authentication was available but the registration limit rejected a new
  agent. No other agent was stopped.

## Next construction target

For an actual repeatable macro, prioritize a variable-time return or a
thick-stock role-swapping return inside the derived corridor. A finite
collection of physical affine families with exact safe transitions and
nonnegative parameter substitutions would suffice: every transition must
land in the next family for every parameter value, and the graph must be
closed with positive transition lengths. Induction then gives an infinite
ordinary digit orbit from a finite representative. No such closed graph
or seed has been established. A finite continuation alone does not solve
P196.
