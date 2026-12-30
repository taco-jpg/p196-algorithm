# Column4 of the same complete head13 guard

Status: SOURCE_ONLY_UNCOMPILED. The Lean source and all audit code are
published and wholly read back. No Lean parser, elaborator, checker, native
gate, table lookup, finite enumeration, seed trajectory or provider replay
was executed.

## Exact inherited branch

The complete parent is eecb3edd6f79d5711f5ad3ff6448d49a12182d74.
Its original seven inputs and whole conclusion remain unchanged. Inside
the retained head13 branch, h, p and g are the same earlier canonical
rows. The additional condition remains internal: paired prefix h is
[3,4,9]. Under that condition the already retained physical context has
P=H, two nongrowing maps h→p→g, and the growing map g→R of width P+1,
where R = nextColumns g P.

Column3 gave h-prefix349, p-prefix699, g-prefix1399, the low cuts
(carry h3, carry p3, carry g3, carry R3)=(0,0,1,0), and exactly these
two surviving guard alternatives:

* w=0, z=1, with g3≤4 or g3=9;
* w=1, z=0, with 9≤g3≤11.

Here w=carry g(P−3), z=carry R(P−2). Neither alternative is selected.
Both original predecessor modes remain outside this conditional branch.

Column3 scope qualification: in the upper w=1 case, the existing bound
and true row equations already give R3=g3−9≤2 and z=0. SourceGuard at3
is specifically needed to restrict the lower w=0 case to g3≤4 or g3=9.
The new column4 argument below uses its own exact SourceGuard instance.

## Correlated backward refinement before column4

Let a=h3, b=p3, c=g3, alpha=carry h(H−4), beta=carry p(P−4).
The retained cut3 values of h and p are both1. Their true backward
recurrences are 1=(a+alpha)/10 and 1=(b+beta)/10. Together with the
two physical column3 equations

b+10*(a/10+1)=2*a+alpha,
c+10*(b/10+1)=2*b+beta,

a≤17, the bounded actual bits, and c≤4 or c≥9, they imply exactly these
necessary correlated cases:

* a=9 or a=14: alpha=beta=1, b=c=9;
* a=15: b=10+alpha, c=2*alpha+beta;
* a=16: alpha=beta=0, b=12, c=4;
* a=17 and alpha=0: beta=1, b=14, c=9;
* a=17 and alpha=1: b=15, c=10+beta.

Thus a belongs to {9,14,15,16,17}. The proof is symbolic linear/division
reasoning with the true same-word carry recurrences. No enumeration or
lookup is used. Third349CarryCases retains the correlated values rather
than only this five-value projection.

## New same-word equations

Write x=g3, y=g4, and retain the four next inner ports

alpha=carry h(H−4), beta=carry p(P−4),
gamma=carry g(P−4), delta=carry R(P−3).

Their next inner values are respectively at H−5, P−5, P−5 and P−4.
Every value is a carry of a complete retained row, never an independent
existential bit.

The accepted nongrowth equations, at the actual column4, give

p4 + 10*(carry h5 + alpha)
  = 2*h4 + carry h4 + carry h(H−5),

g4 + 10*(carry p5 + beta)
  = 2*p4 + carry p4 + carry p(P−5).

The accepted overflow equation is

R4 + 10*(carry g5 + w)
  = g4 + g3 + carry g4 + gamma.

The reflected carry equations give

alpha=(h4+carry h(H−5))/10,
beta=(p4+carry p(P−5))/10,
gamma=(g4+carry g(P−5))/10,
delta=(R4+carry R(P−4))/10.

The multiplier on the overflow left side uses w, while its right inlet
uses gamma. Confusing these two cuts would lose the required correlation.

The retained low cuts give
carry h4=h3/10, carry p4=p3/10,
carry g4=(x+1)/10, carry R4=R3/10.
Therefore the new overflow equation can also be written

R4 + 10*((y+(x+1)/10)/10+w)
  = y+x+(x+1)/10+gamma.

The complete SourceGuard at index4 is exactly

LowGuard R4 (carry R4) (carry R(P−4)).

Both R occurrences are the same width-P+1 successor. All these equations,
Third349CarryCases and the unprojected LowGuard remain in Next349FourthData.

## Consequences in the lower-port alternative

For w=0 and x≤4, the preceding equation fixes R3=x+10. Thus carry R4=1
and carry g4=0. The new equation reduces to

R4 = y%10 + x + gamma.

The complete guard forces LowSource R4. Since R4≤14, the only endpoint
condition needed in the displayed summary is that R4=4 or R4=14 forces
carry R(P−4)=0. The full record still contains the exact delta equation
and complete LowGuard, including the carry-sensitive coefficient9.

For w=0 and x=9, the existing reflected equations force gamma=0,
R3=9 and delta=1. The new column implies

y≤4, or
y=9 and carry g(P−5)=0 and carry R(P−4)=1.

In the second option the same nine-band reflected state persists one
column inward. This is a necessary conditional recurrence, not an
existence statement and not an exclusion. A global closure argument
cannot replace it by an arbitrarily chosen inner carry.

## Consequences in the upper-port alternative

For w=1, retain 9≤x≤11 and z=0. The preceding equation gives R3=x−9,
so carry R4=0 and carry g4=1.

There are two genuine inner-carry cases:

* gamma=0 forces 10≤x, y≤9, and y+x≤13 or 18≤y+x;
* gamma=1 forces 9≤y≤18, and y+x≤22 or 27≤y+x.

These follow by substituting the exact new overflow equation into
LowGuard, using gamma=(y+carry g(P−5))/10 and the bounded actual carries.
No finite table or prefix classifier was generated.

Both cases imply

g4≠4, g4≠5, g4≠6, g4≠14, g4≠15.

This is the public upper_port_excludes_fourth theorem. Its premise is
the retained upper reflected port. It does not discard the lower-port
alternative, the growing oldest mode, or any entire original head13 case.

## Exact original-seven attachment

HeadThirteen349FourthAncestry copies the full parent record literally
and appends only the conditional Next349FourthData consequence for its
same h,p,g,H,P,W. Compatible349FourthEntryCases changes only the owner
of that stronger head13 record.

same_head13_fourth_column destructures the old existential exactly once
and reconstructs the same witnesses. The old clock tau≥108 gives the
oldest row time tau−2≥106. Accepted numeric196_width_bounds and
canonical_unique derive the required width5 from that exact canonical
row. The theorem supplies no new caller width, guard, table membership,
source occurrence, or first-hit hypothesis.

first_hit_two_source_fourth_guard takes exactly the seven old inputs:
t,L,d, t≥110, canonical actual d, no earlier palindrome through t, and
the next actual palindrome. Its first conjunct is the whole previous
result. Its second conjunct uses the same k,g,W,e selected there. The
head13 condition and the oldest349 condition remain inside their old
branches. P=W is rewritten in both projection and survivor ports before
calling the raw theorem.

## Explicit semantic change after the first published draft

The first column4 raw proposal a58f02c2d0eea1967c91e8092f7e700120c1ac8d
and its audits remain preserved. Root's later backward-equation steering
adds Third349CarryCases, its symbolic proof and its actual-map bridge to
the selected raw source. The six exact insertion spans and whole forward/
inverse comparisons are recorded separately.

Actual source ecdd3fc5f4ae7d60f3459ffc55a9b1af6869aca3 has the same file
bytes, header, proof text and literal full predicate examples. Its selected
import now resolves to a stronger Next349FourthData body, explicitly
including Third349CarryCases. This is a semantic strengthening of the
new result, not unchanged mathematics. The old eecb3edd parent and its
entire original7 conclusion are unaffected. The combined audit binds the
complete new raw predicate body together with the complete Actual bodies.

## What remains open

The additional column restricts both surviving guard cases but does
not eliminate either. The complete h/p/g inner equations, all actual
tail carries, SourceGuard at all later columns, and the actual-history
requirements remain correlated. No current source proves those
remaining equations inconsistent at the center. No new prefix lookup
was issued and no actual occurrence is claimed.

The full audits contain five raw declarations/27 explicit arguments
and four Actual declarations/18 explicit arguments, combined9/45.
All five predicate definitions have complete literal Iff.rfl body
bindings. All four theorem statements have complete application checks.
All nine axiom-query commands are present; their output is unobserved.
