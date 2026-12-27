# Uniform centered F future

Status: ordinary Lean source, independently reviewable and not yet compiled.

The sole public theorem has twelve arguments: the same function f, the center cut,
admissibility at width 2*cut+1, cut>=13, six initial coefficient constraints,
the complete nine interval [6,cut), and f(cut)=16. F4 is 8 or 17; F5 is 6 or 15.
Admissibility supplies the reflected half. No actual196 occurrence, first-hit,
terminal guard, or arbitrary future-row assumption is added.

The exact Foundation iterPairs chain returns widths
[2c+1,2c+2,2c+3,2c+4,2c+4,2c+4,2c+4,2c+5]
and final-carry values [1,1,1,0,0,0,1,0].
Its seventh state S has the following correlated alternatives:

- F5=6: S(c+2)=12, carry S(c+2)=1, and S6=13.
- F5=15: S(c+2)=8, carry S(c+2)=0, and S8=8.

These alternatives preserve the original F5 information. The current actual
center supplier may expose only its F5=6 arm; this generic theorem does not
extend that supplier's scope.

The source contains eighteen coefficient/carry profiles: four initial F cases
and two cases at each of the seven later stages. F4 disappears after A.
Every coefficient profile is a finite piecewise function with affine boundaries.
The builder proves the ordering of those boundaries for every cut>=13;
the Lean source itself performs exhaustive interval splits and proves every
actual carry recurrence. Foundation.forward_trace_unique identifies the
explicit traces with recursively computed carries.

The nextColumns proofs unfold the actual growing or nongrowing definition and
rewrite the already-established carry values. They include appended carry
digits and reflected indices. A finite-word congruence helper then transports
the profile result to the original f without constraining its irrelevant
values outside the represented width.

The numeric discovery report and all-cut interval DATA are provenance only.
They are not Lean assumptions, axioms, or imported proof objects. The source
does not execute a graph, enumerate arbitrary complete words, or sample widths.

The complete imported audit repeats the twelve binders and the literal result
with all eight stages. It prints the theorem's axioms. No native audit result
is claimed here. One author-side audit serialization error is preserved in
history: declaration syntax was initially placed after an example colon.
The corrected audit uses the quantified literal type; the source was unchanged.
