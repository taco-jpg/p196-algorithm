# A0 oldest-row incoming refinement

Status: complete Lean source draft; native elaboration, replay and audit have not run.

For one admissible folded row e of width LE and its complete physical map e -> c,
assume that c begins [3,11,15,6]. The source theorem keeps admissibility, the same
map, the target prefix, its fourth coefficient and the derived input fit.

The nongrowing case forces e to begin [1,15,17,2]. Its low carries after the
four coefficients are [0,1,1,0], while the high carries read backwards are
[1,1,0,1]. These are the recursively defined carries of e at its own LE.
The conclusion also retains LC=LE.

The growing case forces e to begin [12,8+9h,16,9], where h=carry e (LE-1).
The low carries are [1,h,1,1], and the next high carries are [1,0,0].
Here LC=LE+1. Admissibility bounds h by one, so the second coefficient is
8 or17. The source uses explicit bounded carry splits only for its scalar
arithmetic; it does not replace the full physical row by a freely chosen tuple.

For the second endpoint, add an admissible row f and the SAME physical edge
f -> e. An output beginning with1 cannot be a nongrowing output, by the
already accepted no_overflow_outer_ge_two theorem. In the growing case,
the accepted outer equation forces f's head to10. Its next delayed high
digit is at most1, so the second output coefficient is at most10. Thus the
nongrowing incoming alternative e=[1,15,17,2,...] contradicts that older
edge. The growing alternative is retained with its whole IncomingData.

This does not exclude A0. It reduces A0 to an older growing row with the
specified correlated prefix and carries. No actual196 membership is asserted
by the generic source, and both input edges remain explicit full hypotheses.

The actual join still to formalize uses the existing full6 actual B0 history.
It already supplies the canonical e at clock t-4, its exact map into c,
and5<=t. Hence one canonical f at t-5 and the exact f->e map can be supplied
without adding a caller clock premise. The new incoming theorem can then be
attached only under the existing B0 and c-nongrowing guards, preserving all
parent witnesses and the other surviving branch.

Reuse boundary: the three accepted source records and original descriptors
are retained literally from the minimal generic preparation f6a7239c. The new
module imports PrefixObstruction and PhysicalTransport. It neither recompiles
an accepted proof nor alters any selected R3 target. Searches for
ThreeElevenFifteen, the exact prefix3 11 15, and the outer-one second bound,
together with the current Issue505 ownership check, found no applicable
public supplier in the inspected scope. The FiveLayerR3A11 table occurrence
uses a different stepRow statement and is not used as this physical theorem.

Public endpoints:
- three_eleven_fifteen_six_incoming: full8.
- three_eleven_fifteen_six_with_older_edge: full12.

P196 remains undecided. Independent source review and native verification are pending.
