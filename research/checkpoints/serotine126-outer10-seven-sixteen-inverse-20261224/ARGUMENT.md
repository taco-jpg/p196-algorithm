# Physical inverse of output head (10,7) or (10,16)

Status: complete excluded Lean source, author source/API and local arithmetic checks passed; native compilation, official same-object replay, and actual imported type/axiom audit have not run. P196 remains unresolved.

## Complete statement

For an arbitrary q : Nat → Nat and L : Nat, assume only Admissible L q, nextColumns q L0=10, and nextColumns q L1∈{7,16}. There is NO width premise.

The conclusion is3≤L and exactly the following necessary disjunction.

| Actual output second | Actual terminal carry | Input head | carry q(L−2) | carry q(L−1) | nextWidth |
| --- | --- | --- | --- | --- | --- |
| 7 | 0 | (5,3) | 1 | 0 | L |
| 7 | 1 | (9,17) | retained actual value; not additionally fixed | 1 | L+1 |
| 16 | 0 | (5,8) | 0 | 0 | L |

The output tags remain in the conclusion. Every carry is the actual recursive carry of this SAME q. This is a necessary classification, not a realization theorem or an equivalence asserting existence of the listed histories.

## Outer coefficient, before any width assumption

Admissibility already gives L>0, q₀≤18, and every in-range carry≤1. Let b=carry q(L−1). The original folded_carry_transition at index0 gives

carry q L = floor((q₀+b)/10).

If carry q L=0, folded_emission_no_overflow at0 gives output₀=q₀ mod10+(q₀+b)mod10=10. The quotient is0, so q₀+b≤9. Together with0≤b≤1 this forces q₀=5,b=0.

If carry q L=1, the accepted next_column_overflow_outer identity gives

10+10·carry q1=q₀+1.

The actual low recurrence is carry q1=floor(q₀/10). Since q₀≤18, the identity forces q₀=9. The high recurrence then forces b=1. These two alternatives are the private outer_ten_data statement.

For L=1, the unique input coefficient is a genuine odd-width centre and admissibility requires q₀ mod2=0. Both recovered values5 and9 are odd, so L≥2. The proof does not read or bound index1 until this lower bound has been derived.

## Actual second coefficient and linked reflected cut

Now set c=carry q(L−2). Both outer alternatives have low carry at1 equal0. The accepted high recurrence at index1 gives

b=floor((q₁+c)/10), with0≤c≤1 andq₁≤18.

In the nongrowth arm, b=0. Hence q₁+c≤9, and the accepted nongrowth emission reduces the second output to

q₁ mod10+(q₁+c)mod10=2q₁+c.

Output second7 therefore forces q₁=3,c=1. Output second16 forces q₁=8,c=0. The already recovered input outer5, terminal carry0, and high cut b=0 remain in each complete result.

In the growth arm, q₀=9 andb=1. The original folded_delay_update at index0 identifies the delayed reflected digit with(9+1)mod10=0. The accepted growth emission at index1 therefore gives output₁=q₁ mod10. Output16 is impossible. Output7, together with b=floor((q₁+c)/10)=1 andq₁≤18, forces q₁=17. The actual high cut b=1 and terminal carry1 are retained. No independent reflected carry witness is substituted.

## Width at least3

Each of the three recovered input heads has unequal entries:5≠3,9≠17,5≠8. At L=2, the original admissibility symmetry at index0 says q₀=q(L−1−0)=q₁. This contradiction derives L≥3.

The Lean width helper explicitly rewrites L−1−0=1 before using symmetry. It does not ask omega to identify unrelated function or row aliases. The public result has no input width restriction; its sole width condition is the derived conclusion3≤L.

Every nextWidth equation follows directly from the actual terminal carry already in that same branch. The growth branch's carry(L−2) remains unrestricted beyond the original physical assumptions, exactly as requested.

## Existing work and source scope

Root95 owns p196-r95-deeper000-ten-seven-sixteen-physical-inverse/fence1, announced5315/5428. Researcher126 took sole source authorship at5453 after reading the current issue481 coordination comment8047715658 and latest relevant Serotine messages. Researcher128's earlier head(1,8) predecessor classification remains separate and is not reproved.

The only import is the accepted P196.Foundations.LychrelDigitSums. All original source/API identities and signatures are saved in DEPENDENCIES.json and API_EXCERPTS.json. No pending module, PrefixObstruction import, old dependency rebuild, or native replay is required for source preparation.

## Verification status and preserved work

The complete public type is repeated in the imported audit, with no new opaque predicate. One actual axiom query is present. The source contains no sorry, admit, custom axiom, unsafe implementation, or native_decide. Both private helpers and the public proof body are complete.

The saved V8 review ran38 source/API/local-arithmetic checks successfully. Three deliberately corrupted audit statements were rejected: adding a width premise, deleting the nongrowth107 reflected cut, and changing the growth input second coefficient17 to7. The small scalar checks recover precisely two outer records and four reflected-cut records representing the three necessary output branches. These are local one-edge sanity checks only, not an enumeration of the684 saved histories or a wholeword realization search.

The exact source, full audit, provider signatures, mathematical argument, actual review function and results, negative controls, and invocation inputs are preserved. No Lean process has run; no successful native theorem or axiom set is claimed. Native diagnostics are not fabricated from the source inspection.

No branch/ref, workflow, registry, active Lean source, or main-tree activation was changed. Root95 retains independent review and native integration. This source supplies the requested deeper000 physical inverse; it does not by itself prove an impossible original196 history or resolve P196.
