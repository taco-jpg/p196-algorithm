# Three older physical edges force growth before an eligible oldest-five row

Status: complete Lean source, not yet compiled. No accepted theorem is newly claimed.

Let c,b,a,u be the SAME supplied folded decimal words with widths LC,LB,LA,LU, and retain PhysicalStep(c,b), PhysicalStep(b,a), PhysicalStep(a,u). Assume the original admissibility conditions for c,b,a, 5≤LA, u0=5, and either (u1,u2)=(12,10) or (17,0).

The existing incoming cover is used without reclassification. In its nongrowing arm, a starts [2,16,4] or [2,18,9]. The reviewed public theorem two_large_low_third_incoming applied to b→a forces b to start [1,8,2] or [1,9,4]. The reviewed public theorem one_large_second_small_third_impossible applied to c→b then gives False. Width transport LA≤LB+1 and LB≤LC+1 ensures all three-column calls are fitted; no extra width assumption is added.

Consequently a→u grows. The complete existing growing cover is retained, including a0=14, a1=7+9H1, a2=3+9H2 and each original low/high carry. It gives LU=LA+1 and (u1,u2)=(12,10); therefore every [5,17,0] alternative is excluded independently of its fourth column.

The fourth emission is
u3=(a3+C3) mod10 + (a2+H3) mod10.
Here H2,H3 are the SAME carry values of a and each is a bit. Since a2=3+9H2, its delayed residue is at most4. The other residue is at most9. Thus u3≤13. The Lean conclusion preserves all supplied admissibilities, physical steps, fit/head/tail, and the WHOLE original FiveLargeIncomingCover before appending growth, exact width, surviving prefix and fourth bound.

This is stronger than the earlier three specific q3=4 oldest-prefix exclusions. It reuses their public head2/head1 suppliers; it does not reprove them. In the independently source-reviewed q3=9 eight-row expansion, the prospective application removes [5,12,10,17], [5,17,0,13], and [5,17,0,18]. The five remaining rows are [5,12,10,13], [5,12,15,3], [5,12,15,7], [5,17,5,3], [5,17,5,8]. This paragraph records a direct symbolic consequence, not a physical realization or a claim that any remaining row occurs in the actual196 orbit. A caller-preserving q3=9 composition remains separate work.

The accepted forward-only witness u→v→w→q→r has no supplied c→b→a→u chain; it remains untouched. P196 and the q3=3/q3=9 surviving branches remain unresolved.
