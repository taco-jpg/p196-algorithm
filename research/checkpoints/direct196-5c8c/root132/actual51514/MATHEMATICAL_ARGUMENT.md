# Actual [5,1,15,14]: a coupled three-row return

Status: SOURCE_ONLY_UNCOMPILED. This packet contains one complete proposed Lean theorem and one expanded history predicate. No Lean compiler, kernel checker, accepted proof replay, provider restoration, or object acquisition was invoked.

## Scope and attribution

The only public hypotheses are a canonical row for orbit196 at time t and the exact four-column prefix [5,1,15,14]. The candidate derives n >= 12 and t >= 6, retaining the same three predecessor rows, their own widths, complete forward maps, modes, all four physical low/far carry ports, and all four cuts. It does not assert that the branch is impossible.

Root supplied the initial suggestion to inspect the nongrowing [2,10,17,6] predecessor and to retain the separate growing branch of the upstream [10,3,11,9] theorem. This implementation, the second mode elimination, the third growing family, and the coupled width boundary were developed in this agent's lane. Every accepted scalar, canonical predecessor, and cut utility is directly referenced with zero new theorem credit.

The frozen upstream BTenThreeElevenNineReturn source remains unchanged. This new core uses only its own actual [5,1,15,14] entrance; it does not select the upstream growing arm or assert an unrestricted [10,3,11,9], [14,5,1], or [10,4,5,9] exclusion.

## Exact selected rows

For a current actual row d, the theorem retains:

| Row | Clock | Width | Mode into the newer row | Prefix | Low carries 1..4 | Far carries 1..4 |
| --- | --- | --- | --- | --- | --- | --- |
| u | t-1 | n | nongrowing | [2,10,17,6] | [0,1,1,0] | [1,1,0,1] |
| v | t-2 | n | nongrowing | [1,5,8,13] | [0,0,0,1] | [0,0,1,0] |
| w | t-3 | W, W+1=n | growing | [10,4+9a,4+9b,9+9c] | [1,a,b,c] | [a,b,c,f] |

The bits a,b,c,f are all below2. The accepted plus-nine balance retains c=0 -> b=0 and f=0. The final bit f remains explicit when c=1. Both nongrowing NoOverflow relations and the growing OverflowTail [5,8,13] are retained, rather than replaced by prefix summaries.

The physical cuts are defined by actualState on these very rows. Nongrowing delay is -1. The growing delays are a, (4+9a+b)%10, (4+9b+c)%10, and (9+9c+f)%10.

## Reuse and mode discharges

The public accepted five_one_forward_nongrowing directly eliminates a growing predecessor of [5,1,15,14]. Four applications of the accepted nongrowing inverse give [2,10,17,6] with the first table of ports.

For [2,10,17,6], a putative growing source starts at11. The existing growing_source_balance with differences(2,8) gives the next source8+9a. The existing private growing_plus_nine_balance with base8 then gives9+9b. The accepted growing_output_bounds would require9 <= 6+1 at the last output, a contradiction. The nongrowing inverse therefore gives the same actual [1,5,8,13] row and its full ports.

The public accepted actual_head_one_growing_predecessor selects the final row once. The public growing_four_frame and growing_actual_interior_balance with differences(1,4) and(4,4) give source10,4+9a,4+9b. The accepted plus-nine balance with base4 gives9+9c and retains the final reverse carry and c=0 coupling. There is no independently reproved head-one mode or generic inverse.

## The joint width boundary

Reflection excludes W=4,5,6 in the growing family, so W>=7. The sharper W>=11 uses the two succeeding nongrowing maps simultaneously; it is not a scalar-only width claim.

* W=7 makes n=8. The same v carry at4 would have to be both its low4=1 and far4=0.
* W=8 makes n=9. Reflection gives q4=q3=9+9c, and the identical carry index gives f=c. The growing fourth-to-fifth emission is v4=18. Then carry(v,5)=1 contradicts the retained far4=0.
* W=9 makes n=10. The central q4 is even. The retained c/f coupling forces v4>=9. Reflection gives v5=v4, so the two successive carries after low4=1 stay1. The retained far4 is carry(v,6)=0, a contradiction.
* W=10 makes n=11. Write E=q4=q5 and e=carry(q,5). The reverse carry gives f=(E+e)/10, while e=(E+c)/10. The v reverse port at4 implies v4<=9. The displayed growing equations force v4=9 and v5=0. Consequently the SAME nongrowing image u has u4=9, u5=2, and u6=9. Starting with u low4=0, carries5,6,7 all remain0, contradicting u far4=carry(u,7)=1.

These are the only widths below11 after the initial reflection bound. Thus W>=11 and n>=12. The existing actual_width_five_three applied to w gives3<=t-3, hence t>=6. No new public width or time hypothesis was added.

## Surviving boundary and failed stronger approach

The original equations admit the following width12 local chain:

    q = [10,4,4,9,0,6,0,9,4,4,10]
    v = [1,5,8,13,9,6,6,9,13,8,5,1]
    u = [2,10,17,6,9,13,13,9,6,17,10,2]
    d = [5,1,15,14,9,7,7,9,14,15,1,5]
    next(d) = [10,3,11,9,9,15,15,9,9,11,3,10]

All rows are symmetric, have entries0..18 with positive first entry, and have even central entries when their width is odd. Each displayed transition is evaluated from the original carry and digit equations. These are locally admissible rows, not certified members of the actual orbit196.

The complete bounded local computation retains10 growing four-column profiles. It found complete three-map examples at W=11, so an attempted further width increase or total contradiction from these constraints was rejected. The public theorem deliberately preserves these nonempty cases. Further actual ancestry is a separate unresolved obligation.

## Dependency and audit boundary

The selected graph has124 already accepted P196 providers and125 project nodes including this target. All provider records are whole literal rows of the153-provider origin plan9406a895. The only direct project import is accepted BTenEighteenZeroNineReturn; Lean is imported solely for official mkPrivateNameCore name construction. Standard roots are Lean and Std. Original three-stage supplier qualifications remain three-stage qualifications.

The audit checks the entire theorem type, the predicate type, and the complete expanded predicate by rfl, then prints axioms for both public declarations. Author checks authenticate source/API bindings, all124 source imports and hashes against the retained complete snapshot, scalar equations, and the local width examples. These checks are source-level evidence, not native acceptance.
