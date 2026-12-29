# Whole incoming 3/12-tail obstruction: source draft

Status: SOURCE_ONLY. Researcher607 has invoked no Lean compiler, checker, or
provider replay for this module. The complete source and literal 4/7/4-input
audit are preserved separately from the verified source tree. Manager599
owns any new native gate. No theorem is reported as established here.

## Precise scope

The preceding complete C_n parent cover is necessary, not a converse:
an actual C_n must have a growing even-width parent
V=([9,17]++xs,none), with |xs|=n+9 and all entries of xs in {3,12},
after the flat [5,3,15] branch is removed using the existing actual196 API.
This draft investigates a complete arbitrary-tail incoming constraint on V.
It does not select a positive family or assume the old G-family exhausts
all histories.

## Exact nongrowing inverse

Let x be the current low incoming carry and y the reflected high outgoing
carry. Both are bits. The existing NoOverflow equations force:

| Emitted entry | Source entry | Next carry pair |
| --- | --- | --- |
| 3 | 1+10*y | (y,1-x) |
| 12 | 6-x+10*y | (y,x) |

The first two emitted entries [9,17] force source entries [4,18], and the
tail starts with carry pair (1,1). The recursive flatSource definition
retains every source entry; its theorem is not an alphabet-only projection.
The flat source has exactly the same even width and center none.

Each output3 toggles the parity of the sum of the two carry bits; output12
preserves it. The recursive flatPorts invariant records this statement.
NoOverflow.nil by itself does NOT impose equal terminal carries. The
physical_flat_ports lemma instead binds the recursively computed ports to
the actual SAME carry function at positions a+m and N-(a+m), using the
accepted folded_carry_transition and folded_emission_no_overflow.
At the even-width midpoint these are the same index. Consequently a genuine
nongrowing predecessor of V requires countThree(xs) mod2=0.

## Whole sublanguage exclusion

The exact existing pred2 soundness API is applied to the new single closed
leaf pred2[9,17,3]=[[4,18,11]]. This is a small kernel-decided leaf, not a
new inverse enumeration or a provider rebuild. It forces source head4.
The actual reflected outer carry then forces nongrowth.

Therefore every even word ([9,17,3]++tail,none), with tail over{3,12} and an
odd total number of3 entries in 3::tail, has no physical predecessor.
The final public theorem retains an arbitrary whole source Word and the
original existential Step witness. It excludes all predecessors of that
sublanguage, not just a chosen path or scalar carry assignment.

## Public draft endpoints

1. flat_V_inverse: four literal inputs; complete relation-level flat source.
2. nongrowing_V_inverse: seven literal inputs; SAME q,N,Admissible,actual
   nongrowth and exact output fold; complete source word plus even3 count.
3. no_parent_V_odd_three: four literal inputs; arbitrary source Word and
   arbitrary-length binary tail, concluding no original physical Step.

## Limits and continuation

This does not remove every V word, prove that the remaining words have
predecessors, bound the maximum history height, or exclude U_n/P196.
The growing V branch with first tail entry12 remains open at whole-word
level. Its complete matched/unmatched carry language must retain the
actual odd source center; omitting that center would admit false paths.

The saved six-generation C_n graph projection remains computational
evidence only. It contains alternatives to the named G-path. This does
not refute a statement restricted to sufficiently old actual196 histories,
and the graph has not been regenerated or filtered using this draft.

