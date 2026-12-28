# Incoming one-six high-third bound

**SOURCE_ONLY_UNCOMPILED.** Two complete Lean proof bodies 和 an expanded imported audit are preserved. Author checks do not establish Lean acceptance.

## Exact statements

`incoming_one_six_high_third_bounds` assumes one Admissible source p of width L>=4 whose next row begins [1,6]. It concludes:
- nextColumns(p,L,2)<=15;
- if that third coefficient equals15, nextColumns(p,L,3)<=9.

`actual196_one_six_high_third_bounds` assumes Canonical(orbit196(k),d,W), W>=5, 和 actual exterior [1,6]. It concludes the same two bounds on columnSum(d,W). The complete raw types are227/239 bytes, with6/7 explicit callers.

## Derivation

An admissible nongrowing step has outer coefficient at least2, using the existing PrefixObstruction interface. Thus the incoming head1 step grows.

The same source head is10, with first low carry1. Let a,b,c be its reflected carries at L-1,L-2,L-3. The reused second-cell lemma gives source second5+9*a 和 second low carrya. Hence the third output is
`(source_third+a)%10 + (5+9*a+b)%10`.

The first residue is at most9. The second is at most6 because a,b are bits, proving the upper15. Equality forces a=0,b=1. The source third is at most18, so its residue9 forces it to9. The same reflected transition b=(source_third+c)/10 then forces c=1. The next low carry is0.

Consequently the fourth output is exactly source_fourth%10: its reflected contribution is(9+1)%10=0. This proves the upper9 without selecting another source or independent carry history.

## Actual lift

The actual proof selects the canonical immediately preceding orbit row at k-1, together with its Admissible condition, exact nextWidth 和 full column map. WidthW>=5 guarantees predecessor widthL>=4. Both physical conclusions are transported through that same map to the supplied d.

The source imports only Foundation 和 PrefixObstruction. Private utilities 和 the earlier second-cell lemma are copied literally from the pinned earlier sources; those source modules are not imported. No pending H-family module is a dependency of these two bounds.

## Scope

The proposed result excludes actual [1,6,16,...] 和 actual [1,6,15,U>=10] at width>=5. It makes no claim about [1,6,12,18], reserved by Root. It does not assert occurrence of any profile or close the full five-seven family.

The next composition must preserve the SAME nongrowing five-seven predecessor 和 its complete further actual row. The current packet does not yet contain that composition. Both earlier boundary j cases remain retained.

Author38 checks include complete source/audit/API bindings, literal utilities, the exact scalar maximum case9/0/1/1, 和 the same-word transport. Native compilation 和 genuine source/API review remain pending.
