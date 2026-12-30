# History C: exclude the remaining actual25 third-fourteen/fifth-nine arm

Status: complete source; independent source review pending; uncompiled and unreplayed.

## Original premises and exact result

Keep original caps, b independently0/80/160, actual31.take5=[8,10,10,9,13] and actual27.take5=[14,13,6,8,16]. The first endpoint excludes actual25.take5=[8,12,14,13,9]. The second endpoint retains exactly the first two paired cases of the reviewed three-history theorem2480.

## Same-row proof

The exact prior C theorem gives actual25 H25(5)=0, actual26.take5=[17,5,10,7,9], and actual H26(5)=0 in the selected branch. Existing e935 gives actual H27(5)=0 on the same actual27 prefix.

Accepted WidthSix supplies width>=6. Let v,r,u denote the actual sixth coefficients of rows25,26,27. All carry recurrences are on those full original rows.

1. H27(5)=0 gives (u+H27(6))/10=0, hence u<=9. No value of H27(6) is selected.
2. H26(5)=0 gives (r+H26(6))/10=0, hence r<10. The actual26 prefix has low carry0 after its first five coefficients. Its same stationary depth6 edge therefore gives
   u=r%10+(9+(r+H26(6))/10)%10=r+9.
   Thus r=0.
3. H25(5)=0 gives (v+H25(6))/10=0. The actual25 prefix has low carry1 after its fifth coefficient9. Its same depth6 edge gives
   r=(v+1)%10+(v+H25(6))%10.
   This is strictly positive. For v=9 the actual carry must be0 and the output is9; otherwise v+1<10 and the first summand is at least1. This contradicts r=0.

Every index5 carry recurrence uses actual index6 as its suffix inlet. The two depth6 edges preserve actual coefficients and carry bits. There is no added width or independent inlet premise, and no extra actual27 edge is needed to derive its sixth upper bound.

## Two retained correlated cases

Common H25(4)=0 and H26(3)=0 remain.

| Actual25 prefix | H25(3) | H25(5) | Actual26 prefix | H26(4) | H26(5) |
|---|---|---|---|---|---|
| [8,12,10,3,4] |0|1|[17,5,1,7,9]|0|0|
| [8,12,10,3,9] |0|0|[17,5,1,7,18]|1|unspecified|

The consumer passes these existing conjunctions through unchanged. It does not exclude the whole C branch or decide P196.

## Provenance

Five complete local structural declarations are exact copies of reviewed2480. Two small scalar lemmas, one full original-row adapter and one thin two-case consumer are new. The only research imports are reviewed2480 and e935. No compiler, replay, solver, census, fixture, cache, ledger, gate or ref action is claimed.
