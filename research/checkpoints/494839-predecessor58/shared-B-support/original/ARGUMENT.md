# Shared sixth support for the original B history

Status: complete Lean source, independent source review pending, uncompiled and unreplayed.

For each independent b in {0,80,160}, retain original caps, actual31 prefix [8,10,10,9,13], actual27 prefix [14,13,6,8,11], and actual26 fifth4. No width or inward-carry premise is added.

## Same-row inputs

The reviewed B earlier theorem leaves actual26 prefix [17,5,1,7,4] or [17,5,1,16,4]; its other prefix has fifth13 and contradicts the fifth4 observation. Both retained fourth coefficients remain.

The earlier-fifth history gives actual28 prefix [9,7,13,17,3] and actual H27(5)=1. The original earlier-history theorem gives actual29 fifth4 or9. All rows and carries belong to the same original caps instance.

## Shared scalar support

Let r,u,z be actual26,27,28 sixth coefficients; c,d,e their actual depth6 high carries; and k the actual29 fifth. The actual edges and carry recurrence give:

- r%10+(4+(r+c)/10)%10=u;
- (u+1)%10+(u+d)%10=z and (u+d)/10=1;
- z%10+(3+(z+e)/10)%10=k, with k=4 or9.

The low carry into source26's sixth is zero for both fourth7 and fourth16. Source28's fifth3 also absorbs its incoming low carry, so the low carry into its sixth is zero.

The last equation gives z=1,6,10 or15. The odd27 equation gives (u,d,z)=(10,0,1),(12,1,6),(14,1,10),(17,0,15). Its source9/carry1 wrap emits zero and is incompatible with the derived z domain. The even26 equation removes u17 and leaves:

| Actual26 sixth | H26(6) | Actual27 sixth | H27(6) | Actual28 sixth | Actual29 fifth |
|---|---|---|---|---|---|
|6 or15|unspecified|10|0|1|4|
|8 or17|unspecified|12|1|6|9|
|9|1|14|1|10|4|

The new scalar proof splits bounded quotients0/1 symbolically. No finite census or native evaluation is used.

## Exact full-edge tail exclusion

In the last row, actual26 has prefix [17,5,1,w,4,9], w=7 or16. Its actual leftLow is1, and either complete prefix gives L26(6)=0. The same edge has source H26(6)=1 and target H27(6)=1.

Original26 is a nonadvancing clock-one phase. Accepted WidthSix supplies depth6. The accepted stationary_nine_tail_dual_impossible theorem on the full original26-to27 edge excludes exactly this last row.

The first two rows remain. No H26(6), extra width claim, or full-B exclusion is asserted. Separate first-B and third-B adapters can import this support without sharing their different earlier24 restrictions.

## Provenance and execution boundary

Seven complete structural helper copies, one new scalar lemma and one actual-row public adapter are recorded. The direct research imports are the existing B earlier, earlier-fifth and original earlier-history modules. The new TenSevenEarlier module is not imported.

Compiler, official replay, endpoint audit, solver, census, native constructor execution, cache, ledger, gate and ref operations: zero.
