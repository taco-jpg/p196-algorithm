# R5 seventh-two high-carry continuation

Status: MANUAL_ARGUMENT_SAVED_FULL_ORIGINAL_ROW_ADAPTER_PENDING

This is a conditional continuation of the original A3 R5 profile. It is not a completed Lean theorem or a whole R5/A3 exclusion.

## Original hypotheses 和 exact dependencies

Retain original caps, b0/80/160, Q31.take5=[8,10,10,9,13], Q27.take5=[14,13,6,4,6], Q25.take5=[8,12,10,5,11], Q23 seventh5, 和 Q36 fifth15. Consider Q27 seventh2 with actual H27(7)=1.

The existing R5 tuple cover pairs Q27 seventh2 with Q26 seventh0 in both of its retained earlier histories. Its actual forward equations supply Q26.take6=[17,5,1,12,3,2], Q27.take6=[14,13,6,4,6,5], Q28.take6=[9,7,13,8,12,10], 和 Q29.take5=[17,11,12,11,4]. Accepted b711 supplies Q30.take5=[15,4,6,3,9], H30(5)=1, 和 H31(5)=0.

The completed shared original31–36 profile is source521889e83df90aae9e2559b1d6d0ea8d159d7eb8, packet17c695fb6b4dc78babd194802d6071238fdbc169. Its independent review is pending. Under Q36 fifth15 it leaves (Q31 sixth,H31(6))=(1,0),(3,1),(5,1),(8,0), with the correlated original32/33 histories.

## Initial actual27–31 chain

With Q27 seventh2/H27(7)=1, its stationary seventh output is Q28 seventh5. Moving28 then emits Q29 sixth6. The actual29 sixth output is Q30 sixth12+H29(6). Correct clock30=1 with preceding coefficient9 和 actual H30(5)=1 emits Q31 sixth2 or3.

The shared profile selects Q31 sixth3/H31(6)=1, hence H29(6)=1 和 Q30 sixth13. The same tuple fixes Q32 sixth8, Q33 fifth15, 和 actual H33(5)=0.

## Following actual columns

1. Put C=Q27 eighth. Actual26 has seventh0 和 low inlet0 into its eighth cell. Its clock1 output is
   C = X%10 + ((X+H26(8))/10)%10
   with X=Q26 eighth<=18 和 H26(8)<=1. Therefore C<=10. This does not require choosing H26(6) or H26(7).

2. Actual H27(7)=1 gives (C+H27(8))/10=1. Thus C=9 with H27(8)=1, or C=10. The stationary27 eighth output B=Q28 eighth is9,0,or1.

3. Moving28 uses preceding seventh5 with low inlet0, so Q29 seventh A is14/15 when B9, or5/6 when B0/1. Both B9 carry crossings remain. Actual H29(6)=1 excludes A5/6, leaving A14/15.

4. Actual29 emits Q30 seventh S=8/9/10/11. Correct clock30=1 uses preceding sixth13 和 low inlet1:
   Q31 seventh V=(S+1)%10+(13+(S+H30(7))/10)%10.
   Therefore V=12,3,4,5,or6. Actual H31(6)=1 forces V>=9, leaving V12.

5. Original31 has low inlet0 at this seventh cell. It emits Q32 seventh4/5. Moving32 has preceding sixth8 和 low inlet0, so its seventh-to-sixth output is Q33 sixth12/13.

6. Actual H33(5)=0 gives (Q33 sixth+H33(6))/10=0, contradicting Q33 sixth>=12.

## Scope 和 next source obligation

All rows are the same original caps rows. The existing R5 width10 makes every required source eighth/target seventh cell available. Actual carries at depths6/7/8 remain distinct; no free inward carry is substituted. The next deliverable must include the complete original26–33 adapter 和 a wrapper using the exact existing R5 tuple API plus the reviewed shared31–36 profile. No new source, compiler, replay, solver/census, archive, or ref action is claimed here.
