# SAME forward18 carry constraint

Paired Lean source and imported audit: e48175ee143d06f77ad2689c4f48f8ec3f311165. Status: SOURCE_ONLY_NATIVE_PENDING; independent review is pending.

The original eleven forward-history arguments are unchanged. The explicit conclusion-side assumptions are initial sixth1 and row6 fifth18. Define Rk,Wk from the SAME iterPairs s L k, Zk=Rk5, Yk=Rk4, Ck=carry(Rk,Wk-5), Ek=carry(Rk,Wk-6).

The unchanged6440-byte proof prefix gives actual C2=1 and Y6=11+4*C2+2*C4+C5. Subsequent actual sixth equations give Z1=2+E0, Z2=11+E0, Z3=3+2*E0+E2, Z4=12+2*E0+E2, Z5=5+4*E0+2*E2+E4, with C1=C3=0 and C4=1. Thus Y6=18 gives C5=1. Its actual row5 cut is (Z5+E5)/10=C5. If E0=0 then Z5+E5<=5+2+1+1=9, a contradiction. Therefore carry s(L-6)=E0=1.

All E values are actual carries bounded by1. Only the original three accepted alignment/fifth modules are imported. The explicit extra conditions are not inferred from a finite candidate table. The source contains nine new scalar helpers, each with at most four Nat variables; its public proof has no omega invocation. It reuses nineteen private helpers from forward14 source8966f6ab3a227efe160e4d0ee2e9ead814a939cc.

This is a conditional necessary carry, not an exclusion of18 or a resolution of decimal196. The64 scalar cases in AUTHOR_SCALAR_CASES.json are author sanity checks, not native verification.
