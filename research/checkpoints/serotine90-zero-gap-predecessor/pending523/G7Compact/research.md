# Original23 G7 sixth-column survivors

Status: SOURCE_ONLY_NATIVE_PENDING. This packet adds no P196 verdict.

The new original23 endpoint retains the entire U5=7 exclusion result, which already retains the full U5=4 exclusion and both terminal carry alternatives. Its only appended conclusion is G3=7 → U5=5 or U5=6.

The same original U/V/R flat rows have low5(U)=low5(V)=0 and reverse5(U,V,R)=(0,1,0). With a=U5,b=V5,c=R5 and the actual next inner carries x,y,z, the exact equations are:
- 0=(a+x)/10, 1=(b+y)/10, 0=(c+z)/10;
- b=a%10+(a+x)%10;
- c=b%10+(b+y)%10;
- x≤1,y≤1.

The first reverse equation gives a+x≤9, so b=2a+x≤18. The second gives b≥9, hence a≥4. If b=9, then a≤4. If b≥10, both b/10 and (b+y)/10 are1; the last reverse equation gives c≤9, and the two exact remainders force b≤14, hence a≤7. Therefore a belongs to4,5,6,7. The existing unchanged exclusions remove4 and7, leaving5 or6 without repeating either proof.

The physical endpoint explicitly requires active index5. The actual consumer derives5≤L from the retained prior contract; L=5 would reflect original U4=3 into original U0=1, so L≥6. It uses the existing canonical U and its exact V/R maps; no new witness or orbit time is selected.

Raw source `7aba3d614209e9d5d10e9da613ebb5a60ae6d60d` has the full13 scalar and full11 physical endpoint. Its complete imported audit is `6be7a97745bc0f298519a8184dd0e2737473c401`. Actual source `f59433cae7345cda01f744da0b48da49f2651e53` has the unchanged original23 input list; its complete audit is `42ccd07876bc844fc9a0871803f4061b92efbeb2`.

First `26e437dd898cd79f1ab4ef19300e7bb5fe8ca271` passes19/19 finite text/interface checks. No source repair, Lean parser run, finite enumeration or native gate was executed. Parent packet `04d3ddc9e96d1c56235341419474bd85d821179b` remains subject to independent peer and Root's native admission.
