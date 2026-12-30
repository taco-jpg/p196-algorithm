# Earlier101 third-column correlation

Verification status is tracked separately in RESULT.json when the native gates finish. The mathematical target is a necessary profile for the SAME actual U→V→R→G with initial width L>=3, admissible whole U, U0=13 and normalized growth101. The widths are L,L+1,L+1,L+2. The frozen checked Earlier101SecondColumn supplier is imported directly; no accepted provider is rebuilt or replayed.

Write A=U1, d=U2, b=V2, c=R2, z=G2. Put q=carry U(L-1), h=carry U(L-2), k=carry V(L-2), j=carry R(L-2), s=carry U(L-3). The accepted second profile gives (A,q)=(5,0) or(14,1), V1=R1=G1=9, the required high V/R carries1, and actual heads13→4→9→10. Actual low carry U2 equals q; actual low V2 and R2 carries vanish. These facts are derived on the same row functions, not supplied independent scalar ports.

The existing physical column equations and backward carry recurrence give:

```
d<=18; s,k,j<=1; h=(d+s)/10
b+10*((d+q)/10+q)=d+A+q+h
1=(b+k)/10
c+10*(b/10+1)=2*b+k
1=(c+j)/10
z+10*(c/10+1)=c+10
```

All divisions are natural-number divisions. Source cases d<=8, d=9 and d>=10 yield either b=d+5,h=0; A=5,d=9,b=14+h; or b+4=d,h=1. The possible A=14,d=9 case has b<=5 and contradicts the required b>=9. The two intermediate outer-carry equations force b>=9 and c>=9; the local b bound is15. Hence b is9,14 or15. For b9 or14, k=j=1 and c=z=9. For b15, c=10+k and z=k, with k,j independently bounded by1 at this scalar stage.

The complete correlated row cover is:

|A|d|b|c|z|h|k|j|
|---:|---:|---:|---:|---:|---:|---:|---:|
|14|4|9|9|9|0|1|1|
|14|13|9|9|9|1|1|1|
|14|18|14|9|9|1|1|1|
|5|4|9|9|9|0|1|1|
|5|13|9|9|9|1|1|1|
|5|9|14|9|9|0|1|1|
|5|18|14|9|9|1|1|1|
|5|9|15|10|0|1|0|0|
|5|9|15|10|0|1|0|1|
|5|9|15|11|1|1|1|0|
|5|9|15|11|1|1|1|1|

ThirdProfile retains s<=1 and h=(d+s)/10 in addition to this table. Thus d=9,h=0 forces s=0; d=9,h=1 forces s=1. This does not assert that every listed row can be extended to a whole admissible history, or that any row occurs in the196 orbit.

The output third column belongs to{0,1,9}; A=14 forces output9. The physical endpoint retains the accepted SecondProfile and output prefix[10,9] along with the new ThirdProfile. The canonical endpoint uses a supplied canonical orbit196(t), the same actual growth101 hypotheses and the accepted full iterPairs representation. It derives a canonical orbit196(t+3) of exact width L+2, its complete bounded output map to the same G, the third-column set and the A=14 implication. There is no output-map premise or selected seed.

This refines the101 arm of the earlier-history cover. It does not close the global first-hit/head-supplier obligation or resolve P196. The other clock lanes are outside this task.
