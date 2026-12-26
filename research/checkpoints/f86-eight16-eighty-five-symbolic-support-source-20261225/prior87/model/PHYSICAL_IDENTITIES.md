# Exact physical identities for the new Eight16 Eleventh model

The dependency is pending54a57cea712ce712974982d01094af3a2ae992a7, not an accepted object. Its original17 binders and14 premises remain fixed. All five branch restrictions remain conclusion implications. All indices below are literal Lean zero-based indices.

## Same incoming witness
The public predecessor witness supplies canonical A at t-2, P at t-1, V>=15, W=V+1, L=W+1, two actual growing edges, A9 in {2,11}, A8 in {6,15}, lowA9=(A8+1)/10, P9=8, lowP10=0 and P10 in [1,12].
Therefore lowA10=A9/10. Put x=A10,y=A11,a=carry A(V-12),b=carry P(W-12). Exact next identities:
lowA11=(x+lowA10)/10;
cutA11=(y+a)/10; cutA10=(x+cutA11)/10;
P10=(x+lowA10)%10+(A9+cutA10)%10;
P11=(y+lowA11)%10+(x+cutA11)%10;
lowP11=P10/10; cutP11=(P11+b)/10; cutP10=(P10+cutP11)/10;
U10=P10%10+8+cutP10;
U11=(P11+lowP11)%10+(P10+cutP11)%10.
Every incoming quantity belongs to the one supplied A/P tuple. Access through11 follows from V>=15, not a new premise.

## Same future witness
Put w=U10,z=U11,q=Q9. Pending public support gives the exact12(w,q) pairs and lowQ9=0. The actual U/T/R low carries at10 are(1,1,0). Put(u,v,r)=their actual cuts at L-11 and(a,b,c)=their cuts at L-12:
T10=(w+1)%10+(w+u)%10;
R10=(T10+1)%10+(T10+v)%10;
Q10=R10%10+(R10+r)%10;
cutU10=(w+u)/10; cutT10=(T10+v)/10; cutR10=(R10+r)/10;
q=9+4*cutU10+2*cutT10+cutR10.
lowU11=(w+1)/10; lowT11=(T10+1)/10; lowR11=R10/10;
T11=(z+lowU11)%10+(z+a)%10;
R11=(T11+lowT11)%10+(T11+b)%10;
Q11=(R11+lowR11)%10+(R11+c)%10.
The SAME-boundary equations require u=(z+a)/10,v=(T11+b)/10,r=(R11+c)/10.
Put d=carry Q(L-12). Then cutQ11=(Q11+d)/10 and cutQ10=(Q10+cutQ11)/10.
The12 current pairs give10<=q<=16, hence lowQ10=1 and cutQ9=1. Since Q8=9, actual growing B satisfies:
B9=q%10;
B10=(Q10+1)%10+(q+cutQ10)%10;
B11=(Q11+(Q10+1)/10)%10+(Q10+cutQ11)%10.
The actual canonical future and final palindrome give Compatible B9 B10 and Compatible B10 B11. Compatible and labelClass are copied literally in meaning from accepted Basic8bfd3e28.

## Limits
This records local necessary assignments only. It does not reconstruct an actual word, show suffix extension, prove reachability, or establish a converse. A new Lean theorem must independently establish its finite statement and transport every equation from the same actual witnesses. The incoming/future projected intersection shares actual U10/U11; it is not a claim that independently surviving assignments can be joined into a complete word.
