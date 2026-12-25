# R5 earlier ninth restriction

Status: COMPLETE_SOURCE_PENDING_INDEPENDENT_REVIEW_UNCOMPILED_UNREPLAYED.

The endpoint retains the exact original capsB assumptions, independent b=0/80/160, Q31.take5=[8,10,10,9,13], Q27.take5=[14,13,6,4,6], Q25.take5=[8,12,10,5,11], Q23 seventh5, Q36 fifth15, Q27 seventh2. Every Q and carry refers to the SAME actual row.

The prior seventh/eighth theorem gives two cases:
(P21,S22,U23,H23(8),V24)=(11,3,13,0,6) or(13,7,17,1,15), with H21(8)=1.
Here P21 is Q21 eighth; all other P/S/U/V coordinates are eighth coefficients.

Let N=Q20 ninth,W=Q20 tenth,e=H20(10),X=Q21 ninth,f=H21(9).
The existing actual20 depth9 equation gives N+7=P21 or N=P21+2. Thus N=4/13 in the first case,6/15 in the second.
Let L be the actual incoming low carry to Q20 ninth, as computed from its complete prefix. Then L<=1 and the actual20 depth10 equation is:
X=(W+(N+L)/10)%10+(N+(W+e)/10)%10.
For N=B or B+9 with B=4 or6, scalar arithmetic gives X<=B+10. Equality forces W=9,e=1 and actual lowCarry20(10)=0. The accepted moving-nine-tail dual on the full original20 edge rules out f=1. Therefore maximal X implies f=0. This uses the actual highCarry20(10), including its scalar inlet; no zero boundary carry is assumed.

Set Y=Q22 ninth,g=H22(9),Z=Q23 ninth,h=H23(9),D=Q24 ninth,k=H24(9),T=Q25 eighth.
The actual21–24 depth9 edges and actual carries give:
Y=(X+1)%10+(X+f)%10;
Z=Y%10+(S22+(Y+g)/10)%10;
H23(8)=(Z+h)/10;
D=(Z+1)%10+(Z+h)%10;
T=(D+(V24+1)/10)%10+(V24+(D+k)/10)%10.
Existing reviewed prior-eighth sourcea068 supplies11<=T and T!=12. The actual recurrence supplies(X+f)/10=1.

The first scalar system has32 assignments and only(X,f)=(9,1),(10,0),(11,0),(11,1),(12,0),(12,1).
The second has16 assignments and only(X,f)=(12,0),(12,1),(14,0).
These counts are supplementary diagnostics over the displayed equations. They are neither a physical cap census nor proof of realization. No extra phase22 nine-tail premise is used: adding it would remove2 second-case scalar assignments without changing the three resulting pairs.

The public Lean adapter reconstructs actual20 prefixes through depth10 and21–24 through depth9, calls the full moving-nine dual only at20 depth10, and uses the same indexed rows throughout. All arithmetic case splitting is confined to small scalar helpers; the public adapter has0 omega calls. Twelve complete structural helpers are reused byte-for-byte. There are21 private declarations and1 public endpoint.

The wider earlier21–35 scalar relaxation remains nonempty: applying these original20 constraints leaves12416 and6720 paths respectively. All prior Q25 eighth alternatives and all five Q29 seventh/carry alternatives still survive. This eliminates previously admitted correlated histories; it does not exclude the whole R5 branch. Compilation, official kernel replay and full endpoint axiom audit remain pending.

## Source correction before independent acceptance

The original phase20 external low inlet is1 at b=0/80/160. Source872b incorrectly asserted0 in the ports20 literal; corrected sourceb4a20dd03650c40ecb43f25d9274f345fb15bc3f changes precisely that literal to1. The carry after prefix[12,15,9,3] is0 for either inlet, so every later displayed formula and theorem type is unchanged. The coupled diagnostic now initializes the actual inlet1; all2656 diagnostic assignments are preserved exactly (1072 first histories,1584 second histories). Original source, metadata and both diagnostic bodies are retained as history. No original version was compiled or accepted.
