"""Physical FG exterior with eleven-coefficient head and 48-cell stock.
Independent integer arithmetic, not Lean kernel checked. No true center.
The stock repeats arbitrarily: the exact boundary port before and after
each stock tile is identical at every one of the 8 clocks.
"""
H=["8<9::97974;","A50219?B>93","8=523;5?>4=","A6;472<;9:6","8>86;955217","A8A=29;:42?","8@@<6<13568","A=>5>436:<A"]
B=[";;@:25=:7639>?@;9<<869=;6526<:425=7;=36216;7554;",
"44>15;71?<799<>4065A=973=:4=5194;6@377<42=2?::93",
"7896679879:A928946;=<3A:755896:=68=::>:76668720=",
"?@B<<>B@?91?95@B8=3858?1?::@B=17=A722:1?<<<@>416",
"<=@<68>@=5;75?<@A<7;==>77728@=58;<?94327966:<957",
"58>5=A9>7<2?;;6>@5@3889?>>4A=7;A36;9964>B<=159;?",
";==:9<85<:58848;<<<:;@B5;:9<<;9:;9819@:9><756?18",
"388205A;51;@@8A366624>A<3206640239A39=20:5?:=:3A"]
decode=lambda s:tuple(ord(c)-48 for c in s)
H=list(map(decode,H));B=list(map(decode,B))
assert all(len(h)==11 for h in H) and all(len(b)==48 for b in B)
for t,(h,b) in enumerate(zip(H,B)):
    g=t%2;q=h+b+b
    high=[0]*(len(q)+1);high[-1]=next(v//10 for v in b if v!=9)
    for i in range(len(q)-1,-1,-1):high[i]=(q[i]+high[i+1])//10
    low=[0];delay=[1 if g else -1];out=[]
    for i,x in enumerate(q):
        hi=(x+high[i+1])%10
        out.append((x+low[-1])%10+(delay[-1] if g else hi))
        low.append((x+low[-1])//10);delay.append(hi if g else -1)
    assert high[0]==g and q[0]>0
    assert tuple(out)==H[(t+1)%8]+B[(t+1)%8]*2
    j=len(h);k=j+len(b)
    assert (low[j],high[j],delay[j])==(low[k],high[k],delay[k])==(low[len(q)],high[len(q)],delay[len(q)])
    assert max(b)>9 and any(x not in (0,11) for x in b)
    print(t,"physical inlet",low[0],high[0],delay[0],"stock port",low[j],high[j],delay[j])
print("PASS: all 8 exact head walks, periodic body loops and last-to-first edge.")
print("Terminal / moving seam remains unsupplied; no finite decimal seed.")
