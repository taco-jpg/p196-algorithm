"""Exact arithmetic trace and loop certificate for a globally pumped family.
No inference from finite samples: repeated full transducer state proves pumping.
"""
from regular_image import *
from verify_language import arithmetic

def trace_data(K):
    N=11*K;M=len(str(N))-1;a=list(map(int,str(K).zfill(M)[::-1]));c=[0]
    for j in range(M+1):c.append(carry(a[j] if j<M else 0,a[j-1] if j else 0,c[-1]))
    K1,Tgood,Cgood=arithmetic(K);eps=len(str(11*K1))-len(str(N));H=int(str(N)[::-1])//11
    b=[0];d=[]
    for j in range(M):
        v=a[j]+a[M-1-j]-9*c[M-j]+b[-1];u,x=divmod(v,10);b.append(u);d.append(x)
    assert K1==sum(x*10**i for i,x in enumerate(d))+b[M]*10**M
    assert Tgood==all(x+y>=0 for x,y in zip(b,b[::-1]))
    states=[];seen=False
    for i in range(M//2+1):
        s=(a[i-1] if i else 0,a[M-i] if i else 0,c[i],c[M-i+1],b[i],b[M-i],eps,(d[M-i] if i else b[M]) if eps else 0,seen,i==0)
        states.append(s)
        if i<M//2:seen=seen or bool(c[i+1] or c[M-i])
    w,bit=fold(K);w1,bit1=fold(K1)
    if Tgood and Cgood:
        for i,x in enumerate(w):assert (states[i+1],w1[i]) in edges(states[i],x)
        end=terminal(states[-1],bit);assert end is not None
        x,z=end;assert (w1[len(w):] if x is not None else [])==([x] if x is not None else []) and z==bit1
    return K1,Tgood,Cgood,w,bit,w1,bit1,states

def certify(r,L0):
    K=int('99'+'1269'*r+'12680');trace=[]
    for t in range(19):
        v=trace_data(K);assert v[1] and v[2];trace.append(v);K=v[0]
    assert not arithmetic(K)[0]==K
    good=[]
    for i in range(min(len(v[3]) for v in trace)-3):
        yes=True
        for v in trace:
            w1=v[5];q=L0.r;ls=[q]
            for x in w1:q=L0.e[q][x];ls.append(q)
            if v[7][i]!=v[7][i+4] or ls[i]!=ls[i+4]:yes=False;break
        if yes:good.append(i)
    if not good:return None
    i=good[0];rows=[]
    for t,v in enumerate(trace):
        rows.append({'t':t,'source_cycle':v[3][i:i+4],'target_cycle':v[5][i:i+4],'cut_state':list(v[7][i]),'K_next':str(v[0]),'eps':v[7][i][6]})
    return {'r':r,'pump_index':i,'all_valid_indices':good,'rows':rows,'last_K':str(K)}
if __name__=='__main__':
    p=Path(sys.argv[1] if len(sys.argv)>1 else '.');L0=DFA.read(p/'L0.bin')
    for r in range(6,20):
        x=certify(r,L0)
        print(json.dumps(x if x else {'r':r,'no_fixed_cut':True}),flush=True)
        if x and r%2:break
