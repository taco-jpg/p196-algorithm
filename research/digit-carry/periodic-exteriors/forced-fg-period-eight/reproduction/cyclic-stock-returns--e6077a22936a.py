from itertools import product

def ports(q):
    # exact cyclic carries; each non9 forces carry, otherwise both fixed points
    out=[]
    for lo in (0,1):
      L=lo;L0=[];ls=[]
      for a in q:
        L0.append(L);L,d=divmod(a+L,10);ls.append(d)
      if L!=lo:continue
      for hi in (0,1):
        H=hi;H0=[];hs=[]
        for a in reversed(q):
          H,d=divmod(a+H,10);H0.append(H);hs.append(d)
        if H!=hi:continue
        out.append((tuple(L0),tuple(H0[::-1]),tuple(ls),tuple(hs[::-1])))
    return out

def returns(p):
    T=4*p;found=[]
    for q in product(range(19),repeat=p):
      if q!=min(q[i:]+q[:i] for i in range(p)):continue
      def go(w,t,history):
        if t==T:
          if w==q:found.append((q,history))
          return
        g=t%2
        for L,H,l,v in ports(w):
          z=tuple(l[i]+v[(i-g)%p] for i in range(p))
          go(z,t+1,history+[(w,L,H,l,v)])
      go(q,0,[])
    return found
if __name__=='__main__':
 import json
 for p in range(1,5):
  F=returns(p);print('p',p,'tiles',len(set(q for q,h in F)),'traces',len(F),'nonuniform',len(set(q for q,h in F if len(set(q))>1)),flush=True)
  # all nine has branching but may be large; no need to print full histories
  print(sorted(set(q for q,h in F)),flush=True)
  with open(f'bulk{p}.json','w') as f:json.dump(F,f)
