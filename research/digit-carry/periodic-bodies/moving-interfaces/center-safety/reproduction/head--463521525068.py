from itertools import product

def prefix_step(q,g,h):
 lo=[];hi=[];L=0;H=h
 for a in q:L,d=divmod(a+L,10);lo.append(d)
 for a in q[::-1]:H,d=divmod(a+H,10);hi.append(d)
 if H!=g:return None
 hi=hi[::-1]
 return tuple(l+(1 if i==0 else hi[i-1]) if g else l+hi[i] for i,l in enumerate(lo))

def graph(a):
 arcs=set()
 for b,x,y in product(range(19),range(2),range(2)):
  p=prefix_step((a,b),0,x)
  if p is None:continue
  q=prefix_step(p,1,y)
  if q is not None and q[0]==a:arcs.add((b,q[1],x,y))
 live=set(range(19));rounds=[]
 while True:
  nxt={u for u,v,x,y in arcs if u in live and v in live}
  if nxt==live:break
  live=nxt;rounds.append(sorted(live))
 return live,sorted(a for a in arcs if a[0] in live and a[1] in live),rounds
if __name__=='__main__':
 for a in (8,9):
  l,e,r=graph(a);print(a,'live',sorted(l),'arcs',e,'pruning rounds',r)
 assert graph(9)[0]==set()
 assert graph(8)[0]=={11,12,13,14,16,17,18}
