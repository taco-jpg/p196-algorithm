exec(open('search-small.py').read().split('y1=cell')[0])
def prefix_target(p):
 # states 0..len(p)-1 matching proper prefixes; len(p) rejecting sink; len(p)+1 safe sink.
 n=len(p);t=[]
 for a in range(n):t.append([a+1 if q==p[a] else n+1 for q in range(19)])
 t.extend([[n]*19,[n+1]*19]);f=[[a!=n]*11 for a in range(n+2)]
 return t,f
def terminal_target(z):
 return [[0]*19],[[i!=z for i in range(11)]]
def length_target(mod,res):
 return [[(a+1)%mod]*19 for a in range(mod)],[[a!=res]*11 for a in range(mod)]
def build(U,F,depth,desc):
 U,F,part,reps=mincert(U,F)
 data={'desc':desc,'target_trans':U,'target_final':F,'layers':[]}
 for j in range(depth):
  pre=gen_pre(U,F,cap=500)
  if pre is None:return None
  rows,V,G=pre;U,F,part,reps=mincert(V,G)
  data['layers'].append({'rows':rows,'raw_trans':V,'raw_final':G,'trans':U,'final':F,'map':part,'repr':reps})
 return U,F,data
D=json.loads(Path('head13-d2.json').read_text());selector=D['layers'][-1]['trans']
T,A=augment(T,A,selector,cap=700)
for round in range(3):
 g=graph(T,A,cap=22000)
 if g is None:print('round cap unknown',len(T));break
 n,links,blocked,chain=g
 print('round',round,'states',len(T),'joint',n,'blocked',len(blocked),'chain',chain,flush=True)
 if not chain:
  print('POSITIVE candidate');Path('positive-adaptive.json').write_text(json.dumps({'trans':T,'final':[[(a,z) not in blocked for z in range(11)] for a in range(len(T))]}));break
 actual=([7],10);miss=None
 for x,y in zip(chain,chain[1:]):
  wi,wo=links[x,y];v=update(actual)
  print('edge',x,y,wi,wo,'actual',actual,v,flush=True)
  if cell(T,v)!=y:miss=(wi,actual,wo,v);break
  actual=v
 if miss is None:print('actual forbidden???');break
 wi,act,wo,v=miss
 tests=[]
 # candidate output predicates separating witness outputs and actual outputs
 for depth in [1,2]:
  w=wo if depth==1 else update(wo);z=v if depth==1 else update(v)
  for j in range(1,min(len(w[0]),3)+1):
   p=w[0][:j]
   if z[0][:j]!=p:tests.append((prefix_target(p),depth,['prefix',p,depth]));break
  if w[1]!=z[1]:tests.append((terminal_target(w[1]),depth,['center',w[1],depth]))
  if len(w[0])%2!=len(z[0])%2:tests.append((length_target(2,len(w[0])%2),depth,['length2',len(w[0])%2,depth]))
 scores=[]
 for (U,F),depth,desc in tests:
  cand=build(U,F,depth,desc)
  if cand is None:print('candidate cap',desc);continue
  sel,labels,data=cand
  if labels[cell(sel,wi)[0]][wi[1]]==labels[cell(sel,act)[0]][act[1]]:print('no separation',desc);continue
  joined=augment(T,A,sel,cap=700)
  if joined is None:print('join cap',desc);continue
  V,G=joined;g2=graph(V,G,cap=22000)
  if g2 is None: print('graph cap',desc,len(V));continue
  score=(10000 if not g2[3] else len(g2[3]),-len(V))
  print('candidate',desc,'observer',len(sel),'combined',len(V),'chain',len(g2[3]),'score',score,flush=True)
  scores.append((score,desc,V,G,data))
 if not scores:print('no candidate passed caps');break
 score,desc,T,A,data=max(scores,key=lambda x:x[0])
 print('chosen',desc,score,flush=True);Path('adaptive-chosen-'+str(round)+'.json').write_text(json.dumps(data))
