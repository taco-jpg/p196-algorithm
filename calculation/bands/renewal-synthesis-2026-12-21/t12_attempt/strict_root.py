#!/usr/bin/env python3
"""Constructive synthesis of a rooted periodic exterior for a known growing centre.

This searches only exteriors with a fixed band boundary at every phase. A SAT
model is a candidate for literal decimal verification; UNSAT is confined to
this specified fixed-boundary width and period. No existential claim follows
without a model.
"""
import argparse,json,time
import bandsat as B

a=argparse.ArgumentParser()
a.add_argument('--V',required=True)
a.add_argument('--w',type=int,required=True)
a.add_argument('--N',type=int,default=48)
a.add_argument('--solver',default='cadical195')
a.add_argument('--output',required=True)
a.add_argument('--initial',help='Optional exact source exterior for a planted positive control')
a.add_argument('--prefix',help='JSON file of exact periodic root prefix rows')
a.add_argument('--case',type=int,help='Prefix case id')
a=a.parse_args()
V=list(map(int,a.V.split(','))); s=len(V); w=a.w; N=a.N
clock=[int(t%4==0) for t in range(N)]
rows,As,Bs,_,_=B.background(V,clock,10)
assert rows[N]==V
E=B.Enc(a.solver)
t0=time.monotonic()
def p(t,c): return rows[t][(c-w)%s]
def al(t,c): return As[t][(c-w)%s]
def be(t,c): return Bs[t][(c-w)%s]
X,AL,BE,HL=B.encode_strip(E,10,clock,w+s+3,[0]*(N+1),[w]*(N+1),p,al,be,True,False)
if a.initial:
 initial=list(map(int,a.initial.split(',')));assert len(initial)==w
 for c,v in enumerate(initial):E.add([X[0][c][v]])
if a.prefix:
 cases=json.load(open(a.prefix));chosen=next(x for x in cases if x['id']==a.case)
 pref=chosen['rows'];assert len(pref)==N and chosen['width']<=w
 for t,row in enumerate(pref):
  for c,v in enumerate(row):E.add([X[t][c][v]])
for t,g in enumerate(clock):
 E.add([-AL[t][0]])
 E.add([BE[t][0] if g else -BE[t][0]])
 if g:E.add([HL[t][1]])
 E.add([-X[t][0][0]])
 # At overflow the first fixed band cell uses the preceding variable high
 # digit. encode_strip checks transitions only inside its variable region;
 # this explicit seam equation is therefore essential for fixed boundaries.
 if g:
  want=(rows[t][-1]+Bs[t][0])%10
  E.add([X[t][w-1][v] for v in range(19) if (v+Bs[t][0])%10==want])
for c in range(w):
 for v in range(19):
  E.add([-X[0][c][v],X[N][c][v]])
  E.add([X[0][c][v],-X[N][c][v]])
# Lemma K fixes the outer pair at every phase of this minimum-density clock.
for t in range(N+1): E.add([X[t][0][(10,1,2,5)[t%4]]])
print(json.dumps({'phase':'solve','V':V,'N':N,'w':w,'vars':E.nv,'clauses':E.nc,'setup_seconds':time.monotonic()-t0}),flush=True)
r=E.S.solve()
out={'status':'SAT' if r else 'UNSAT','scope':'strict band boundary at every phase','V':V,'N':N,'w':w,'solver':a.solver,'seconds':time.monotonic()-t0}
if r:
 model=set(v for v in E.S.get_model() if v>0)
 out['exterior_rows']=[[B.letter_of(model,X[t][c])[0] for c in range(w)] for t in range(N)]
 # Independent literal carry replay with a long finite background and both
 # possible far-end carries. Only the protected rooted prefix is compared.
 for t in range(N):
  src=out['exterior_rows'][t]+rows[t]*20
  for inlet in (0,1):
   aa=[0]*(len(src)+1);bb=[0]*(len(src)+1);bb[-1]=inlet
   for j,x in enumerate(src):aa[j+1]=(x+aa[j])//10
   for j in range(len(src)-1,-1,-1):bb[j]=(src[j]+bb[j+1])//10
   gg=bb[0];assert gg==clock[t]
   lo=[(x+aa[j])%10 for j,x in enumerate(src)]
   hi=[(x+bb[j+1])%10 for j,x in enumerate(src)]
   got=[lo[j]+(hi[j] if not gg else (1 if j==0 else hi[j-1])) for j in range(len(src))]
   want=out['exterior_rows'][(t+1)%N]+rows[t+1]*20
   assert got[:w+3*s]==want[:w+3*s],(t,inlet)
 out['literal_prefix_validation']='PASS: all phases, both far-end carries'
out['vars']=E.nv;out['clauses']=E.nc
open(a.output,'w').write(json.dumps(out,indent=2)+'\n')
print(json.dumps(out),flush=True)
