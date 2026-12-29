exec(open('search-small.py').read().split('y1=cell')[0])
def head_target(rej):
 return [[1 if q in rej else 2 for q in range(19)],[1]*19,[2]*19],[[True]*11,[False]*11,[True]*11]
def run(rej,depth,tag):
 V,F=head_target(rej);data={'head_reject':sorted(rej),'depth':depth,'target_trans':V,'target_final':F,'layers':[]}
 for j in range(depth):
  pre=gen_pre(V,F,cap=1000)
  if pre is None:print(tag,'raw state cap unknown at depth',j+1,flush=True);return None
  rows,U,G=pre;V,F,part,reps=mincert(U,G)
  data['layers'].append({'rows':rows,'raw_trans':U,'raw_final':G,'trans':V,'final':F,'map':part,'repr':reps})
  print(tag,'depth',j+1,'raw',len(U),'min',len(V),flush=True)
 print(tag,'profiles',[(cell(V,w),F[cell(V,w)[0]][cell(V,w)[1]]) for w in [([7],10),([5,0],10),([6,7],10)]],flush=True)
 Path(tag+'.json').write_text(json.dumps(data))
 z=augment(T,A,V,cap=1000)
 if z:
  U,G=z;g=graph(U,G,cap=25000)
  if g:
   print(tag,'combined',len(U),g[0],len(g[1]),len(g[2]),g[3],flush=True)
   for x,y in zip(g[3],g[3][1:]):print('edge',x,y,g[1][x,y],flush=True)
   if not g[3]:Path('positive.json').write_text(json.dumps({'trans':U,'final':[[(a,z) not in g[2] for z in range(11)] for a in range(len(U))]}))
  else:print(tag,'joint cap unknown')
 return V,F
for rej,depth,tag in [({1,3},2,'head13-d2'),({10,12},1,'head1012-d1'),({3},2,'head3-d2'),({1},2,'head1-d2')]:
 run(rej,depth,tag)
