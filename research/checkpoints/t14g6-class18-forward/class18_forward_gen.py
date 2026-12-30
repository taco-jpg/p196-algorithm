exec(open('class18_post_diag.py').read().split('\ntry:')[0])
R=0
for s in seeds:R=union(R,singleton(s))
layers=[R]
for k in range(5): R=union(R,post(R));layers.append(R)
def seq(n):
 if n==1: yield [];return
 for x,c in nodes[n]:
  for p in seq(c):yield [x]+p
states=list(seq(R));idx={tuple(s):i for i,s in enumerate(states)}
depth={tuple(s):next(k for k,L in enumerate(layers) if contains(L,s)) for s in states}
assert len(states)==53
ns='Fusion196.Class18ForwardData'
header='import ColumnBoundaryFiniteForward\nimport Class18SeedValidation\nnamespace '+ns+'\nopen Fusion196.ColumnBoundarySignature Fusion196.ColumnBoundaryRing Fusion196.ColumnBoundaryFiniteForward Fusion196.Class18BackCriterion\nset_option autoImplicit false\nset_option maxRecDepth 8192\nset_option Elab.async false\n'
def natlist(a):return '['+','.join(map(str,a))+']'
def sig(u):
 f,z,m=labels[u];return '⟨%d,%d,%s,%s⟩'%(f,z,str(bool(m&1)).lower(),str(bool(m&2)).lower())
with open('Class18ForwardData.lean','w') as f:
 f.write(header)
 for i,s in enumerate(states):f.write('def row%d : List Sig := [%s]\n'%(i,','.join(map(sig,s))))
 f.write('def statesList : List (List Sig) := [%s]\n'%(','.join('row%d'%i for i in range(53))))
 f.write('def states (i : Fin 53) : Boundary 14 := fun j=>((statesList[i.val]?).getD [])[j.val]?.getD ⟨0,0,false,false⟩\n')
 f.write('def ranks (i : Fin 53) : Nat := (%s : List Nat)[i.val]!\n'%natlist([depth[tuple(s)] for s in states]))
 f.write('end '+ns+'\n')
certs=[]
for i,s in enumerate(states):
 ss=list(map(labels.__getitem__,s));D=[set(range(19)) for j in range(14)];best=(19,0,0,set(range(19)))
 for k in range(1,100):
  E=[{a for a in D[j] if any(advance(w[j],ss[j],a,v)[2] for v in D[(j+1)%14])} for j in range(14)]
  z=min(map(len,E));j=next(j for j,d in enumerate(E) if len(d)==z)
  if z<best[0]:best=(z,k,j,E[j])
  if z==0 or E==D:break
  D=E
 _,n,j,A=best;chain=[[] for r in range(n)]+[list(range(19))]
 for r in reversed(range(n)):
  t=(j+r)%14;chain[r]=[a for a in range(19) if any(advance(w[t],ss[t],a,v)[2] for v in chain[r+1])]
 assert set(chain[0])==A
 kids=[]
 def walk(path):
  r=len(path)-1;t=(j+r)%14
  if r==14:
   if path[-1]!=path[0]:return
   col=[path[(u-j)%14] for u in range(14)];tt=tuple(ix[advance(w[u],ss[u],col[u],col[(u+1)%14])] for u in range(14));k=idx[tt];assert depth[tt]==depth[tuple(s)]+1;kids.append(k);return
  for v in range(19):
   if advance(w[t],ss[t],path[-1],v)[2]:walk(path+[v])
 for a in sorted(A):walk([a])
 assert len(set(kids))==len(kids)
 certs.append((j,chain,kids))
 assert len(chain)>1
print('seeds',[idx[tuple(s)] for s in seeds], 'edges',sum(len(k) for _,_,k in certs))
for start in range(0,53,5):
 name='Class18ForwardGate%d'%start;nsp='Fusion196.'+name
 with open(name+'.lean','w') as f:
  f.write('import Class18ForwardData\nnamespace '+nsp+'\nopen Fusion196.Class18ForwardData Fusion196.ColumnBoundaryFiniteForward Fusion196.Class18BackCriterion\nset_option autoImplicit false\nset_option maxRecDepth 8192\nset_option maxHeartbeats 0\nset_option Elab.async false\n')
  for i in range(start,min(start+5,53)):
   j,chain,kids=certs[i];f.write('def c%d : ChildCert 53 := ⟨⟨%d,by decide⟩,%s,[%s]⟩\n'%(i,j,'['+','.join(map(natlist,chain))+']',','.join('⟨%d,by decide⟩'%k for k in kids)))
   f.write('theorem gate%d : checkForward g states ranks ⟨%d,by decide⟩ c%d=true := by decide +kernel\n#print axioms gate%d\n'%(i,i,i,i))
  f.write('def certs : List (Fin 53 × ChildCert 53) := [%s]\n'%','.join('(⟨%d,by decide⟩,c%d)'%(i,i) for i in range(start,min(start+5,53))))
  f.write('theorem checked : certs.all (fun p=>checkForward g states ranks p.1 p.2)=true := by simp only [certs,List.all_cons,List.all_nil,%s,Bool.and_self]\n#print axioms checked\n'%','.join('gate%d'%i for i in range(start,min(start+5,53))))
  f.write('end '+nsp+'\n')
