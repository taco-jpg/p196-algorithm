"""Bounded sparse cofinal rank certificate for finite exceptional prefix clones.
Only selected nodes/edges are certified; no SCC exhaustion used in theorem."""
from pathlib import Path
import os,json,gzip,base64
from collections import deque,defaultdict,Counter
outdir=Path(__file__).resolve().parent
os.chdir(outdir.parent.parent)
exec(open('coarse.py').read().split('for rej,depth,tag')[0])
D=json.loads(gzip.decompress(base64.b64decode(open('depth3-compact/depth3-data.json.gz.b64').read())))
T,F=D['compactTr'],D['compactFinal'];K=len(T);start=(0,0,0)
seen={start};todo=deque([start]);succ={};rev=defaultdict(list);parent={start:None};depth={start:0}
while todo:
 i,a,b=todo.popleft();v=(i,a,b);outs={}
 for q in range(19):
  for j,o in stepRows(i,q):
   p=(j,T[a][q],T[b][o]);outs.setdefault(p,(q,o))
   if p not in seen:seen.add(p);todo.append(p);parent[p]=(v,q,o);depth[p]=depth[v]+1
 succ[v]=outs
 for p in outs:rev[p].append(v)
ind={v:len(rev[v]) for v in seen};q=deque(sorted(v for v in seen if ind[v]==0));peeled=set()
while q:
 v=q.popleft();peeled.add(v)
 for p in succ[v]:
  ind[p]-=1
  if ind[p]==0:q.append(p)
cof=seen-peeled
term={v:[((v[1],z),(T[v[2]][e] if e is not None else v[2],c),e,c) for z in range(11) for e,c in finishRows(v[0],z)] for v in sorted(cof)}
bad={(a,z) for a in range(K) for z in range(11) if not F[a][z]};rv=defaultdict(list)
for v,es in term.items():
 for x,y,e,c in es:rv[y].append((x,v))
rank={x:0 for x in bad};q=deque(sorted(bad))
while q:
 y=q.popleft()
 for x,v in rv[y]:
  if x not in rank:rank[x]=rank[y]+1;q.append(x)
limit=max(rank.values())+1
need={x for x,k in rank.items() if k>0}
cov={v:{x for x,y,e,c in es if x in need and y in rank and rank[y]<rank[x]} for v,es in term.items()}
chosen={};witness={}
while need:
 v=max(sorted(cov),key=lambda w:len(cov[w]&need));g=cov[v]&need
 assert g
 chosen[v]=g
 for x in g:
  e,c=min((e,c) for xx,y,e,c in term[v] if xx==x and y in rank and rank[y]<rank[x]) if False else next((e,c) for xx,y,e,c in term[v] if xx==x and y in rank and rank[y]<rank[x])
  witness[x]=(v,e,c)
 need-=g
cn=set(chosen);cp={};todo=deque(sorted(cn))
while todo:
 v=todo.popleft()
 p=parent[v][0] if parent[v] and parent[v][0] in cof else min(x for x in rev[v] if x in cof)
 cp[v]=(p,*succ[p][v])
 if p not in cn:cn.add(p);todo.append(p)
rn=set(cn);todo=deque(sorted(rn))
while todo:
 v=todo.popleft()
 if parent[v] and parent[v][0] not in rn:rn.add(parent[v][0]);todo.append(parent[v][0])
nodes=sorted(rn,key=lambda v:(depth[v],v));ids={v:i for i,v in enumerate(nodes)};C=len(nodes)
par=[(ids[parent[v][0]],*parent[v][1:]) if parent[v] else (0,0,0) for v in nodes]
cofFlag=[v in cn for v in nodes];cofPar=[(ids[cp[v][0]],*cp[v][1:]) if v in cn else (0,0,0) for v in nodes]
rs=[[rank.get((a,z),limit) for z in range(11)] for a in range(K)]
ws=[]
for a in range(K):
 row=[]
 for z in range(11):
  if (a,z) in witness:
   v,e,c=witness[a,z];row.append((ids[v],e,c))
  else:row.append((0,None,0))
 ws.append(row)
print('reachable',len(seen),'cofinal',len(cof),'rank',len(rank),'histogram',dict(sorted(Counter(rank.values()).items())),'limit',limit)
print('chosen terminal nodes',len(chosen),'rank witnesses',len(witness),'cofinal certificate',len(cn),'reach certificate',C)
exceptions={0,1,2,4,7,11}
assert all(a in exceptions or rs[a][z]<limit for a in range(K) for z in range(11))
assert all(i==0 or par[i][0]<i for i in range(C))
assert all(not cofFlag[i] or cofFlag[cofPar[i][0]] for i in range(C))
assert all(i==0 or all(j not in exceptions for j in T[i]) or i==1 for i in range(K))
# Verify scalar selected exact rank edges before producing Lean certificate.
for (a,z),(v,e,c) in witness.items():
 assert v[1]==a and (e,c) in finishRows(v[0],z)
 b=T[v[2]][e] if e is not None else v[2]
 assert rs[b][c]<rs[a][z]<limit
data={'nodes':nodes,'parents':par,'marked':cofFlag,'markedParents':cofPar,'rank':rs,'witness':ws,'limit':limit}
(outdir/'cofinal-data.json.gz.b64').write_text(base64.b64encode(gzip.compress(json.dumps(data,separators=(',',':')).encode(),mtime=0)).decode()+'\n')
ns='Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data'
def head(mod):
 return f'''import {mod}
namespace {ns}
open Agent107.FoldedDFA Agent107.FoldedTransducer Agent107.FoldedDFA.Encoding
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
'''
def end():return f'end {ns}\n'
def ar(x):return '#['+','.join(map(str,x))+']'
def rows(x):return '#[\n'+',\n'.join(ar(r) for r in x)+'\n]'
def tup(x):return '('+','.join(map(str,x))+')'
txt=head('TailRefinement')
txt+=f'''abbrev CNodes := {C}
def nodeData : Array (JointCell 223) := #[{','.join(tup(v) for v in nodes)}]
def parentData : Array (Fin CNodes × Nat × Nat) := #[{','.join(tup(v) for v in par)}]
def markData : Array Bool := #[{','.join(str(x).lower() for x in cofFlag)}]
def predData : Array (Fin CNodes × Nat × Nat) := #[{','.join(tup(v) for v in cofPar)}]
def node (i : Fin CNodes) : JointCell 223 := nodeData[i.val]!
def parent (i : Fin CNodes) : Fin CNodes × Nat × Nat := parentData[i.val]!
def marked (i : Fin CNodes) : Bool := markData[i.val]!
def pred (i : Fin CNodes) : Fin CNodes × Nat × Nat := predData[i.val]!
def certArc (a b : JointCell 223) (q o : Nat) : Prop :=
  q<19 ∧ (b.1.val,o) ∈ stepRows a.1.val q ∧
  compact.step a.2.1 q = b.2.1 ∧ compact.step a.2.2 o = b.2.2
instance decCertArc (a b : JointCell 223) (q o : Nat) : Decidable (certArc a b q o) :=
  inferInstanceAs (Decidable (q<19 ∧ (b.1.val,o) ∈ stepRows a.1.val q ∧
    compact.step a.2.1 q = b.2.1 ∧ compact.step a.2.2 o = b.2.2))
def reachCheck (i : Fin CNodes) : Prop :=
  i.val=0 ∨ ((parent i).1.val<i.val ∧ certArc (node (parent i).1) (node i) (parent i).2.1 (parent i).2.2)
instance decReachCheck (i : Fin CNodes) : Decidable (reachCheck i) :=
  inferInstanceAs (Decidable (i.val=0 ∨ ((parent i).1.val<i.val ∧
    certArc (node (parent i).1) (node i) (parent i).2.1 (parent i).2.2)))
def predCheck (i : Fin CNodes) : Prop :=
  marked i = true → marked (pred i).1 = true ∧ certArc (node (pred i).1) (node i) (pred i).2.1 (pred i).2.2
instance decPredCheck (i : Fin CNodes) : Decidable (predCheck i) :=
  inferInstanceAs (Decidable (marked i = true → marked (pred i).1 = true ∧
    certArc (node (pred i).1) (node i) (pred i).2.1 (pred i).2.2))
theorem origin_node : node 0 = TerminalGraph.origin compact := by decide +kernel
#print axioms origin_node
'''
(outdir/'CofinalNodeData.lean').write_text(txt+end())
def chunkcheck(name,R,Q,body,chunk=30):
 txt='';parts=[]
 for i in range(0,R,chunk):
  k=min(chunk,R-i);nm=f'{name}_chunk{i}'
  binder=f'(a : Fin {k})'+(f' (q : Fin {Q})' if Q else '')
  b=f'''theorem {nm} : ∀ {binder},
    let i : Fin {R} := ⟨a.val+{i},by have := a.isLt; omega⟩
    {body} := by decide +kernel
#print axioms {nm}
'''
  parts.append(b)
 txt+=f'''theorem {name} : ∀ (i : Fin {R})'''+(f' (q : Fin {Q})' if Q else '')+f''', {body} := by
  intro i'''+(' q' if Q else '')+'''
  have hbound := i.isLt
'''
 for j,i in enumerate(range(0,R,chunk)):
  k=min(chunk,R-i);p='  '+'  '*j
  if i+k<R:
   txt+=f'{p}by_cases hh{i} : i.val<{i+k}\n';p+='  ';txt+=p[:-2]+'· '
  else:txt+=p
  txt+=f'have hh : i.val-{i}<{k} := by omega\n'
  txt+=p+f'have he : (⟨(i.val-{i})+{i},by omega⟩ : Fin {R}) = i := Fin.ext (by change i.val-{i}+{i}=i.val; omega)\n'
  txt+=p+f'simpa only [he] using ({name}_chunk{i} ⟨i.val-{i},hh⟩'+(' q' if Q else '')+')\n'
  if i+k<R:txt+=p[:-2]+'·\n'
 return parts,txt+f'#print axioms {name}\n'
parts1,agg1=chunkcheck('reach_cert',C,0,'reachCheck i',chunk=40)
parts2,agg2=chunkcheck('pred_cert',C,0,'predCheck i',chunk=40)
prev='CofinalNodeData'
for k,block in enumerate([parts1[:7],parts1[7:],parts2[:7],parts2[7:]],1):
 mod=f'CofinalNodeChecks{k}'
 (outdir/(mod+'.lean')).write_text(head(prev)+''.join(block)+end());prev=mod
(outdir/'CofinalNodeExact.lean').write_text(head(prev)+agg1+agg2+'''
theorem arc_succ {a b : JointCell 223} {q o : Nat} (h : certArc a b q o) : b ∈ TerminalGraph.succ compact a :=
  (TerminalGraph.succ_iff compact a b).2 ⟨q,h.1,(b.1.val,o),h.2.1,rfl,h.2.2.1,h.2.2.2⟩
theorem node_reachable (i : Fin CNodes)  : TerminalGraph.Reach compact (node i) := by
  have H : ∀ n : Nat, ∀ a : Fin CNodes, a.val=n → TerminalGraph.Reach compact (node a) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro a he
      rcases reach_cert a with hz|⟨hp,ha⟩
      · have hz' : a=0 := Fin.ext hz
        rw [hz',origin_node]
        exact ProductTest.Saturate.Walk.start
      · have hlt : (parent a).1.val<n := by omega
        exact ProductTest.Saturate.Walk.more (ih _ hlt _ rfl) (decide_eq_true (arc_succ ha))
  exact H i.val i rfl
theorem node_cofinal (i : Fin CNodes) (hi : marked i = true) : Cofinal compact (node i) := by
  let P : JointCell 223 → Prop := fun a => ∃ j, marked j=true ∧ node j=a
  apply cofinal_of_predecessor compact P
  · intro a ha
    obtain ⟨j,hj,rfl⟩ := ha
    exact node_reachable j
  · intro a ha
    obtain ⟨j,hj,rfl⟩ := ha
    obtain ⟨hm,hp⟩ := pred_cert j hj
    exact ⟨node (pred j).1,⟨(pred j).1,hm,rfl⟩,arc_succ hp⟩
  · exact ⟨i,hi,rfl⟩
#print axioms arc_succ
#print axioms node_reachable
#print axioms node_cofinal
'''+end())
def wval(v):return f'({v[0]},{"none" if v[1] is None else "some "+str(v[1])},{v[2]})'
txt=head('CofinalNodeExact')
txt+=f'''def rankLimit : Nat := {limit}
def rankData : Array (Array Nat) := {rows(rs)}
def witnessData : Array (Array (Fin CNodes × Option Nat × Nat)) := #[\n'''+',\n'.join('#['+','.join(map(wval,r))+']' for r in ws)+'''\n]
def rankCell (x : FinalCell 223) : Nat := rankData[x.1.val]![x.2.val]!
def wit (x : FinalCell 223) : Fin CNodes × Option Nat × Nat := witnessData[x.1.val]![x.2.val]!
def witRow (x : FinalCell 223) : FinishRow := ⟨(wit x).2.1,(wit x).2.2⟩
def witTarget (x : FinalCell 223) : FinalCell 223 :=
  (compact.run (node (wit x).1).2.2 (witRow x).extra.toList,
    ⟨(witRow x).slot%11,Nat.mod_lt _ (by decide)⟩)
def rankCheck (x : FinalCell 223) : Prop :=
  rankCell x < rankLimit → allowed compact x = false ∨
    (marked (wit x).1 = true ∧ (node (wit x).1).2.1=x.1 ∧
      witRow x ∈ finishRows (node (wit x).1).1.val x.2.val ∧
      (witRow x).slot<11 ∧ rankCell (witTarget x)<rankCell x)
instance decRankCheck (x : FinalCell 223) : Decidable (rankCheck x) :=
  inferInstanceAs (Decidable (rankCell x < rankLimit → allowed compact x = false ∨
    (marked (wit x).1 = true ∧ (node (wit x).1).2.1=x.1 ∧
      witRow x ∈ finishRows (node (wit x).1).1.val x.2.val ∧
      (witRow x).slot<11 ∧ rankCell (witTarget x)<rankCell x)))
def exceptional (a : Fin 223) : Prop := a=0 ∨ a=1 ∨ a=2 ∨ a=4 ∨ a=7 ∨ a=11
instance decExceptional (a : Fin 223) : Decidable (exceptional a) :=
  inferInstanceAs (Decidable (a=0 ∨ a=1 ∨ a=2 ∨ a=4 ∨ a=7 ∨ a=11))
def coverCheck (a : Fin 223) (z : Fin 11) : Prop := ¬ exceptional a → rankCell (a,z)<rankLimit
instance decCoverCheck (a : Fin 223) (z : Fin 11) : Decidable (coverCheck a z) :=
  inferInstanceAs (Decidable (¬ exceptional a → rankCell (a,z)<rankLimit))
def stepCheck (a : Fin 223) (q : Fin 19) : Prop :=
  (a≠0 ∧ a≠1 → ¬ exceptional (compact.step a q.val)) ∧
  (a=0 ∧ q.val>0 → compact.step a q.val≠0 ∧ compact.step a q.val≠1)
instance decStepCheck (a : Fin 223) (q : Fin 19) : Decidable (stepCheck a q) :=
  inferInstanceAs (Decidable ((a≠0 ∧ a≠1 → ¬ exceptional (compact.step a q.val)) ∧
  (a=0 ∧ q.val>0 → compact.step a q.val≠0 ∧ compact.step a q.val≠1)))
'''
(outdir/'CofinalRankData.lean').write_text(txt+end())
pr,ar=chunkcheck('rank_cert',223,11,'rankCheck (i,q)',chunk=10)
pc,ac=chunkcheck('cover_cert',223,11,'coverCheck i q',chunk=20)
ps,as_=chunkcheck('step_cert',223,19,'stepCheck i q',chunk=20)
prev='CofinalRankData'
for k,block in enumerate([pr[:8],pr[8:16],pr[16:],pc[:6],pc[6:],ps[:6],ps[6:]],1):
 mod=f'CofinalRankChecks{k}';(outdir/(mod+'.lean')).write_text(head(prev)+''.join(block)+end());prev=mod
(outdir/'CofinalRankExact.lean').write_text(head(prev)+ar+ac+as_+'''
theorem exact_rank_condition (x : FinalCell 223) (h : rankCell x<rankLimit) :
    allowed compact x=false ∨ ∃ y, CofinalLink compact x y ∧ rankCell y<rankCell x := by
  rcases rank_cert x.1 x.2 h with hb|⟨hm,hi,hr,hs,hl⟩
  · exact Or.inl hb
  · refine Or.inr ⟨witTarget x,?_,hl⟩
    have hh := cofinal_terminal compact (node (wit x).1)
      (node_cofinal (wit x).1 hm) x.2 (witRow x) hr hs
    change CofinalLink compact ((node (wit x).1).2.1,x.2)
      (compact.run (node (wit x).1).2.2 (witRow x).extra.toList,⟨(witRow x).slot,hs⟩) at hh
    rw [hi] at hh
    have he : (⟨(witRow x).slot%11,Nat.mod_lt _ (by decide)⟩ : Fin 11) = ⟨(witRow x).slot,hs⟩ :=
      Fin.ext (Nat.mod_eq_of_lt hs)
    unfold witTarget
    rw [he]
    exact hh
#print axioms exact_rank_condition
'''+end())
