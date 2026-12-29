from collections import deque
from pathlib import Path
# Reuse exact original native row scalar functions from published sparse checker diagnostic.
source=Path('../candidate-bfs.py')
if not source.exists(): source=Path('../native-image-product/candidate-bfs.py')
exec(source.read_text().split('root=')[0])
def gen_pre(T,F,cap=3000):
 start=((0,0),); ids={start:0}; queue=deque([start]); rows=[]; tr=[]; fs=[]
 while queue:
  s=queue.popleft(); row=[]
  for q in range(19):
   t=tuple(sorted(set((j,T[m][o]) for i,m in s for j,o in stepRows(i,q))))
   if t not in ids:
    if len(ids)>=cap: return None
    ids[t]=len(ids); queue.append(t)
   row.append(ids[t])
  tr.append(row); rows.append(s)
  fs.append(tuple(not any(not F[T[m][e] if e is not None else m][u] for i,m in s for e,u in finishRows(i,z)) for z in range(11)))
 return rows,tr,fs
ST=[[step(m,q) for q in range(19)] for m in range(4)]
SF=[[not bad(m,z) for z in range(11)] for m in range(4)]
r,t,f=gen_pre(ST,SF)
print('maximal-one-image-safe',len(r),'max subset',max(map(len,r)),'seed',f[t[0][7]][10],'bad18',f[t[0][9]][0],flush=True)
def fmt(x): return '['+','.join(fmt(y) if isinstance(y,(list,tuple)) else str(y) for y in x)+']'
# Fin literals in table rows; all source i <45 and m <4.
rows='#[\n'+',\n'.join('['+','.join(f'({i},{m})' for i,m in s)+']' for s in r)+'\n]'
trans='#[\n'+',\n'.join('#['+','.join(map(str,s))+']' for s in t)+'\n]'
Path('PrebadData.lean').write_text('''import PreimageFilter
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage
open Agent107.FoldedDFA ProductTest
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 50000
def preRows : Array (List (PreCell 4)) := '''+rows+'''
def preTransitions : Array (Array Nat) := '''+trans+'''
def row54 (i : Fin 54) : List (PreCell 4) := preRows[i.val]!
def step54 (i : Fin 54) (q : Nat) : Fin 54 :=
  if q < 19 then ⟨preTransitions[i.val]![q]! % 54,Nat.mod_lt _ (by decide)⟩ else 1
theorem rows_initial : row54 0 = [init safeMonitor] := by decide +kernel
theorem rows_empty : row54 1 = [] := by decide +kernel
theorem exact_small : ∀ (i : Fin 54) (q : Fin 19),
    row54 (step54 i q.val) = nextSet safeMonitor (row54 i) q.val := by decide +kernel
theorem exact_all (i : Fin 54) (q : Nat) :
    row54 (step54 i q) = nextSet safeMonitor (row54 i) q := by
  by_cases h : q < 19
  · exact exact_small i ⟨q,h⟩
  · have hnil : (row54 i).flatMap (fun a => preMove safeMonitor a q) = [] := by
      apply List.flatMap_eq_nil_iff.mpr
      intro a ha
      simp [preMove,h]
    rw [step54,if_neg h,rows_empty,nextSet,hnil]
    rfl
def table54 : TableCert safeMonitor 54 where
  pos := by decide
  rows := row54
  step := step54
  initial := rows_initial
  exact := exact_all
def learner54 : DFA 54 := filter safeMonitor table54
#print axioms rows_initial
#print axioms rows_empty
#print axioms exact_small
#print axioms exact_all
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage
''')
def check(T,F,cap=30000):
 # Check actual image inclusion of learner in itself, exact BFS.
 root=(('r',0,0),0); seen={root:([],[])}; pending=deque([root])
 def isfinish(i,a,o,z): return any((o,z) in list(finishRows(i,t)) for t in range(11) if F[a][t])
 def moves(u):
  if u[0]!='r': return
  _,i,a=u
  for q in range(19):
   for j,o in stepRows(i,q): yield o,('r',j,T[a][q])
  for o in range(19):
   if isfinish(i,a,o,0): yield o,('e',)
  if i==0: yield 7,('s',)
 def stop(u,z):
  if u[0]=='e': return z==0
  if u[0]=='s': return z==10
  return isfinish(u[1],u[2],None,z)
 while pending:
  u,b=pending.popleft(); xs,ps=seen[u,b]
  for z in range(11):
   if stop(u,z) and not F[b][z]:
    return ('clash',len(seen),xs,z,ps)
  for q,v in moves(u):
   d=(v,T[b][q])
   if d not in seen:
    if len(seen)>=cap: return ('unknown-cap',cap)
    seen[d]=(xs+[q],ps+[v]);pending.append(d)
 return ('closed_seed_included',len(seen))
print('horizon1',check(t,f),flush=True)
# Exact product intersection, preserves all nonzero horizon guards.
def inter(T,F,U,G,cap=3000):
 ids={(0,0):0}; pending=deque([(0,0)]); tr=[]; fs=[]
 while pending:
  a,b=pending.popleft(); row=[]
  for q in range(19):
   s=T[a][q],U[b][q]
   if s not in ids:
    if len(ids)>=cap: return None
    ids[s]=len(ids);pending.append(s)
   row.append(ids[s])
  tr.append(row);fs.append(tuple(x and y for x,y in zip(F[a],G[b])))
 return tr,fs
for h in [2,3]:
 pre=gen_pre(t,f)
 if pre is None: print('horizon',h,'preimage state cap unknown',flush=True);break
 z,u,g=pre
 new=inter(t,f,u,g)
 if new is None: print('horizon',h,'intersection state cap unknown',flush=True);break
 t,f=new
 print('horizon',h,'states',len(t),'seed',f[t[0][7]][10],'check',check(t,f),flush=True)
