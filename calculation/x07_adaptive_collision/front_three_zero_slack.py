"""All tight third-cell lifts of the certified two-cell (7,17) budget.
The prior table is reused byte-for-byte. No LP or orbit search is run.
Results remain computational until their corresponding Lean certificate.
"""
from collections import Counter, deque
from pathlib import Path
import hashlib, json, base64, zlib
from front_three_cycle_lift import third_step

ROOT=Path(__file__).resolve().parent
def enc(a,p,f,t): return (((a-1)*19+p)*19+f)*19+t
def dec(i): return (i//6859+1,i//361%19,i//19%19,i%19)

def main():
    inp=ROOT/'front_pair_minimal_potential.json'
    H=json.loads(inp.read_text())['potential_outer_near_far']
    n=18*19**3
    adj=[[] for _ in range(n)];indeg=[0]*n
    slacks=Counter();controls={}
    for a in range(1,19):
      for p in range(19):
       for f in range(19):
        for t in range(19):
         old=enc(a,p,f,t)
         for d in (0,1):
          g=(a+d)//10
          aa=2*a+d if g==0 else a%10+1
          for u in (0,1):
           e=(t+u)//10
           er=2*(1-g)*((p+(f+e)//10)//10)+g
           pp,ff,tt=third_step(g,p,f,t,u)
           new=enc(aa,pp,ff,tt)
           slack=H[a-1][p][f]+17*g-7*er-H[aa-1][pp][ff]
           assert slack>=0
           slacks[slack]+=1
           if slack==0:
            adj[old].append(new);indeg[new]+=1
            controls[(old,new)]=(d,u,g,er)
    queue=deque(i for i,k in enumerate(indeg) if k==0);order=[]
    while queue:
      old=queue.popleft();order.append(old)
      for new in adj[old]:
       indeg[new]-=1
       if indeg[new]==0:queue.append(new)
    out={
      'status':'EXACT COMPUTATION; full third-cell potential not Lean-certified',
      'source_input_sha256':hashlib.sha256(inp.read_bytes()).hexdigest(),
      'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
      'model_generator_sha256':hashlib.sha256((ROOT/'front_three_cycle_lift.py').read_bytes()).hexdigest(),
      'states':n,'edges':sum(slacks.values()),'slacks':dict(slacks),
      'acyclic':len(order)==n,'topological_vertices':len(order),
    }
    if len(order)==n:
      ranks=[0]*n;succ=[None]*n
      for old in reversed(order):
       if adj[old]:
        new=max(adj[old],key=lambda x:ranks[x])
        ranks[old]=ranks[new]+1;succ[old]=new
      assert all(ranks[old]>ranks[new] for old in range(n) for new in adj[old])
      top=max(range(n),key=lambda x:ranks[x]);path=[top]
      while succ[path[-1]] is not None:path.append(succ[path[-1]])
      out.update(maximum_rank=max(ranks),ranks=ranks,longest_path=[dec(i) for i in path])
    else:
      color=[0]*n;parent={};found=None
      for start in range(n):
       if not indeg[start] or color[start]:continue
       color[start]=1;stack=[(start,iter(adj[start]))]
       while stack and found is None:
        old,it=stack[-1];new=next(it,None)
        if new is None:color[old]=2;stack.pop();continue
        if not indeg[new]:continue
        if color[new]==0:
         parent[new]=old;color[new]=1;stack.append((new,iter(adj[new])))
        elif color[new]==1:
         path=[old]
         while path[-1]!=new:path.append(parent[path[-1]])
         path.reverse();path.append(new);found=path
       if found is not None:break
      assert found is not None
      edges=[]
      for old,new in zip(found,found[1:]):
       d,u,g,er=controls[(old,new)]
       edges.append({'source':dec(old),'target':dec(new),'outer_input':d,
                     'deep_input':u,'growth':g,'erosion':er})
      out.update(cycle=edges,cycle_growth=sum(x['growth'] for x in edges),
                 cycle_erosion=sum(x['erosion'] for x in edges))
    (ROOT/'front_three_zero_slack.json').write_text(json.dumps(out,indent=2)+'\n')
    packed=dict(out)
    if 'ranks' in packed:
      raw=bytes(packed.pop('ranks'))
      packed['ranks_encoding']='zlib then base64 of one unsigned byte per state in enc order'
      packed['ranks_sha256']=hashlib.sha256(raw).hexdigest()
      packed['ranks_zlib_base64']=base64.b64encode(zlib.compress(raw,9)).decode()
    (ROOT/'front_three_zero_slack.compressed.json').write_text(json.dumps(packed,indent=2)+'\n')
    print(json.dumps({k:v for k,v in out.items() if k not in ('ranks','longest_path','cycle')}))

if __name__=='__main__':main()
