"""Exhaustive literal-relation controls of the explicit W23 dispatcher."""
from itertools import product
from types import SimpleNamespace
from pathlib import Path
import hashlib,json,time
from cdcl_encoding import W20Encoding,HERE
from pysat.solvers import Glucose4
started=time.monotonic()
stats={'cases':0,'sat':0,'unsat':0,'models':[]}
def check(name,rows,domains,vs=None):
 if vs is None:vs=list(range(len(domains)))
 m=SimpleNamespace(dom=domains,rels=[{'name':name,'rows':rows}],cons=[(0,vs,0,'control')],blockers=[])
 enc=W20Encoding(m)
 allowed=set(map(tuple,rows));tested=positive=0
 with Glucose4(bootstrap_with=enc.cnf.clauses) as solver:
  for values in product(*(range(1<<len(b)) for b in enc.bits)):
   expected=all(mask>>v&1 for mask,v in zip(domains,values)) and tuple(values[v] for v in vs) in allowed
   assumptions=[lit if x>>i&1 else -lit for x,b in zip(values,enc.bits) for i,lit in enumerate(b)]
   actual=solver.solve(assumptions=assumptions)
   assert actual==bool(expected),(name,domains,values,actual,expected)
   tested+=1;positive+=actual
 stats['cases']+=tested;stats['sat']+=positive;stats['unsat']+=tested-positive
 stats['models'].append({'relation':name,'domains':domains,'ids':vs,'cases':tested,'sat':positive})
norm=[[x,c,(x+c)%10,(x+c)//10] for x in range(19) for c in range(2)]
sums=[[x,y,x+y] for x in range(10) for y in range(10)]
check('norm',norm,[(1<<19)-1,3,(1<<10)-1,3])
check('sum',sums,[(1<<10)-1,(1<<10)-1,(1<<19)-1])
for p,rows in enumerate(json.loads((HERE/'paired-domains.json').read_text())):
 check('w20_pair_'+str(p),[[v%19,v//19] for v in rows],[(1<<19)-1]*2)
for q,c,d,o in [(9,1,0,1),(18,0,8,1),(8,1,9,0),(0,0,0,0)]:
 check('norm',norm,[1<<q,1<<c,1<<d,1<<o])
check('norm',norm,[(1<<0)|(1<<9)|(1<<18),2,(1<<0)|(1<<1)|(1<<9),3])
check('sum',sums,[(1<<0)|(1<<9),1<<9,(1<<9)|(1<<18)])
# Repeated physical IDs are handled by the exact existing generic table method.
check('w20_pair_alias',[[0,0],[0,2],[1,1],[2,0]],[(1<<3)-1],[0,0])
check('sum',sums,[(1<<10)-1,(1<<19)-1],[0,0,1])
check('w20_pair_functional_alias',[[0,0],[1,2],[2,1]],[(1<<3)-1],[0,0])
check('sum',sums,[(1<<10)-1,(1<<10)-1],[0,1,1])
stats.update(status='PASS',seconds=time.monotonic()-started,
 source_sha256=hashlib.sha256((HERE/'cdcl_encoding.py').read_bytes()).hexdigest(),
 oracle='complete bounded literal assignments against original finite relations, including domain holes, singletons and repeated original IDs',
 p196_searches=0)
(HERE/'encoding-controls.json').write_text(json.dumps(stats,indent=2)+'\n')
print(json.dumps({k:v for k,v in stats.items() if k!='models'}),flush=True)
