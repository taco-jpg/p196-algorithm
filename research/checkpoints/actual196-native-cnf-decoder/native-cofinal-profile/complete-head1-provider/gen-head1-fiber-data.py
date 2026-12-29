from pathlib import Path
import json
outdir=Path(__file__).resolve().parent
exec((outdir/'diagnostic-hybrid-head1.py').read_text().split('group=lambda x:')[0])
# reproduce earlier candidate missing: allowed split fibers below old rank bound, not cofinally linked.
missing=[]
for i,(a,b) in enumerate(states):
 for z in range(11):
  if len(fib[a])>1 and C['rank'][a][z]<C['limit'] and F[i][z] and (i,z) not in possible:
   missing.append((a,b,z,i in transient,G1[b][z]==0))
print('missing',len(missing),missing,flush=True);assert len(missing)==18
print('transient states',[(states[i],prank[i]) for i in sorted(transient)],flush=True)
assert all(t or e for a,b,z,t,e in missing)
# exact prefix-fiber data. No negative theorem from scalar computation alone.
D={'fiber':[sorted(fib[a]) for a in range(223)],'transient':[(states[i][0],states[i][1],prank[i]) for i in sorted(transient)],'missing':missing}
(outdir/'head1-fiber-data.json').write_text(json.dumps(D,separators=(',',':'))+'\n')
