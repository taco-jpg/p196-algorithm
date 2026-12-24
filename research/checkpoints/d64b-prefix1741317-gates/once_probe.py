"""Once-only fresh arbitrary-tail prefix17 relaxation; no original CSP query."""
from pathlib import Path
import ast, hashlib, json, os, re, time

HERE=Path(__file__).resolve().parent
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
dump=lambda obj:json.dumps(obj,separators=(',',':'))+'\n'
INITIAL=[17,4,13,17]
HELPER=Path('/workspace/scratch/p196_d64b_recovery_20261223/restored/working/carry_invariant/prefix_certificate_search.py')
assert sha(HELPER)=='4322623131fb180c80dc0257c05491ac91ff0b3a2b7566d77e7a6c886c60c7a0'
assert sha(HERE/'frames.lean.txt')=='7842663ed80001f9fa893720c91d851ad7e74b308aa07426fdc82b92bcdcb4bc'
helper=HELPER.read_text();tree=ast.parse(helper)
parts=[ast.get_source_segment(helper,n) for n in tree.body if isinstance(n,ast.FunctionDef) and n.name in ('norm','step')]
assert len(parts)==2
ns={};exec(compile('\n\n'.join(parts),str(HELPER),'exec'),ns)
step=ns['step']
text=(HERE/'frames.lean.txt').read_text()
start=text.index('def frames : List Frame := [')
end=text.index('\n]',start)
frames=[]
for body in re.findall(r'\{([^{}]+)\}',text[start:end]):
 pairs=re.findall(r'(\w+)\s*:=\s*(\[[^\]]*\]|true|false|\d+)',body)
 row={k:json.loads(v) for k,v in pairs}
 assert len(pairs)==len(row)==15
 frames.append(row)
assert len(frames)==76
known={}
for name,path in [('N228RootPrefix174132',HERE/'known174132.lean.txt'),('N228RootPrefix1741359',HERE/'known1741359.lean.txt')]:
 known[name]={int(t):{tuple(x) for x in json.loads(v)} for t,v in re.findall(r'^def prefixes(\d+) : List \(List Nat\) := (.*)$',path.read_text(),re.M)}
assert sha(HERE/'known1741315_discovery.json')=='92abd71edafef3da2095a9f6c311de73f5b734e4ef5a35bf5d8b8f9fdef6c7b7'
prior15=json.loads((HERE/'known1741315_discovery.json').read_text())
known['DISCOVERY_N228RootPrefix1741315']={t:{tuple(x) for x in family} for t,family in enumerate(prior15['states'])}
assert sha(HERE/'known1741316_discovery.json')=='de2738b20f59ded523163fa29c24bb0c22a6fe46898be1fdd5488bb92059f9aa'
prior16=json.loads((HERE/'known1741316_discovery.json').read_text())
known['DISCOVERY_N228RootPrefix1741316']={t:{tuple(x) for x in family} for t,family in enumerate(prior16['states'])}
priorcap=Path('/workspace/scratch/3bf3583add39/p196_alternate_entry/cap33_candidate_later_prefix.json')
assert sha(priorcap)=='b78f903a339ea8444f41a58c341500db4a09fc9c1507446dba2b8e453f017ca2'
cap=json.loads(priorcap.read_text())
known['UNRESOLVED_cap33_later_prefix']={int(t):{tuple(x) for x in family} for t,family in cap['frames'].items()}
dedup=json.loads((HERE/'dedup.json').read_text())
assert dedup['status']=='NO_EXISTING_EXACT_PREFIX_FAMILY_FOUND'
out=HERE/'result.json';intent=HERE/'intent.json'
assert not out.exists() and not intent.exists(),'Existing attempt must be inspected; never restart.'
aff=os.sched_getaffinity(0);cpu=2 if 2 in aff else min(aff);os.sched_setaffinity(0,{cpu})
record={'schema':'p196-once-prefix-relaxation-intent-v1','status':'STARTED','initial':INITIAL,
 'producer_sha256':sha(__file__),'helper_sha256':sha(HELPER),
 'frames_sha256':sha(HERE/'frames.lean.txt'),'known174132_sha256':sha(HERE/'known174132.lean.txt'),
 'known1741359_sha256':sha(HERE/'known1741359.lean.txt'),'dedup_sha256':sha(HERE/'dedup.json'),
 'prior15_sha256':sha(HERE/'known1741315_discovery.json'),'prior16_sha256':sha(HERE/'known1741316_discovery.json'),'priorcap_sha256':sha(priorcap),
 'cpu':cpu,'state_limit':4096,'edge_limit':76,'original_queries':0,'CSP_constructors':0,
 'live_cut_enabled':False,'actual_arbitrary_tail_Lean_required':True}
with intent.open('x') as f:f.write(dump(record));f.flush();os.fsync(f.fileno())
states=[[INITIAL]];current={tuple(INITIAL)};evaluations=0;started=time.monotonic()
status='PREFIX_SURVIVES_REQUESTED_EDGES';join=None;completed=0
def checkpoint():
 obj={**record,'status':'PARTIAL_PREFIX_DISCOVERY_ONLY','states':states,'completed_edges':completed,
  'transition_evaluations':evaluations,'counts':[len(x) for x in states]}
 p=HERE/'progress.tmp';p.write_text(dump(obj));os.replace(p,HERE/'progress.json')
checkpoint()
for t in range(76):
 for name,families in known.items():
  if t in families and current and current<=families[t]:
   status='JOINS_SAVED_FAMILY';join={'namespace':name,'phase':t,'rows':len(current),'prior_Lean_required':name.startswith('DISCOVERY_'),'unresolved_target':name.startswith('UNRESOLVED_')};break
 if join:break
 if time.monotonic()-started>20:status='WALL_LIMIT_NO_EXCLUSION';break
 if any(len(frames[t]['targetLeft'])>len(P) for P in current):status='PREFIX_TOO_SHORT';break
 new=set()
 for P in sorted(current):
  for b in (0,1):
   Z=step(frames[t],P,b);evaluations+=1
   assert Z is not None
   if Z is not False:new.add(Z)
 current=new;states.append([list(x) for x in sorted(current)]);completed=t+1;checkpoint()
 if not current:status='EMPTY_EXACT_PREFIX_RELAXATION';break
 if len(current)>4096:status='STATE_LIMIT_NO_EXCLUSION';break
result={**record,'status':status,'states':states,'counts':[len(x) for x in states],
 'completed_edges':completed,'transition_evaluations':evaluations,'join':join,
 'elapsed_seconds':time.monotonic()-started,'classification_is_discovery_only':True}
with out.open('x') as f:f.write(dump(result));f.flush();os.fsync(f.fileno())
summary={k:v for k,v in result.items() if k not in ('states',)}
summary['result_sha256']=sha(out);(HERE/'summary.json').write_text(json.dumps(summary,indent=2)+'\n')
print(json.dumps(summary),flush=True)
